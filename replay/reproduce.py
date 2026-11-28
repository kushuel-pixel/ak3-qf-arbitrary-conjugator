"""Rebuild only this theorem's source closure, using pinned external caches."""
import argparse
import concurrent.futures as cf
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
import time

ROOT = Path(__file__).resolve().parent
AUDIT = 'SigmaAnnularKernelAudit'
AXIOMS = ('propext', 'Classical.choice', 'Quot.sound')
THEOREM = 'AK3.SSeven.QfLongAnnularReduction.arbitrary_commutator_ne_one_unconditional'
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def write(p, data):
    tmp = p.with_suffix(p.suffix+'.tmp')
    tmp.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    tmp.replace(p)
def mem_available():
    return int(next(l for l in Path('/proc/meminfo').read_text().splitlines()
                    if l.startswith('MemAvailable:')).split()[1])

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--packages', type=Path, default=ROOT/'.lake/packages')
    a.add_argument('--out', type=Path, required=True)
    a.add_argument('--lean', default='lean')
    a.add_argument('--jobs', type=int, choices=range(1,5), default=1)
    a.add_argument('--resume',action='store_true')
    p=a.parse_args()
    version=sp.check_output([p.lean,'--version'],text=True).strip()
    assert 'version 4.35.0,' in version, version
    plan_path=ROOT/'build-plan.json'; deps_path=ROOT/'lake-manifest.json'
    plan=json.loads(plan_path.read_text())
    packages=json.loads(deps_path.read_text())['packages']
    external=[]
    for pkg in packages:
        checkout=p.packages.resolve()/pkg['name']
        rev=sp.check_output(['git','-C',checkout,'rev-parse','HEAD'],text=True).strip()
        if rev != pkg['rev']:
            raise RuntimeError(f"wrong revision of {pkg['name']}: {rev}")
        changes=sp.check_output(['git','-C',checkout,'status','--porcelain','--untracked-files=no'],text=True)
        if changes:
            raise RuntimeError(f"tracked changes in {pkg['name']}; use an unchanged dependency")
        lib=checkout/'.lake/build/lib/lean'
        if lib.is_dir(): external.append(lib)
    reported=sorted({dep for entry in plan.values() for dep in entry['external']})
    for dep in reported:
        stem=Path(*dep.split('.')).with_suffix('.olean')
        if not any((lib/stem).exists() for lib in external):
            raise RuntimeError(f"missing cached external library module: {dep}")
    order=list(plan)
    assert order[-1]==AUDIT
    for i,m in enumerate(order):
        entry=plan[m]; src=ROOT/entry['source']
        assert sha(src)==entry['sha256'],str(src)
        assert set(entry['imports']) <= set(order[:i]),m
    out=p.out.resolve()
    if out==ROOT or out.is_relative_to(ROOT/'src'): raise RuntimeError('use a separate output directory')
    if out.exists() and any(out.iterdir()) and not p.resume:
        raise RuntimeError(f"output is not empty: {out}; use --resume only for a replay checkpoint")
    out.mkdir(parents=True,exist_ok=True)
    with (out/'run.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        run(p,out,plan,version,external,sha(plan_path),sha(deps_path))

def run(p,out,plan,version,external,plan_sha,deps_sha):
    obj=out/'obj'; logs=out/'logs'
    obj.mkdir(exist_ok=True); logs.mkdir(exist_ok=True)
    state=out/'run.json'
    current={'version':version,'plan':plan_sha,'deps':deps_sha,
             'external':[str(x) for x in external]}
    if state.exists():
        assert json.loads(state.read_text())==current,'resume inputs changed'
    else:
        assert not any(obj.iterdir()) and not any(logs.iterdir()),'missing output provenance'
        write(state,current)
    env=dict(os.environ)
    env['LEAN_PATH']=os.pathsep.join(map(str,[obj]+external))
    print(version,flush=True)
    print('Pinned dependency caches:',*[x.parents[3].name for x in external],flush=True)
    done=set()
    for m,v in plan.items():
        cert=logs/(m+'.json')
        if not cert.exists() or not set(v['imports'])<=done: continue
        try:
            x=json.loads(cert.read_text())
            if x=={'source':v['sha256'],'log':sha(logs/(m+'.log')),'object':sha(obj/(m+'.olean'))}:
                done.add(m)
        except (OSError,ValueError): pass
    pending=[m for m in plan if m not in done]
    for m in pending:
        (obj/(m+'.olean')).unlink(missing_ok=True)
        (logs/(m+'.json')).unlink(missing_ok=True)
    prev=len(done)
    print(f'Restored {prev}/{len(plan)} verified modules',flush=True)
    def build(m):
        src=ROOT/plan[m]['source']; dest=obj/(m+'.olean'); log=logs/(m+'.log')
        start=time.monotonic()
        with log.open('w') as report:
            q=sp.run([p.lean,'-j1','-s','32768','-M12000','-o',str(dest),src.name],
                     cwd=src.parent,env=env,stdout=report,stderr=sp.STDOUT,timeout=900)
        if q.returncode: raise RuntimeError(f'{m}: {log.read_text()[-3500:]}')
        write(logs/(m+'.json'),{'source':plan[m]['sha256'],'log':sha(log),'object':sha(dest)})
        return time.monotonic()-start
    with cf.ThreadPoolExecutor(p.jobs) as pool:
        tasks={}
        while pending or tasks:
            for m in pending[:]:
                if len(tasks)>=p.jobs or mem_available()<20_000_000: break
                if set(plan[m]['imports'])<=done:
                    pending.remove(m)
                    tasks[pool.submit(build,m)]=m
            if not tasks and pending: raise RuntimeError('paused before next module: memory reserve or missing dependency')
            if tasks:
                finished,_=cf.wait(tasks,return_when=cf.FIRST_COMPLETED)
                for f in finished:
                    m=tasks.pop(f); elapsed=f.result(); done.add(m)
                    print(f'PASS {len(done)}/{len(plan)} {m} {elapsed:.2f}s',flush=True)
    log=(logs/(AUDIT+'.log')).read_text()
    assert THEOREM in log and '['+', '.join(AXIOMS)+']' in ' '.join(log.split()),log
    print(log.rstrip(),flush=True)
    print('PASS_CLEAN_PROJECT_SOURCE_CLOSURE',flush=True)
if __name__=='__main__': main()
