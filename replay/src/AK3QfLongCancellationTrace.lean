import AK3QfLongCancellationOrbits
import Mathlib.GroupTheory.FreeGroup.Basic

namespace AK3.SSeven.QfLongCancellation

open Equiv
set_option autoImplicit false

variable {D A : Type} [DecidableEq D]

def ends (trace : List (D × D)) : List D :=
  trace.flatMap (fun pair => [pair.1, pair.2])

def switches (trace : List (D × D)) : Perm D :=
  (trace.map (fun pair => Equiv.swap pair.1 pair.2)).prod

inductive Splits : Perm D → List (D × D) → Prop where
  | done (p : Perm D) : Splits p []
  | step {p : Perm D} {a b : D} {tail : List (D × D)}
      (ne : a ≠ b) (same : p.SameCycle a b) (later : Splits (p * Equiv.swap a b) tail) :
      Splits p ((a,b) :: tail)

/-- The order in which inverse occurrences were adjacent and removed.
The incidence list retains the actual positions. -/
inductive AdjacentTrace : List D → List (D × D) → Prop where
  | done : AdjacentTrace [] []
  | step {a b : D} {pre tail : List D} {ps : List (D × D)}
      (later : AdjacentTrace (pre ++ tail) ps) :
      AdjacentTrace (pre ++ a :: b :: tail) ((a,b) :: ps)

omit [DecidableEq D] in
private theorem active_mem {l : List (D × Bool)} {a : D} (h : a ∈ active l) :
    a ∈ ports l := by
  obtain ⟨e,he,found⟩ := List.mem_filterMap.mp h
  have key : e.1 = a := by
    cases k : e.2 <;> simp [k] at found
    exact found
  exact key ▸ List.mem_map_of_mem he

private theorem lift_step (s : Layout D) (label : D → A × Bool)
    {w : List (A × Bool)} (step : FreeGroup.Red.Step ((active s.boundary).map label) w) :
    ∃ (a b : D) (r : Layout D),
      label b = ((label a).1, !(label a).2) ∧
      r.current = s.current * Equiv.swap a b ∧
      (active r.boundary).map label = w ∧
      (a :: b :: active r.boundary).Perm (active s.boundary) ∧
      r.cycles.flatten.Perm s.cycles.flatten ∧ r.cycles.length = s.cycles.length + 1 ∧
      ports r.boundary ≠ [] ∧ a ≠ b ∧ s.current.SameCycle a b ∧
      ∃ pre tail, active s.boundary = pre ++ a :: b :: tail ∧
        active r.boundary = pre ++ tail := by
  generalize eq : (active s.boundary).map label = source at step
  cases step with
  | @not pre tail x sign =>
    obtain ⟨p,q,split,preEq,tailEq⟩ := List.map_eq_append_iff.mp eq
    cases q with
    | nil => simp at tailEq
    | cons a q =>
      cases q with
      | nil => simp at tailEq
      | cons b q =>
        have labels : label a = (x,sign) ∧ label b = (x,!sign) ∧ q.map label = tail := by
          simpa only [List.map_cons, List.cons.injEq] using tailEq
        obtain ⟨r,remaining,move,cover,count,nonempty⟩ :=
          s.remove_adjacent p q a b split
        refine ⟨a,b,r,?_,move,?_,?_,cover,count,nonempty,?_,?_,p,q,split,remaining⟩
        · rw [labels.1, labels.2.1]
        · rw [remaining, List.map_append, preEq, labels.2.2]
        · rw [remaining, split]
          exact (List.perm_middle.trans (List.perm_middle.cons a)).symm
        · intro eq
          have contradiction := congrArg Prod.snd (labels.1.symm.trans (eq ▸ labels.2.1))
          cases sign <;> simp_all
        · apply sameCycle_rotation_of_mem (cycle := ports s.boundary)
          · simpa [Layout.cycles] using s.distinct
          · simp [Layout.cycles]
          · exact active_mem (by rw [split]; simp)
          · exact active_mem (by rw [split]; simp)

/-- A free reduction of selected ports yields a matching on those very
ports and the exact cyclic lists of the resulting rotation. -/
theorem trace_of_reduction_with_order (label : D → A × Bool) {w : List (A × Bool)}
    (reduction : FreeGroup.Red w []) :
    ∀ (s : Layout D), ports s.boundary ≠ [] → (active s.boundary).map label = w →
      ∃ (r : Layout D) (trace : List (D × D)),
        r.current = s.current * switches trace ∧
        (ends trace).Perm (active s.boundary) ∧
        (∀ pair ∈ trace, label pair.2 = ((label pair.1).1, !(label pair.1).2)) ∧
        (∀ c ∈ r.cycles, c ≠ []) ∧ r.cycles.flatten.Perm s.cycles.flatten ∧
        r.cycles.length = s.cycles.length + trace.length ∧ Splits s.current trace ∧
        AdjacentTrace (active s.boundary) trace := by
  induction reduction using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro s nonempty read
    have inactive : active s.boundary = [] := List.map_eq_nil_iff.mp read
    refine ⟨s,[],by simp [switches],by simp [ends,inactive],by simp,?_,.refl _,by simp,.done _,inactive ▸ .done⟩
    intro c hc
    rcases List.mem_append.mp hc with closed | openCycle
    · exact s.nonempty c closed
    · simpa only [List.mem_singleton.mp openCycle] using nonempty
  | head step _ ih =>
    intro s _ read
    obtain ⟨a,b,next,inverse,move,nextRead,live,cover,count,nonempty,ne,same,p,q,liveBefore,liveAfter⟩ :=
      lift_step s label (read.symm ▸ step)
    obtain ⟨r,trace,rot,used,labels,noEmpty,all,count',steps,order⟩ := ih next nonempty nextRead
    refine ⟨r,(a,b)::trace,?_,((used.cons b).cons a).trans live,?_,noEmpty,all.trans cover,?_,
      .step ne same (move ▸ steps),?_⟩
    · rw [rot, move]
      simp [switches, mul_assoc]
    · simpa only [List.mem_cons, forall_eq_or_imp, inverse, true_and] using labels
    · rw [count', count, List.length_cons]
      omega
    · rw [liveBefore]
      exact AdjacentTrace.step (by rwa [← liveAfter])

theorem trace_of_reduction (label : D → A × Bool) {w : List (A × Bool)}
    (reduction : FreeGroup.Red w [])
    (s : Layout D) (nonempty : ports s.boundary ≠ []) (read : (active s.boundary).map label = w) :
    ∃ (r : Layout D) (trace : List (D × D)),
      r.current = s.current * switches trace ∧
      (ends trace).Perm (active s.boundary) ∧
      (∀ pair ∈ trace, label pair.2 = ((label pair.1).1, !(label pair.1).2)) ∧
      (∀ c ∈ r.cycles, c ≠ []) ∧ r.cycles.flatten.Perm s.cycles.flatten ∧
      r.cycles.length = s.cycles.length + trace.length ∧ Splits s.current trace := by
  obtain ⟨r,trace,rot,used,labels,nonempty,cover,count,splits,_⟩ :=
    trace_of_reduction_with_order label reduction s nonempty read
  exact ⟨r,trace,rot,used,labels,nonempty,cover,count,splits⟩

end AK3.SSeven.QfLongCancellation
