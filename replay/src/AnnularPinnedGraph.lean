import AK3QfLongAnnularData
import AK3QfLongCurvatureWalks

namespace AK3.SSeven.QfLongAnnularCertificate

open QfLongAnnularData
open QfLongCurvatureWalks (Graph Walk floorWeight le_max_fold)

set_option autoImplicit false
set_option maxRecDepth 20000

abbrev Row := Fin 17
abbrev Corner := Row × ℕ
abbrev Site (comparison : Bool) := Fin (if comparison then 218 else 210)

def scale (comparison : Bool) : ℤ :=
  if comparison then comparisonScale else centralizerScale

def masses (comparison : Bool) (f : Row) : Array ℤ :=
  (if comparison then comparisonMasses else centralizerMasses)[f.val]!

def starts (comparison : Bool) (f : Row) : Array (Array ℤ) :=
  (if comparison then comparisonStarts else centralizerStarts)[f.val]!

def rowSize (f : Row) : ℕ := digits[f.val]!.size
def factor (f : Row) (i : ℕ) : Bool := if i % 2 = 0 then firstU[f.val]! else !firstU[f.val]!
def exponent (f : Row) (i : ℕ) : ℕ := (digits[f.val]!)[i % rowSize f]!
def marked (f : Row) : Bool := f.val < 14
def isP (f : Row) : Bool := f.val == 14 || f.val == 15
def present (comparison : Bool) (f : Row) : Bool := comparison || f.val < 16

def slot (comparison : Bool) (f : Row) (i : ℕ) : ℤ :=
  (masses comparison f)[i % rowSize f]!

def leftEnd (comparison : Bool) (f : Row) (i k : ℕ) : ℤ :=
  ((starts comparison f)[i % rowSize f]!).getD (k - 1) 0

def sideWeights (comparison : Bool) (f : Row) (i k : ℕ) : List ℤ :=
  (List.range k).map fun h => slot comparison f (i+h)

def rightEnd (comparison : Bool) (f : Row) (i k : ℕ) : ℤ :=
  (sideWeights comparison f i k).sum - leftEnd comparison f i k

theorem endpoints_add (comparison : Bool) (f : Row) (i k : ℕ) :
    leftEnd comparison f i k + rightEnd comparison f i k =
      (sideWeights comparison f i k).sum := by
  simp [rightEnd]

/-- Reduce the offset first so that reverse indexing also works on a periodic row. -/
def opposite (f g : Row) (i j h : ℕ) : Bool :=
  exponent f (i+h) + exponent g (j + rowSize g - 1 - h % rowSize g) == 5

private theorem rowSize_positive : ∀ f : Row, 0 < rowSize f := by decide +kernel
private theorem rowSize_even : ∀ f : Row, 2 ∣ rowSize f := by decide +kernel

private theorem exponent_range_at (f : Row) (i : Fin (rowSize f)) :
    0 < exponent f i.val ∧ exponent f i.val < 5 := by
  revert i
  fin_cases f <;> decide +kernel

theorem exponent_mod (f : Row) (i : ℕ) : exponent f (i % rowSize f) = exponent f i := by
  simp only [exponent,Nat.mod_mod]

theorem exponent_range (f : Row) (i : ℕ) :
    0 < exponent f i ∧ exponent f i < 5 := by
  have ranged := exponent_range_at f ⟨i % rowSize f,Nat.mod_lt _ (rowSize_positive f)⟩
  change 0 < exponent f (i % rowSize f) ∧ exponent f (i % rowSize f) < 5 at ranged
  simpa only [exponent_mod] using ranged

theorem exponent_charge_ne_zero (f : Row) (i : ℕ) : (exponent f i : ZMod 5) ≠ 0 := by
  intro zero
  have bounds := exponent_range f i
  have divides := (ZMod.natCast_eq_zero_iff _ _).mp zero
  omega

theorem factor_project (f : Row) (i : ℕ) : factor f (i % rowSize f) = factor f i := by
  simp [factor, Nat.mod_mod_of_dvd _ (rowSize_even f)]

theorem opposite_project (f g : Row) (i j h : ℕ) :
    opposite f g (i % rowSize f) (j % rowSize g) h = opposite f g i j h := by
  have lt : h % rowSize g < rowSize g := Nat.mod_lt _ (rowSize_positive g)
  have shift (j : ℕ) : j + rowSize g - 1 - h % rowSize g =
      j + (rowSize g - 1 - h % rowSize g) := by omega
  simp [opposite, exponent, shift]

def alignment (comparison : Bool) (f g : Row) (i j : ℕ) : Bool :=
  (factor f i != factor g j) &&
    !(marked f && marked g && rowSize f == rowSize g &&
      (List.range (rowSize f)).all (opposite f g i j)) &&
    !(comparison && isP f && isP g && f != g)

def cap (f : Row) : ℕ := if isP f then 4 else rowSize f

def disjoint (f g : Row) (i j k : ℕ) : Bool :=
  if f == 16 && g == 16 then
    (List.range k).all fun a => (List.range k).all fun b =>
      (i+a) % rowSize f != (j+rowSize g-b) % rowSize g
  else true

/-- Both sides of a centralizer band of P-type have weight zero. The graph
then needs a single entry for each pair of phases, even for longer bands. -/
def lengths (comparison : Bool) (f g : Row) (i j : ℕ) : List ℕ :=
  if alignment comparison f g i j then
    if !comparison && isP f && isP g then [1] else
      ((List.range (min (cap f) (cap g))).filter fun k =>
        (List.range k).all (opposite f g i j) && disjoint f g i j (k+1)).map (·+1)
  else []

theorem interval_mem {comparison : Bool} {f g : Row} {i j k : ℕ}
    (admitted : alignment comparison f g i j = true)
    (ordinary : (!comparison && isP f && isP g) = false)
    (positive : 0 < k) (bounded : k ≤ min (cap f) (cap g))
    (interior : ∀ h < k-1, opposite f g i j h = true)
    (separate : disjoint f g i j k = true) :
    k ∈ lengths comparison f g i j := by
  unfold lengths
  rw [ite_eq_left admitted, ite_eq_right (by rw [ordinary]; decide)]
  have step : k-1+1 = k := by omega
  refine List.mem_map.mpr ⟨k-1, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, step⟩
  rw [Bool.and_eq_true, step]
  exact ⟨List.all_eq_true.mpr (fun h hh => interior h (List.mem_range.mp hh)), separate⟩

def endWeight (comparison : Bool) (f g : Row) (i j k : ℕ) : ℤ :=
  leftEnd comparison f i k + rightEnd comparison g
    ((j + rowSize g + 1 - k % rowSize g) % rowSize g) k

theorem centralizer_zero_tables (f : Row) (p : isP f = true) :
    masses false f = #[0,0] ∧ starts false f = #[#[],#[]] ∧ rowSize f = 2 := by
  revert f
  decide +kernel

theorem centralizer_p_weight {f g : Row} (fp : isP f = true) (gp : isP g = true)
    (i j k : ℕ) : endWeight false f g i j k = 0 := by
  obtain ⟨_, fs, fn⟩ := centralizer_zero_tables f fp
  obtain ⟨gm, gs, gn⟩ := centralizer_zero_tables g gp
  have empty (a : ℕ) : (#[#[],#[]] : Array (Array ℤ))[a % 2]! = #[] := by
    have bound : a % 2 < 2 := Nat.mod_lt _ (by decide)
    have cases : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases cases with h | h <;> simp [h]
  have zero (a : ℕ) : (#[0,0] : Array ℤ)[a % 2]! = 0 := by
    have bound : a % 2 < 2 := Nat.mod_lt _ (by decide)
    have cases : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases cases with h | h <;> simp [h]
  simp [endWeight, rightEnd, leftEnd, sideWeights, slot, fs, fn, gm, gs, gn, empty, zero]

/-- Exactly the P cases where the signed periodic words must disagree.
Two opposite P profiles can coexist only in the zero-weight centralizer case. -/
def periodicPair (f g : Row) : Bool :=
  (isP f != isP g) || (isP f && isP g && f == g)

private def sites (comparison factorU : Bool) : Array Corner :=
  ((List.finRange 17).flatMap fun f =>
    if present comparison f then
      ((List.range (rowSize f)).filter (fun i => factor f i == factorU)).map (fun i => (f,i))
    else []).toArray

private theorem sites_size (comparison factorU : Bool) :
    (sites comparison factorU).size = if comparison then 218 else 210 := by
  cases comparison <;> cases factorU <;> decide +kernel

def corner (comparison factorU : Bool) (u : Site comparison) : Corner :=
  (sites comparison factorU)[u.val]'(by rw [sites_size]; exact u.isLt)

theorem corner_exists (comparison : Bool) (f : Row) (i : ℕ)
    (active : present comparison f = true) (bounded : i < rowSize f) :
    ∃ u : Site comparison, corner comparison (factor f i) u = (f,i) := by
  have mem : (f,i) ∈ sites comparison (factor f i) := by
    simp only [sites, List.mem_toArray, List.mem_flatMap]
    refine ⟨f, List.mem_finRange f, ?_⟩
    rw [ite_eq_left active]
    exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr bounded, by simp⟩, rfl⟩
  obtain ⟨u, hu, eq⟩ := Array.mem_iff_getElem.mp mem
  refine ⟨⟨u, by rw [sites_size] at hu; exact hu⟩, eq⟩

def startsAfter (c : Corner) : ℕ := (c.2 + 1) % rowSize c.1

private def graphWeight (comparison : Bool) (a b : Corner) : ℤ :=
  (lengths comparison a.1 b.1 (startsAfter a) b.2).foldl
    (fun best k => max best (endWeight comparison a.1 b.1 (startsAfter a) b.2 k)) floorWeight

def graph (comparison factorU : Bool) : Graph (if comparison then 218 else 210) :=
  ⟨Vector.ofFn (fun u => ((exponent (corner comparison factorU u).1
    (corner comparison factorU u).2 : ℕ) : ZMod 5)),
   Vector.ofFn (fun u => Vector.ofFn (fun v =>
     graphWeight comparison (corner comparison factorU u) (corner comparison factorU v)))⟩


end AK3.SSeven.QfLongAnnularCertificate

