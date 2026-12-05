import GTAll.ConditionalPhysical
import GTAll.NormalizedRecordTower

namespace GTAll.Service
open Finset GTAll.Energy GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- At a fixed frozen lower-record event, the normalized physical field
    has conditional second moment equal to the sum of its reached,
    pre-service conditional variances. Common services are interleaved
    at their actual times and add zero. The right endpoint is the actual
    switched-on additional service count. -/
theorem physical_lower_conditional_variance (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (scan : ∀ v,v∈M.scan) (e : Sym2 V) (t : ℝ) (deadline : M.deadline=some t)
    {p A : ℝ} (hp : 0<p) (h1 : p<1) (limit : ∀ c,(survivalFactor p (members M c).card (2*M.serviceCap))⁻¹≤A)
    (test : List (Bundle V C) × Edges V → Bool) :
    let s := initial order ∅
    let L := through (withCaps M (Fintype.card V) (Fintype.card V+1)) t
    let tag j x := physicalRecord M s e j t x
    let keep x := test (lowerProjection L s e (tag 0 x))
    let N x := compensated M s e p (tag M.serviceCap x)
    let D (j : Fin M.serviceCap) x := changedRow M s e (tag j x) p x
    let J x := (paidRank M s (tag M.serviceCap x):ℝ)
    let used r := (extraSlot M s e r).isSome
    let pre (j : Fin M.serviceCap) r := weightedFiber (tag j.val) (mass (fun _ => p)) (fun x => (D j x)^2) r
    let E (f : Edges V → ℝ) := GTAll.Revealment.expect (fun _ => p) (fun x => if keep x then f x else 0)
    let E₀ (f : Edges V → ℝ) := E f / E (fun _ => 1)
    E₀ (fun x => (N x)^2) = E₀ (fun x => ∑ j : Fin M.serviceCap,
      if used (tag j x) then pre j (tag j x) else 0) ∧
      E₀ (fun x => (N x)^2) ≤ (A^2*p*(∑ c : C,((members M c).card:ℝ)^3))*E₀ J := by
  let s := initial order (∅ : Finset C)
  let L := through (withCaps M (Fintype.card V) (Fintype.card V+1)) t
  let tag (j : ℕ) (x : Edges V) := physicalRecord M s e j t x
  let gate (r : PrefixRecord V C) := test (lowerProjection L s e r)
  let used (r : PrefixRecord V C) := (extraSlot M s e r).isSome
  let keep x := gate (tag 0 x)
  let D (j : Fin M.serviceCap) x := changedRow M s e (tag j.val x) p x
  have visible (j : Fin M.serviceCap) (x : Edges V) : gate (tag j.val x)=keep x := by
    exact congrArg test ((lower_projection_actual L M s e (Fintype.card V+1) j x).trans
      (lower_projection_actual L M s e (Fintype.card V+1) 0 x).symm)
  have pad (j : Fin M.serviceCap) (x : Edges V) (off : used (tag j.val x)=false) : D j x=0 := by
    change (extraSlot M s e (tag j.val x)).isSome=false at off
    simp [D,changedRow,responseRow,liveComponents,off]
  have moment := conditional_physical_isometry M g order unique fixed complete scan e t deadline hp h1 limit test
  exact normalize_record_isometry hp h1 M.serviceCap (fun j => tag j.val) D _ _ gate used keep
    visible pad moment.1 moment.2

end GTAll.Service
