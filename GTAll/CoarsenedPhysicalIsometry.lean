import GTAll.OrderedPhysicalIsometry

namespace GTAll.Service
open Finset MeasureTheory ProbabilityTheory GTAll.Energy GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- Individual pre-service fibers may drop all surplus graph coordinates.
    The conditional identity continues to hold for any two projections
    of the physical observations. The pre-service record retains the
    chosen lower record and whether this slot is reached, both known
    before reading its outgoing component bits. -/
theorem coarsened_physical_isometry {κ τ : Type*} [DecidableEq κ] [DecidableEq τ] (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (scan : ∀ v,v∈M.scan) (e : Sym2 V) (t : ℝ) (deadline : M.deadline=some t)
    {p A : ℝ} (hp : 0<p) (h1 : p<1) (limit : ∀ c,(survivalFactor p (members M c).card (2*M.serviceCap))⁻¹≤A)
    (lowerView : List (Bundle V C) × Edges V → κ) (preView : PrefixRecord V C → τ) (test : κ → Bool) :
    let s := initial order ∅
    let L := through (withCaps M (Fintype.card V) (Fintype.card V+1)) t
    let tag j x := physicalRecord M s e j t x
    let low x := lowerView (lowerProjection L s e (tag 0 x))
    let keep x := test (low x)
    let observed (i : Fin M.serviceCap) x := (low x,(extraSlot M s e (tag i.val x)).isSome,preView (tag i.val x))
    let N x := compensated M s e p (tag M.serviceCap x)
    let D (j : Fin M.serviceCap) x := changedRow M s e (tag j x) p x
    let J x := paidRank M s (tag M.serviceCap x)
    let I x := univ.filter (fun i : Fin M.serviceCap => (extraSlot M s e (tag i.val x)).isSome=true)
    let P := cube (fun _ : Sym2 V => p) (fun _ => ⟨hp,h1⟩)
    let P₀ := ProbabilityTheory.cond P {x | keep x=true}
    let Vpre (i : Fin M.serviceCap) x := ∫ y,(D i y)^2 ∂ProbabilityTheory.cond P {y | observed i y=observed i x}
    (∀ x,(I x).card=J x) ∧
    (∫ x,(N x)^2 ∂P₀)=(∫ x,∑ j : Fin (I x).card,Vpre ((I x).orderEmbOfFin rfl j) x ∂P₀) ∧
    (∫ x,(N x)^2 ∂P₀)≤(A^2*p*(∑ c : C,((members M c).card:ℝ)^3))*(∫ x,(J x:ℝ) ∂P₀) := by
  let s := initial order (∅ : Finset C)
  let L := through (withCaps M (Fintype.card V) (Fintype.card V+1)) t
  let tag (j : ℕ) (x : Edges V) := physicalRecord M s e j t x
  let low x := lowerView (lowerProjection L s e (tag 0 x))
  let keep x := test (low x)
  let observed (i : Fin M.serviceCap) (x : Edges V) := (low x,(extraSlot M s e (tag i.val x)).isSome,preView (tag i.val x))
  let D (i : Fin M.serviceCap) x := changedRow M s e (tag i.val x) p x
  let use (x : Edges V) (i : Fin M.serviceCap) := (extraSlot M s e (tag i.val x)).isSome
  let I (x : Edges V) := univ.filter (fun i : Fin M.serviceCap => use x i=true)
  let P := cube (fun _ : Sym2 V => p) (fun _ => ⟨hp,h1⟩)
  let P₀ := ProbabilityTheory.cond P {x | keep x=true}
  let Vpre (i : Fin M.serviceCap) (x : Edges V) := ∫ y,(D i y)^2 ∂ProbabilityTheory.cond P {y | observed i y=observed i x}
  let Val (i : Fin M.serviceCap) (x : Edges V) := weightedFiber (observed i) (mass (fun _ => p)) (fun y => (D i y)^2) (observed i x)
  let G (x : Edges V) := ∑ i : Fin M.serviceCap,if use x i then Val i x else 0
  let N (x : Edges V) := compensated M s e p (tag M.serviceCap x)
  let J (x : Edges V) : ℝ := paidRank M s (tag M.serviceCap x)
  let E (f : Edges V → ℝ) := GTAll.Revealment.expect (fun _ => p) (fun x => if keep x then f x else 0)
  let E₀ (f : Edges V → ℝ) := E f/E (fun _ => 1)
  let C₀ := A^2*p*(∑ c : C,((members M c).card:ℝ)^3)
  have inner (i x) : Val i x=Vpre i x := weighted_fiber_conditional hp h1 (observed i) (fun y => (D i y)^2) _
  have rowSum (x) : G x = ∑ j : Fin (I x).card,Vpre ((I x).orderEmbOfFin rfl j) x := by
    exact (order_paid_sum _ (use x) (fun i => Val i x)).trans (sum_congr rfl (fun j _ => inner _ x))
  have outer (f : Edges V → ℝ) : E₀ f=∫ x,f x ∂P₀ := conditional_cube_integral _ _ keep f
  have original := conditional_physical_isometry M g order unique fixed complete scan e t deadline hp h1 limit (test ∘ lowerView)
  have pad (i : Fin M.serviceCap) (x : Edges V) (off : (observed i x).2.1=false) : D i x=0 := by
    change (extraSlot M s e (tag i.val x)).isSome=false at off
    simp [D,changedRow,responseRow,liveComponents,off]
  have result := normalize_record_isometry hp h1 M.serviceCap observed D N J
    (fun r => test r.1) (fun r => r.2.1) keep (fun _ _ => rfl) pad original.1 original.2
  change E₀ (fun x => (N x)^2)=E₀ G ∧ E₀ (fun x => (N x)^2)≤C₀*E₀ J at result
  refine ⟨fun x => paid_slot_count M s t e x,?_,?_⟩
  · exact (outer _).symm.trans (result.1.trans ((outer G).trans (integral_congr_ae (.of_forall rowSum))))
  · simpa only [outer] using result.2

end GTAll.Service
