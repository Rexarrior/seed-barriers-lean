import GTAll.OrdinaryComponentDeletion

namespace GTAll.Quenched
open MeasureTheory ProbabilityTheory Finset GTAll.Marks
open Classical

set_option maxHeartbeats 800000 in
private theorem sum_component_atoms {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) (k : ℕ) :
    ordinaryPower G k=∑ T : Finset W,(T.card:ℝ)^k*(if componentAtom G T then (1:ℝ) else 0) := by
  let emb : G.ConnectedComponent ↪ Finset W := ⟨fun c => univ.filter (fun v => G.connectedComponentMk v=c),by
    intro c d eq
    apply SimpleGraph.ConnectedComponent.supp_injective
    ext v
    have same := Finset.ext_iff.mp eq v
    simpa only [mem_filter,mem_univ,true_and,SimpleGraph.ConnectedComponent.mem_supp_iff] using same⟩
  have flag (T : Finset W) : componentAtom G T ↔ T∈univ.map emb := by
    rw [component_atom_iff]
    constructor
    · rintro ⟨c,eq⟩
      refine mem_map.mpr ⟨c,mem_univ _,?_⟩
      ext v; change v∈univ.filter _ ↔ _
      simpa only [mem_filter,mem_univ,true_and] using (show v∈c.supp ↔ v∈T by rw [eq]; rfl)
    · rintro h; obtain ⟨c,_,rfl⟩ := mem_map.mp h
      exact ⟨c,by ext v; simp [emb]⟩
  let A := univ.map emb
  have total : (∑ T∈A,(T.card:ℝ)^k)=ordinaryPower G k := by
    rw [sum_map]; unfold ordinaryPower
    apply sum_congr (by ext x; simp)
    intro c _
    apply congrArg (fun A : Finset W => (A.card:ℝ)^k)
    ext v; simp [emb]
  rw [←total]
  calc
    _ = ∑ T : Finset W,if T∈A then (T.card:ℝ)^k else 0 := by rw [←sum_filter]; simp
    _ = _ := by
      apply sum_congr rfl; intro T _
      by_cases h : componentAtom G T <;> simp [h,A,←flag]

/-- For every fixed ordinary label set and every positive component
power, the variance on the original undirected graph bits is bounded
by the mean power sum of twice the order. Deletion independence and
domination are derived on that graph. -/
theorem embedded_component_variance {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V]
    [DecidableEq V] (N j : ℕ) (e : W ↪ V) (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let P := Measure.pi (fun _ : Address N V => μ)
    variance (fun x => ordinaryPower (embeddedOrdinary e x) (j+1)) P≤
      ∫ x,ordinaryPower (embeddedOrdinary e x) (2*(j+1)) ∂P := by
  let P := Measure.pi (fun _ : Address N V => μ)
  let power (T : Finset W) := (T.card:ℝ)^(j+1)
  let present (T : Finset W) (x : Address N V → Bool) := if componentAtom (embeddedOrdinary e x) T then (1:ℝ) else 0
  let ext (T : Finset W) (x : Address N V → Bool) := ordinaryPower ((embeddedOrdinary e x).induce {v | v∉T}) (j+1)
  let mass (x : Address N V → Bool) := ordinaryPower (embeddedOrdinary e x) (j+1)
  have split := component_variance_split P power present ext mass
    (fun _ => by dsimp [power]; positivity) (fun T x => by dsimp [present]; split <;> norm_num)
    (fun x => sum_component_atoms (embeddedOrdinary e x) (j+1))
    (fun T x => by
      by_cases yes : componentAtom (embeddedOrdinary e x) T
      · simpa only [present,yes,if_true,one_mul] using (exterior_power_sum (embeddedOrdinary e x) T j).2 yes
      · simp [present,yes])
    (fun T => component_exterior_independent N e T μ (fun G => ordinaryPower G (j+1)))
    (fun T x => (exterior_power_sum (embeddedOrdinary e x) T j).1)
  apply split.trans_eq
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [sum_component_atoms (embeddedOrdinary e x) (2*(j+1))]
  apply sum_congr rfl
  intro T _
  simp only [power,present,←pow_mul,Nat.mul_comm (j+1) 2]

end GTAll.Quenched
