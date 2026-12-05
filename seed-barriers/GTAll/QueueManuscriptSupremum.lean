import GTAll.QueueIntegratedPhysicalPrice
import GTAll.QueueCutoffAdmission
import GTAll.QueueNormalizeIntegratedPrices
import GTAll.QueueManuscriptProfile

namespace GTAll.Service
open Finset MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Path GTAll.Marks GTAll.Clocks GTAll.Revealment
open Classical
local instance manuscriptQueuePriceSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance manuscriptQueuePriceDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
attribute [local irreducible] frozenQueueStatistic ordinaryPower ordinaryBlock

/-- The manuscript's qc-sup rate for the averaged physical exploration.
The constant and common eventual index precede the environment-selected seed
budgets, all legal orders and frozen durations, and all threshold laws. -/
theorem manuscript_frozen_queue_supremum {d : ℕ → ℝ} {c B₀ C₀ : ℝ} (cp : 0<c) (Bp : 0<B₀) (Kp : 0≤C₀)
    (positive : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∃ C>0,∀ᶠ n : ℕ in atTop,0<n ∧ 0<d n/n ∧ d n/n<1 ∧
    ∀ (q : ℝ),0<q → q≤1 → ∀ (N : ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
      (k : ∀ r : Fin n → ℕ,SimpleGraph (Ordinary r) → ℕ) (kn : ∀ r H,k r H≤n)
      (o : ∀ r : Fin n → ℕ,∀ H : SimpleGraph (Ordinary r),EarlyServiceOrders r H)
      (A : Set ((Fin n → ℕ) × (Address N (Fin n) → Bool))) (edge : d n/n<1),
    let Ω := (Fin n → ℕ) × (Address N (Fin n) → Bool)
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address N (Fin n) => coin (d n/n) edge.le))
    let H (z : Ω) := (graph z.2).induce {v | z.1 v=1}
    let f := ⌊B₀*n/(d n)^4⌋₊
    let w := sqrt (n/(q*(d n)^3))
    (∀ z∈A,(∀ v,0<z.1 v) ∧ |d n*(1-(Fintype.card (Ordinary z.1):ℝ)*(d n/n))-c|≤c/8 ∧
      ordinaryPower (H z) 2≤2*n/c ∧ ordinaryPower (H z) 3≤2*n*(d n)^2/c^3 ∧ (k z.1 (H z):ℝ)≤C₀*n/(d n)^4) →
    (∫ z in A,frozenQueueStatistic z.1 (H z) (o _ _) f (k z.1 (H z)) (kn _ _) w (d n/n) edge ∂P)≤
      C*((d n)^(-(1/2):ℝ)+sqrt n/(d n)^(9/2:ℝ)+sqrt ((d n)^5/n)+w⁻¹+(d n)^5/n) := by
  obtain ⟨Cₚ,Cₚp,profile⟩ := manuscript_early_profile cp Bp Kp
  let B := 1+B₀+C₀+2/c+2/c^3
  have b₁ : 1≤B := by dsimp only [B]; linarith [show 0<2/c by positivity,show 0<2/c^3 by positivity]
  have bn := zero_le_one.trans b₁
  have broad : B₀≤B ∧ C₀≤B ∧ 2/c≤B ∧ 2/c^3≤B := by
    dsimp only [B]
    have p : 0<2/c := by positivity
    have t : 0<2/c^3 := by positivity
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [p,t,Bp,Kp]
  let C₁ := B+2*B^2+2
  let L := C₁+1
  let Δ := (2*L+(L+B+3*B^2+B^3))/2
  have c₁n : 0≤C₁ := by dsimp only [C₁]; positivity
  have ln : 0≤L := by dsimp only [L]; positivity
  have dn : 0≤Δ := by dsimp only [Δ]; positivity
  obtain ⟨C,Cp,pay⟩ := normalize_integrated_queue_costs ln bn dn Cₚp.le
  refine ⟨C,Cp,?_⟩
  filter_upwards [positive,rounded_early_cutoff c₁n positive lower upper] with n dp bounds
  obtain ⟨nz,d1,edge,_,room,rnk⟩ := bounds
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  refine ⟨nz,div_pos dp np,edge,?_⟩
  intro q qp q1 N ν _ k kn o A edge'
  let μ := coin (d n/n) edge'.le
  let Ω := (Fin n → ℕ) × (Address N (Fin n) → Bool)
  let H (z : Ω) := (graph z.2).induce {v | z.1 v=1}
  let K (z : Ω) := k z.1 (H z)
  let w := sqrt (n/(q*(d n)^3))
  let f := ⌊B₀*n/(d n)^4⌋₊
  have wp : 0<w := sqrt_pos.mpr (by positivity)
  have rows : (f:ℝ)≤B*n/(d n)^4 :=
    (Nat.floor_le (by positivity)).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right broad.1 np.le) (pow_nonneg dp.le 4))
  dsimp only
  intro band
  have prob : μ.real {true}=d n/n := coin_atom (d n/n) (div_pos dp np).le edge'.le true
  have prof := profile n N nz ν μ d1 prob edge'.le K (fun z => kn _ _) A
    (fun z hz => (band z hz).2)
  have rank : (⌈C₁*(n/(d n)^3)⌉₊:ℝ)≤L*n/(d n)^3 := rnk.trans_eq (by ring)
  have ub := integrated_physical_queue_price n N f nz ν cp d1 b₁ wp edge' k kn o A rows room rank
    (fun z hz => by
      obtain ⟨pos,slack,two,three,small⟩ := band z hz
      refine ⟨pos,slack,two.trans ?_,three.trans ?_,small.trans ?_⟩
      · exact (by ring : 2*(n:ℝ)/c=2/c*n).le.trans (mul_le_mul_of_nonneg_right broad.2.2.1 np.le)
      · exact (by ring : 2*(n:ℝ)*(d n)^2/c^3=(2/c^3*n)*(d n)^2).le.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right broad.2.2.2 np.le) (sq_nonneg _))
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right broad.2.1 np.le) (pow_nonneg dp.le _)) _ prof
  have rate := pay np d1 qp q1
  have half : sqrt ((d n)⁻¹)=(d n)^(-(1/2):ℝ) := by rw [sqrt_inv,rpow_neg dp.le,sqrt_eq_rpow]
  have ninth : sqrt ((d n)^9)=(d n)^(9/2:ℝ) := by
    rw [sqrt_eq_rpow,←rpow_natCast (d n) 9,←rpow_mul dp.le]
    norm_num
  apply ub.trans
  simpa only [half,sqrt_div np.le ((d n)^9),ninth] using rate

end GTAll.Service
