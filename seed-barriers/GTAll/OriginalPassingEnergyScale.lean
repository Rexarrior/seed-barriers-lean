import GTAll.OriginalEnergyScale
import GTAll.DeadlineGraphMaskInputs
import GTAll.RetainedUniformCenter

namespace GTAll.Service
open Finset Filter Topology Real GTAll.Quenched
open Classical
local instance (priority := 2000) scaleFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 900000

/-- The normalized prefactor of the Appendix A bound is uniformly bounded
on actual passing masks, with the tested integer budget, the physical
component sizes, the manuscript ceiling and the q-dependent width. -/
theorem passing_phase_energy_scale {d : ℕ → ℝ} {c qmin B K₀ C_A a₀ C₀ C_m : ℝ}
    (cp : 0<c) (qp : 0<qmin) (Bp : 0<B) (Kp : 0<K₀) (cm : 1≤C_m)
    (largeB : 4<(B*qmin/2)*(1/(2*c))^2) (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∃ C>0,∀ᶠ n : ℕ in atTop,∀ q∈Set.Icc qmin 1,∀ (k : ℕ) (r : Fin n → ℕ), (∀ v,0<r v) →
    ∀ (H : SimpleGraph {v // r v=1}) [DecidableEq H.ConnectedComponent] (S : ExactSeeds n k)
      (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (kH F : ℝ),
    let M := graphModel r H S.val (fun _ => 0) (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S.val (labelOrder ord)
    let S₂ := ∑ j : H.ConnectedComponent,((members M j).card:ℝ)^2
    let S₃ := ∑ j : H.ConnectedComponent,((members M j).card:ℝ)^3
    let M₂ := ((univ.filter (fun v => r v=2)).card:ℝ)
    let p := d n/n
    let s := 1+p*S₂
    let t := p^2*S₃
    let α := M₂*p^2*retainedMass s (S₂/n*k) t F
    let K := ⌈K₀*n/(q*(d n)^4)⌉₊
    let w := sqrt (n/(q*(d n)^3))
    RetainedCenter ((M.slow.card:ℝ)/n) (M₂*p^2) s (S₂/n) t (B*n/(d n)^4) kH F →
    manuscriptDeadlineMask M order c (d n) q B C_A a₀ C₀ C_m kH → α^2*p*S₃*K/w^2≤C := by
  let lo := 1/(2*c)/2
  let A := 1/lo+(2/c)*B
  let T := 2/c^3
  have lop : 0<lo := by dsimp only [lo]; positivity
  have Ap : 0<A := by dsimp only [A]; positivity
  have Tp : 0<T := by dsimp only [T]; positivity
  obtain ⟨_,_,_,_,_,_,_,_,geo⟩ := uniform_retained_centers cp qp Bp largeB pos lower upper
  have rat := (deadline_mask_small_terms 0 pos lower upper).2 4 (by decide)
  simp only [pow_zero,mul_one] at rat
  refine ⟨2*A^2*T*K₀,by positivity,?_⟩
  filter_upwards [geo,deadline_uniform_growth 1 zero_lt_one pos lower upper,
    rat.eventually (gt_mem_nhds Kp),eventually_gt_atTop (0:ℕ)] with n centers grow small nz
  intro q qq k r rv H inst S ord scan walk kH F M order S₂ S₃ M₂ p s t α K w center mask
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have d1 : 1≤d n := by linarith only [grow.1]
  have dp := zero_lt_one.trans_le d1
  have rp := qp.trans_le qq.1
  obtain ⟨rows,_,_,count,sus,third,two,_,_,_⟩ := physical_mask_inputs r rv H S ord scan walk cp dp mask
  let M₁ := ((univ.filter fun v => r v=1).card:ℝ)
  have hcen : RetainedCenter (((n:ℝ)-M₁)/n) (M₂*p^2) s (S₂/n) t (B*n/(d n)^4) kH F := by
    rw [show (n:ℝ)-M₁=(M.slow.card:ℝ) from rows.symm]; exact center
  obtain ⟨k',F',_,uniq,_,_,_,_,stat,slope,_⟩ := centers q M₁ M₂ S₂ S₃ qq.1 qq.2
    (Nat.cast_nonneg _) count two sus third
  obtain ⟨rfl,rfl⟩ := uniq kH F hcen
  have pop : M₂≤n := by
    dsimp only [M₂]
    exact_mod_cast (show (univ.filter (fun v : Fin n => r v=2)).card≤n by simpa only [card_univ,Fintype.card_fin] using card_filter_le univ (fun v : Fin n => r v=2))
  have sz : S₂/n≤2/c := (div_le_iff₀ np).mpr ((sus.2).trans_eq (by ring))
  have card : S.val.card=k := (Finset.mem_powersetCard.mp S.property).2
  have bound := mask.2.2.2.2.2.2.2.2.1
  change |(S.val.card:ℝ)-kH|≤(B*(Fintype.card (Fin n))/(d n)^4/(log (Fintype.card (Fin n)))^5)/C_m at bound
  rw [Fintype.card_fin,card] at bound
  have Hn : 0≤B*n/(d n)^4 := by positivity
  have L : 1≤log (n:ℝ) := by linarith only [grow.2.2.1]
  have gap := bound.trans ((div_le_self (by positivity) cm).trans (div_le_self Hn (one_le_pow₀ L)))
  have Spos : 0≤S₂ := sum_nonneg (fun _ _ => sq_nonneg _)
  have coeff : |α|≤A/d n := shifted_phase_coefficient np d1 lop (by positivity) Bp.le
    (Nat.cast_nonneg _) pop Spos sz gap slope stat
  have one : 1≤K₀*n/(q*(d n)^4) := by
    apply (le_div_iff₀ (mul_pos rp (pow_pos dp 4))).mpr
    have high := (div_lt_iff₀ np).mp small
    exact (one_mul _).le.trans ((mul_le_of_le_one_left (pow_nonneg dp.le 4) qq.2).trans high.le)
  exact original_energy_scale_price np dp rp Kp Tp.le one coeff (third.2.trans_eq (by dsimp only [T]; ring))
end GTAll.Service
