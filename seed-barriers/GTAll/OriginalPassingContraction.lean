import GTAll.OriginalContractionScalePayments
import GTAll.DeadlineGraphMaskInputs
import GTAll.RetainedUniformCenter

namespace GTAll.Service
open Finset Filter Topology Real GTAll.Quenched
open Classical
local instance (priority := 2000) gainFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
set_option maxHeartbeats 900000

/-- Uniform positive margin and full service allowance, on every frozen
graph for which an actual seed set passes the manuscript mask. Both the
ceiling and the smaller floored cap are the manuscript's. -/
theorem passing_original_contraction {d : ℕ → ℝ} {c qmin B K₀ C_A a₀ C₀ C_m : ℝ}
    (cp : 0<c) (qp : 0<qmin) (Bp : 0<B) (Kp : 0<K₀) (largeB : 4<(B*qmin/2)*(1/(2*c))^2)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0)) :
    ∃ A>0,∀ᶠ n : ℕ in atTop,∀ q∈Set.Icc qmin 1,∀ (k : ℕ) (r : Fin n → ℕ), (∀ v,0<r v) →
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
    let ρ := retainedMass s (S₂/n*kH) t F
    let ℓ := log n
    let b := ⌊(1-4/ℓ^2)*min ρ (c*n/(q*(d n)^3))⌋₊
    let K := ⌈K₀*n/(q*(d n)^4)⌉₊
    let capped := graphModel r H ∅ (fun _ => 0) (labelOrder scan) (graphWalk r H walk) b K none
    let g := gain capped p
    let U := u₀ capped p
    RetainedCenter ((M.slow.card:ℝ)/n) (M₂*p^2) s (S₂/n) t (B*n/(d n)^4) kH F →
    manuscriptDeadlineMask M order c (d n) q B C_A a₀ C₀ C_m kH →
    2/ℓ^2≤1-(1+U)*g ∧ g*(b+U*K)/(1-(1+U)*g)≤A*K*ℓ^2 := by
  let W := c/qmin
  let lo := 1/(2*c)/2
  let hi := 1+2/c
  let T := 2*B/c^3
  have wp : 0<W := div_pos cp qp
  have lop : 0<lo := by dsimp only [lo]; positivity
  have hip : 0<hi := by dsimp only [hi]; positivity
  have Tp : 0<T := by dsimp only [T]; positivity
  let A := (W/(K₀*lo)+1)/2
  have Ap : 0<A := by dsimp only [A]; positivity
  obtain ⟨_,_,_,_,_,_,_,_,geo⟩ := uniform_retained_centers cp qp Bp largeB pos lower upper
  have fees := original_gain_scale_payments wp lop hip Tp.le Kp pos lower upper
  refine ⟨A,Ap,?_⟩
  filter_upwards [geo,fees,deadline_uniform_growth 1 zero_lt_one pos lower upper,eventually_gt_atTop (0:ℕ)]
    with n centers pay grow nz
  intro q qq k r rv H inst S ord scan walk kH F M order S₂ S₃ M₂ p s t ρ ℓ b K capped g U center mask
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have dp := zero_lt_two.trans_le grow.1
  have pp : 0<p := div_pos dp np
  have rp := qp.trans_le qq.1
  have L2 : 2≤ℓ := grow.2.2.1
  have lpow : 0<ℓ^2 := sq_pos_of_pos (zero_lt_two.trans_le L2)
  let ε := 1/ℓ^2
  have ep : 0<ε := one_div_pos.mpr lpow
  have small : 4*ε≤1 := by
    change 4*(1/ℓ^2)≤1
    rw [mul_one_div,div_le_one lpow]
    nlinarith only [L2,sq_nonneg (ℓ-2)]
  obtain ⟨rows,pop,_,count,sus,third,two,_,_,_⟩ := physical_mask_inputs r rv H S ord scan walk cp dp mask
  let M₁ := ((univ.filter fun v => r v=1).card:ℝ)
  have hcen : RetainedCenter (((n:ℝ)-M₁)/n) (M₂*p^2) s (S₂/n) t (B*n/(d n)^4) kH F := by
    rw [show (n:ℝ)-M₁=(M.slow.card:ℝ) from rows.symm]
    exact center
  obtain ⟨k',F',_,uniq,_,_,_,_,stat,slope,_,dis,limit,_⟩ := centers q M₁ M₂ S₂ S₃ qq.1 qq.2
    (Nat.cast_nonneg _) count two sus third
  obtain ⟨rfl,rfl⟩ := uniq kH F hcen
  have slopep : 0<s-t*F := (mul_pos lop dp).trans_le slope
  have twoN : 0≤M₂*p^2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have mpos : 0≤ρ := by
    by_contra! neg
    have wrong := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos twoN neg.le) slopep.le
    change M₂*p^2*ρ*(s-t*F)=1 at stat
    linarith only [wrong,stat]
  have price : 0≤c*n/(q*(d n)^3) := by positivity
  have one : 1-4/ℓ^2=1-4*ε := by dsimp only [ε]; ring
  have bc : (b:ℝ)≤W*n/(d n)^3 := by
    have non : 0≤1-4/ℓ^2 := by rw [one]; exact sub_nonneg.mpr small
    have h := Nat.floor_le (mul_nonneg non (le_min mpos price))
    have fp : 1-4/ℓ^2≤1 := sub_le_self _ (by positivity)
    apply h.trans ((mul_le_of_le_one_left (le_min mpos price) fp).trans ((min_le_right _ _).trans ?_))
    apply (div_le_div_of_nonneg_left (by positivity) (mul_pos qp (pow_pos dp 3))
      (mul_le_mul_of_nonneg_right qq.1 (pow_nonneg dp.le 3))).trans_eq
    dsimp only [W]; ring
  have Kb : K₀*n/(d n)^4≤K := by
    apply le_trans _ (Nat.le_ceil _)
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos rp (pow_pos dp 4))
      (mul_le_of_le_one_left (pow_nonneg dp.le 4) qq.2)
  have rect := retained_rectangle_inputs np grow.1 cp rp Bp count two sus third
  obtain ⟨_,_,_,_,_,_,_,smax,_,_⟩ := rect
  change 0≤t*F at dis
  change t*F≤T at limit
  obtain ⟨near,tail,capPrice⟩ := pay b K (s-t*F) s bc Kb slope (by linarith only [dis]) smax
    (by linarith only [limit])
  have Uid : s=1+U := rfl
  have Un : 0≤U := mul_nonneg pp.le (sum_nonneg fun _ _ => sq_nonneg _)
  have gn : 0≤g := sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg pp.le _)
  have slow : ∀ v∈capped.slow,2≤capped.threshold v := fun _ hv => (mem_filter.mp hv).2
  have sp : 0≤s := by rw [Uid]; linarith only [Un]
  have margin := stationary_original_gain_margin capped slow pp.le ep small mpos price slopep sp
    (by change b=_; dsimp only [b]; rw [one]) (by
      change ((M.slow.filter fun v => r v=2).card:ℝ)*p^2*ρ*(s-t*F)=1
      rw [pop]; exact stat) near (by simpa only [Fintype.card_fin] using tail)
  change 2*ε≤1-s*g at margin
  rw [Uid] at margin capPrice
  have charge := original_service_allowance_price gn Un (Nat.cast_nonneg K)
    (div_nonneg wp.le (mul_pos Kp lop).le) ep margin capPrice
  exact ⟨by convert margin using 1; dsimp only [ε]; ring,charge.trans_eq (by dsimp only [A,ε]; field_simp [lpow.ne'])⟩

end GTAll.Service
