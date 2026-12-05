import GTAll.CubicPhysicalTile

namespace GTAll.CubicPassage
open MeasureTheory GTAll.Clocks GTAll.ClockMargins
set_option autoImplicit false

/-- The late interval has order-n exponents; the proof keeps the unreduced
    physical population and the actual integer grid. -/
theorem late_clock {ρ U : ℝ} (rp : 0<ρ) (up : 0≤U) :
    ∃ A c : ℝ,0<A ∧ 0<c ∧ ∀ (n k : ℕ) [Nonempty (Fin n)] [Nonempty (Fin (endCount k))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (deg : Fin n → ℕ) (ν : Fin n → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i))) (a : ℕ) (ha : a≤Fintype.card (Fin n))
    {d l r : ℝ},1≤d → (endCount k:ℝ)=n*d → 0≤l → l≤r → r≤U →
    (∀ i,(deg i:ℝ)≤2*d) → (∀ i,∀ᵐ j ∂ν i,0<j) → 0<a →
    1≤ρ*n*d → (inputLaw deg ν a ha).real (deviation idx ν a l r (ρ*n*d))≤A*(1+d)*Real.exp (-c*n) := by
  let E := Real.exp (4*U)
  let F := Real.exp (2*U)
  let K := 1+8*E*U+4*F*ρ+8+4*ρ+8
  have Ep : 0<E := Real.exp_pos _
  have Fp : 0<F := Real.exp_pos _
  have kp : 0<K := by dsimp [K]; positivity
  refine ⟨10+64*U/ρ,ρ^2/K,by positivity,by positivity,?_⟩
  intro n k _ _ _ _ deg ν _ idx a ha d l r d1 size l0 lr rU cap pos ap large
  let e := ρ*n*d
  let M := (endCount k:ℝ)
  let V := varianceBudget deg ν (2*d) (hitProb r)
  let Z := (n:ℝ)*d^2
  let N := ⌈4*(r-l)*(n*(2*d)^2)/e⌉₊+1
  have hn : 0<n := Fintype.card_fin n ▸ Fintype.card_pos
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have dp : 0<d := by linarith
  have r0 := l0.trans lr
  have rd := sub_nonneg.mpr lr
  have ep : 0<e := by dsimp [e]; positivity
  have mp : 0<M := by change 0<(endCount k:ℝ); rw [size]; exact mul_pos np dp
  have zp : 0<Z := by dsimp [Z]; positivity
  have z0 := (clock_time_hit r0).1.1
  have vp : 0≤V := variance_budget_nonneg deg ν z0
  have vtx : V≤4*Z := by
    apply (min_le_left _ _).trans_eq
    simp only [Fintype.card_fin]; dsimp [Z]; ring
  have a' : (a:ℝ)≤n := by exact_mod_cast ha.trans_eq (Fintype.card_fin n)
  have se : 2*(a:ℝ)*(2*d)^2≤8*Z := by dsimp [Z]; linear_combination (8*d^2)*a'
  have jump : (2*d)*e=2*ρ*Z := by dsimp [e,Z]; ring
  have nz : n*d≤Z := by dsimp [Z]; nlinarith only [mul_nonneg (mul_nonneg np.le dp.le) (sub_nonneg.mpr d1)]
  have work : M*r≤U*Z := by
    rw [show M=(n:ℝ)*d from size]
    exact (mul_le_mul_of_nonneg_left rU (mul_nonneg np.le dp.le)).trans (by convert mul_le_mul_of_nonneg_left nz up using 1; ring)
  have one : e≤ρ*Z := by dsimp [e]; convert mul_le_mul_of_nonneg_left nz rp.le using 1; ring
  have e4 := Real.exp_le_exp.mpr (by linarith : 4*r≤4*U)
  have e2 := Real.exp_le_exp.mpr (by linarith : 2*r≤2*U)
  have mart := mul_le_mul e4 work (mul_nonneg mp.le r0) Ep.le
  have rate := mul_le_mul e2 one ep.le Fp.le
  have av : 0<2*(V+2*d*e/3) := by positivity
  have full : 0<2*(4*Real.exp (4*r)*M*r+2*Real.exp (2*r)*e/3) := by positivity
  have adeg : 0<(a:ℝ) := by exact_mod_cast ap
  have unit : e^2*(1:ℝ)^5/(n:ℝ)=ρ^2*Z := by dsimp [e,Z]; field_simp; ring
  have cunit : (K/ρ^2)*(e^2*(1:ℝ)^5/(n:ℝ))=K*Z := by rw [unit]; field_simp; ring
  have base := queue_exponents (e:=e) (a:=(a:ℝ)) (D:=2*d) (V:=V) (r:=r) (M:=M) (N:=(N:ℝ)) (n:=(n:ℝ)) (d:=1) (K:=K/ρ^2) ep zero_lt_one (by positivity) (Nat.cast_nonneg _) (a=n) full av (by positivity)
  rw [cunit] at base
  have subw : 8*E*U+4*F*ρ≤K := by dsimp [K]; linarith
  have subv : 8+4*ρ≤K := by dsimp [K]; linarith [mul_nonneg (mul_nonneg Ep.le up) (by norm_num : (0:ℝ)≤8),mul_nonneg Fp.le rp.le]
  have subs : 8≤K := by linarith only [subv,rp]
  change _≤E*(U*Z) at mart
  change _≤F*(ρ*Z) at rate
  have dw : 2*(4*Real.exp (4*r)*M*r+2*Real.exp (2*r)*e/3)≤K*Z := by
    linear_combination (norm := ring_nf) 8*mart + (4/3)*rate + Z*subw
    dsimp only [Z]
    nlinarith only [show 0≤F*ρ*(n:ℝ)*d^2 by positivity]
  have dv : 2*(V+2*d*e/3)≤K*Z := by
    linear_combination (norm := ring_nf) 2*vtx + (2/3)*jump + Z*subv
    dsimp only [Z]
    nlinarith only [show 0≤ρ*(n:ℝ)*d^2 by positivity]
  have norm := base dw dv (se.trans (mul_le_mul_of_nonneg_right subs zp.le))
  have den : r-l≤U := (sub_le_self _ l0).trans rU
  have budget : 4*(r-l)*(n*(2*d)^2)/e≤16*U/ρ*d := by
    apply (div_le_iff₀ ep).mpr
    rw [show 16*U/ρ*d*e=16*U*n*d^2 by dsimp [e]; field_simp; ring]
    linear_combination (16*n*d^2)*den
  have grid : (N:ℝ)≤2+16*U/ρ*d := by
    dsimp only [N]; push_cast
    linarith only [budget,Nat.ceil_lt_add_one (show 0≤4*(r-l)*(n*(2*d)^2)/e by positivity)]
  have pre : 2+4*(N:ℝ)≤(10+64*U/ρ)*(1+d) := by
    linear_combination (norm := ring_nf) 4*grid
    linarith only [mul_nonneg up (inv_nonneg.mpr rp.le),dp]
  have expId : -(1/(K/ρ^2))*((n:ℝ)/(1:ℝ)^5)= -(ρ^2/K)*n := by field_simp
  rw [expId] at norm
  have upper := queue_concentration deg ν k idx l0 lr (by positivity : 0<2*d) large cap pos ap ha
  change (inputLaw deg ν a ha).real (deviation idx ν a l r e)≤_ at upper
  simp only [Fintype.card_fin] at upper
  exact upper.trans (norm.trans (mul_le_mul_of_nonneg_right pre (Real.exp_pos _).le))
end GTAll.CubicPassage
