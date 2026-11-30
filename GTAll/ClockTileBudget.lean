import GTAll.ClockExponentCost

namespace GTAll.ClockMargins
open MeasureTheory Finset GTAll.Clocks
set_option autoImplicit false

inductive Zone where
  | early | middle | late

noncomputable def tileError (q : Zone) (ρ n d s : ℝ) : ℝ := match q with
  | .early => ρ*n/d^3
  | .middle => ρ*n*d^3*s^2
  | .late => ρ*n*d

structure Tile (q : Zone) (L β n d s u r : ℝ) : Prop where
  left : 0≤u
  ordered : u≤r
  horizon : r≤clockTime β
  shape : match q with
    | .early => u=0 ∧ hitProb r≤L/d^3
    | .middle => L/d^3≤s ∧ hitProb r≤2*s
    | .late => True

theorem variance_budget_nonneg {I : Type*} [Fintype I] (deg : I → ℕ) (ν : I → Measure ℕ) {D z : ℝ} (zp : 0≤z) :
    0≤varianceBudget deg ν D z := by
  apply le_min (by positivity) (sum_nonneg (fun i _ => ?_))
  unfold varianceTerm; positivity

/-- Provides one table of constants before the varying graph, by comparing
    every original denominator on each of the three distinct scales. -/
theorem tile_parameters (L β ρ B C : ℝ) (lp : 0<L) (bp : 0<β) (b1 : β<1) (rp : 0<ρ)
    (Bp : 0<B) (Cp : 0≤C) :
    ∃ v j a w A : ℝ,0≤v ∧ 0≤j ∧ 0≤a ∧ 0≤w ∧ 0≤A ∧
    ∀ (q : Zone) (n : ℕ) (deg : Fin n → ℕ) (ν : Fin n → Measure ℕ)
      (k : ℕ) {d s u r : ℝ},0<n → 1≤d → (∀ i,(deg i:ℝ)≤2*d) →
      (∀ i,(ν i).real {1}≤C/d) → (k:ℝ)≤B*n/d^4 → Tile q L β n d s u r →
      let e := tileError q ρ n d s
      let unit := e^2*d^5/n
      let N := ⌈4*(r-u)*(n*(2*d)^2)/e⌉₊+1
      varianceBudget deg ν (2*d) (hitProb r)≤v*unit ∧ 2*d*e≤j*unit ∧
        2*k*(2*d)^2≤a*unit ∧ n*d*r≤w*unit ∧ (N:ℝ)≤A*(1+d^2) := by
  let U := 1/(1-β)
  have Up : 0<U := div_pos zero_lt_one (sub_pos.mpr b1)
  let X := 1+L/ρ^2+2/(ρ^2*L^3)
  let Y := 1+L^2/ρ^2+4/(ρ^2*L^2)
  let Z := 1+1/ρ^2+1/(ρ^2*L^4)
  let j := 1+2/ρ+2/(ρ*L^2)
  let w := 1+U*L/ρ^2+2*U/(ρ^2*L^3)+U/ρ^2
  let A := 4+16*U*L/ρ+32*U/(ρ*L)+16*U/ρ
  let v := (8*C+2)*X+8*Y+4/ρ^2
  have Xp : 0<X := by dsimp [X]; positivity
  have Yp : 0<Y := by dsimp [Y]; positivity
  have Zp : 0<Z := by dsimp [Z]; positivity
  have jp : 0<j := by dsimp [j]; positivity
  have wp : 0<w := by dsimp [w]; positivity
  have vp : 0<v := by dsimp [v]; positivity
  have Ap : 0<A := by dsimp [A]; positivity
  refine ⟨v,j,8*B*Z,w,A,vp.le,jp.le,by positivity,wp.le,Ap.le,?_⟩
  intro q n deg ν k d s u r hn d1 degree one seeds tiles
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have dp : 0<d := by linarith
  have r0 := tiles.left.trans tiles.ordered
  have hz := clock_time_hit r0
  have βtime := clock_inverse bp.le le_rfl b1
  have rz : hitProb r≤β := by
    by_contra! contra
    have inc : clockTime β<clockTime (hitProb r) :=
      neg_lt_neg (Real.log_lt_log (sub_pos.mpr hz.1.2) (sub_lt_sub_left contra 1))
    rw [hz.2] at inc; exact (not_lt_of_ge tiles.horizon) inc
  have len : r≤U*hitProb r := by
    apply hz.2.ge.trans; convert (clock_inverse hz.1.1 rz b1).2.2 using 1; dsimp [U]; ring
  have upper : r≤U := (tiles.horizon.trans βtime.2.2).trans (by
    dsimp [U]; exact div_le_div_of_nonneg_right b1.le (sub_pos.mpr b1).le)
  have vtx := vertex_budget deg ν d1 Cp hz.1.1 degree one
  rw [Fintype.card_fin] at vtx
  have seed := seed_table d1 k seeds
  have common {Q x y z m h a' r' t' : ℝ} (Qp : 0≤Q)
      (x0 : n*d^2*hitProb r≤x*Q) (y0 : n*d^4*(hitProb r)^2≤y*Q)
      (z0 : (n:ℝ)/d^2≤z*Q) (m0 : 2*d*h≤m*Q) (r0' : n*d*r≤r'*Q)
      (grid : a'≤2+t'*d^2) (xb : x≤X) (yb : y≤Y) (zb : z≤Z) (mb : m≤j) (rb : r'≤w) (tb : t'≤A) :
      varianceBudget deg ν (2*d) (hitProb r)≤v*Q ∧ 2*d*h≤j*Q ∧ 2*k*(2*d)^2≤(8*B*Z)*Q ∧
        n*d*r≤w*Q ∧ a'≤A*(1+d^2) := by
    have vx := mul_le_mul_of_nonneg_left (x0.trans (mul_le_mul_of_nonneg_right xb Qp)) (by positivity : 0≤8*C+2)
    have vy := y0.trans (mul_le_mul_of_nonneg_right yb Qp)
    refine ⟨?_,m0.trans (mul_le_mul_of_nonneg_right mb Qp),?_,r0'.trans (mul_le_mul_of_nonneg_right rb Qp),?_⟩
    · apply vtx.trans
      have combined := add_le_add vx (mul_le_mul_of_nonneg_left vy (by norm_num : (0:ℝ)≤8))
      calc
        _ ≤ (8*C+2)*(X*Q)+8*(Y*Q) := by convert combined using 1; ring
        _ = ((8*C+2)*X+8*Y)*Q := by ring
        _ ≤ v*Q := mul_le_mul_of_nonneg_right (by dsimp [v]; linarith [show 0≤4/ρ^2 by positivity]) Qp
    · have bz := z0.trans (mul_le_mul_of_nonneg_right zb Qp)
      apply seed.trans
      convert mul_le_mul_of_nonneg_left bz (by positivity : 0≤8*B) using 1 <;> ring
    · have A2 : 2≤A := by dsimp [A]; first | positivity | apply sub_nonneg.mp; ring_nf; positivity
      nlinarith only [grid,mul_le_mul_of_nonneg_right tb (sq_nonneg d),A2]
  cases q with
  | early =>
    obtain ⟨left,small⟩ := tiles.shape
    obtain ⟨a,b,c,m,r'⟩ := early_scales lp rp np d1 Up.le hz.1.1 small len
    subst u
    have final := len.trans (mul_le_mul_of_nonneg_left small Up.le)
    have grid := early_grid (K:=U) (L:=L) rp np dp r0 (by convert final using 1; ring)
    simp only [tileError,sub_zero]
    apply common (by positivity) a b c m r' grid <;> dsimp [X,Y,Z,j,w,A] <;> first | positivity | apply sub_nonneg.mp; ring_nf; positivity
  | middle =>
    obtain ⟨starts,small⟩ := tiles.shape
    obtain ⟨a,b,c,m,r'⟩ := middle_scales lp rp np d1 Up.le starts hz.1.1 small len
    have span : r-u≤(2*U)*s := by nlinarith only [tiles.left,len,mul_le_mul_of_nonneg_left small Up.le]
    have grid := middle_grid (2*U) ρ L n d s (by positivity) rp lp np dp starts tiles.ordered span
    simp only [tileError]
    apply common (by positivity) a b c m r' grid <;> dsimp [X,Y,Z,j,w,A] <;> first | positivity | apply sub_nonneg.mp; ring_nf; positivity
  | late =>
    obtain ⟨b,c,m,t⟩ := late_scales rp np d1 Up.le upper
    let Q := (ρ*n*d)^2*d^5/n
    have Qp : 0<Q := by dsimp [Q]; positivity
    have cap := min_le_left (n*(2*d)^2:ℝ) (∑ i,varianceTerm (deg i) (ν i) (hitProb r))
    have span_nonneg := sub_nonneg.mpr tiles.ordered
    have den : 0≤4*(r-u)*(n*(2*d)^2)/(ρ*n*d) := by positivity
    have a := Nat.ceil_lt_add_one den
    have t0 : r-u≤U := by linarith only [upper,tiles.left]
    have grid : 4*(r-u)*(n*(2*d)^2)/(ρ*n*d)≤16*U/ρ*d := by
      convert mul_le_mul_of_nonneg_right t0 (by positivity : 0≤16/ρ*d) using 1 <;> field_simp <;> ring
    simp only [tileError]
    refine ⟨?_,?_,?_,?_,?_⟩
    · change min _ _≤_; rw [Fintype.card_fin]; apply (cap.trans b).trans
      exact mul_le_mul_of_nonneg_right (by dsimp [v]; apply sub_nonneg.mp; ring_nf; positivity) Qp.le
    · exact m.trans (mul_le_mul_of_nonneg_right (by dsimp [j]; apply sub_nonneg.mp; ring_nf; positivity) Qp.le)
    · have z : 1/ρ^2≤Z := by dsimp [Z]; apply sub_nonneg.mp; ring_nf; positivity
      have lim := c.trans (mul_le_mul_of_nonneg_right z Qp.le)
      nlinarith only [seed,mul_le_mul_of_nonneg_left lim (by positivity : 0≤8*B),show 8*B*n/d^2=8*B*((n:ℝ)/d^2) by ring]
    · exact t.trans (mul_le_mul_of_nonneg_right (by dsimp [w]; apply sub_nonneg.mp; ring_nf; positivity) Qp.le)
    · push_cast
      have d2 : d≤d^2 := by nlinarith only [mul_nonneg dp.le (sub_nonneg.mpr d1)]
      have A2 : 2≤A := by dsimp [A]; first | positivity | apply sub_nonneg.mp; ring_nf; positivity
      have coeff : 16*U/ρ≤A := by dsimp [A]; first | positivity | apply sub_nonneg.mp; ring_nf; positivity
      have mult := grid.trans (mul_le_mul coeff d2 dp.le Ap.le)
      have bnd := a.le.trans (add_le_add_right mult 1)
      calc
        _ ≤ (A*d^2+1)+1 := add_le_add_right bnd 1
        _ ≤ A*(1+d^2) := by linarith only [A2]

end GTAll.ClockMargins
