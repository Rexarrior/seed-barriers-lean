import GTAll.QuenchedOriginalStripRounding
import GTAll.QuenchedDeadlineStripPrice
namespace GTAll.Service
open Real

/-- Combine the exact floor, ceiling, endpoint renormalization and
physical energy budget into the manuscript's two terms in β_n. -/
theorem printed_bridge_numerics {n d q qmin B K₀ C J ℓ F α w S A : ℝ}
    (np : 0<n) (dp : 0<d) (qp : 0<qmin) (ql : qmin≤q) (q1 : q≤1)
    (bp : 0<B) (bk : B≤K₀) (cp : 0≤C) (jp : 3≤J) (lp : 0<ℓ)
    (sparse : d^4≤n) (sn : 0≤S) (an : 0≤A) :
    let H := B*n/d^4
    let Δ := H/ℓ^2
    let l := ⌊F-(J+1)*Δ⌋₊
    let u := ⌈F-(J-1)*Δ⌉₊
    let a := ⌊F⌋₊
    let K := ⌈K₀*n/(q*d^4)⌉₊
    let D := C*d^2*ℓ
    let p := d/n
    let P₀ := (K₀/qmin+1)*C
    F∈Set.Icc 0 H → 1≤Δ → α^2*p*S*K/w^2≤A →
    l≤a ∧ u≤a ∧ a≤K ∧ ∀ t : ℝ,
      2*(t*α/w)^2*(32*p*((a-l:ℕ):ℝ)*S+(2*(a:ℝ)*p*D)^2*((a:ℝ)*p)*S)≤
        t^2*(64*A*(J+2)+8*A*P₀^2)*(1/ℓ^2+ℓ^2/d^2) := by
  intro H Δ l u a K D p P₀ inside wide energy
  have rp := qp.trans_le ql
  have hn : 0≤H := by dsimp only [H]; positivity
  have kp := bp.le.trans bk
  have pn : 0≤p := (div_pos dp np).le
  have dn : 0≤D := by dsimp only [D]; positivity
  have lp2 := sq_pos_of_pos lp
  have hK : H≤(K:ℝ) := by
    apply le_trans _ (Nat.le_ceil _)
    calc H ≤ K₀*n/d^4 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right bk np.le) (pow_nonneg dp.le _)
         _ ≤ K₀*n/(q*d^4) := div_le_div_of_nonneg_left (mul_nonneg kp np.le) (mul_pos rp (pow_pos dp _))
           (mul_le_of_le_one_left (pow_nonneg dp.le 4) q1)
  have scale : ℓ^2≤K := ((one_le_div lp2).mp wide).trans hK
  have strip := original_floor_strip_width (K:=K) inside.1 (by linarith : 0≤J+1) lp hK scale hn
  have hi : (a:ℝ)≤K := (Nat.floor_le inside.1).trans (inside.2.trans hK)
  have upper : u≤a := by
    apply Nat.ceil_le.mpr
    have fl := Nat.lt_floor_add_one F
    have paid := mul_le_mul (show (1:ℝ)≤J-1 by linarith) wide zero_le_one (by linarith)
    change F<(a:ℝ)+1 at fl
    linarith only [fl,paid]
  refine ⟨strip.1,upper,by exact_mod_cast hi,?_⟩
  intro t
  have ncost := normalized_bridge_budget (α:=α) (t:=t) pn sn dn (Nat.cast_nonneg a) hi strip.2
    (show 0≤(J+2)/ℓ^2 by positivity) energy
  have kd := original_cap_times_probability np dp qp ql kp cp lp.le sparse
  change (K:ℝ)*p*D≤P₀*(ℓ/d) at kd
  have sq := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (Nat.cast_nonneg K) pn) dn) kd 2
  apply ncost.trans
  rw [mul_assoc (t^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
  have sterm := mul_le_mul_of_nonneg_left sq (show 0≤8*A by positivity)
  let c₁ := 64*A*(J+2)
  let c₂ := 8*A*P₀^2
  have cpos : 0≤c₁ := by dsimp [c₁]; positivity
  have cpos₂ : 0≤c₂ := by dsimp [c₂]; positivity
  calc _ ≤ c₁*(1/ℓ^2)+c₂*(ℓ^2/d^2) := by
             dsimp only [c₁,c₂]
             calc _ ≤ 64*A*((J+2)/ℓ^2)+8*A*(P₀*(ℓ/d))^2 := add_le_add_left sterm _
                  _ = _ := by ring
       _ ≤ _ := by
             change _≤(c₁+c₂)*(1/ℓ^2+ℓ^2/d^2)
             nlinarith only [mul_nonneg cpos (div_nonneg (sq_nonneg ℓ) (sq_nonneg d)),
               mul_nonneg cpos₂ (one_div_nonneg.mpr lp2.le)]
end GTAll.Service
