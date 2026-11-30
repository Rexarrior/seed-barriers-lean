import GTAll.CubicSeedMargins

namespace GTAll.CubicPassage
open GTAll.CubicFold
set_option autoImplicit false

/-- Choose the same T for the fold geometry and the continuation bands. -/
theorem band_scale {B₀ B₁ K₀ L₀ L₁ C : ℝ} (lp : 0<L₀) (cp : 0≤C) :
    ∃ T ε : ℝ,1≤T ∧ 0<ε ∧ ε≤1 ∧ B₁≤L₀*T^2/48 ∧ K₀≤L₀*T/24 ∧ C*ε≤L₀/4 ∧
      ∀ p∈box B₀ B₁ K₀ L₀ L₁,Q p.1 p.2.1 p.2.2 T < -1 := by
  obtain ⟨T,ε,t1,ep,e1,bnd,knd,slope⟩ := choose_middle (Bmax:=B₁+1) (Kmax:=K₀) lp cp
  have tp : 0<T := by linarith
  refine ⟨T,ε,t1,ep,e1,by linarith,knd,slope,?_⟩
  rintro ⟨b,k,l⟩ hp
  obtain ⟨hb,hk,hl⟩ := hp
  change b-k*T-l*T^2/2 < -1
  nlinarith only [hb.2,bnd,mul_le_mul_of_nonneg_right hk.1 tp.le,mul_le_mul_of_nonneg_right knd tp.le,
    mul_le_mul_of_nonneg_right hl.1 (sq_nonneg T),mul_pos lp (sq_pos_of_pos tp)]
end GTAll.CubicPassage
