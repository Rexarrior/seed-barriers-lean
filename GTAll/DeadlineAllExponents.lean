import GTAll.DeadlineTailSum

namespace GTAll.Quenched
open Real

/-- The two constants can be fixed before specifying n, the environment,
seed set or either observed rank. Four original finite tail costs are
absorbed in the manuscript η with at most 6(n+1) and 4 as prefactors. -/
theorem deadline_all_exponents {B a b C₁ C₂ C₃ α β γ : ℝ}
    (Bp : 0<B) (ap : 0<a) (bp : 0<b) (C1 : 0<C₁) (C2 : 0<C₂) (C3 : 0<C₃)
    (αp : 0<α) (βp : 0<β) (γp : 0<γ) :
    ∃ c₇>0,∃ c₈>0,∀ {n d ℓ u R V W D e m U : ℝ},0<n → 1≤d → 1≤ℓ →
      0≤u → u≤n → 0≤R → R≤n → 0≤V → 0≤W → 0<D → 0<U →
      V≤C₁*n/d → W≤C₂*n/d^4 → D≤C₃*d^2*ℓ → α*ℓ^2≤e →
      U≤β*ℓ^6/(B*n/d^4) → γ*(B*n/d^4)/ℓ^4≤m →
      let t := a*n/(d^3*ℓ^5)
      let z := b*n/(d^4*ℓ^5)
      (2*(u+1)*exp (-(t^2)/(2*(V+D*t/3)))+
      (2*(R+1)*exp (-(z^2)/(2*(W+z/3)))+2*exp (-(3*z/16))))+
      4*exp (-min (e^2/(8*(4*U))) (e/(4*(2/m))))≤
      6*(n+1)*exp (-c₇*n/(d^5*ℓ^10))+4*exp (-c₈*n/(d^4*ℓ^2)) := by
  let a₁ := a^2/(2*(C₁+C₃*a/3))
  let a₂ := b^2/(2*(C₂+b/3))
  let a₃ := 3*b/16
  let c₇ := min a₁ (min a₂ a₃)
  let c₈ := min (α^2/(32*β)) (α*γ/8)*B
  have p₇ : 0<c₇ := lt_min (by dsimp [a₁]; positivity) (lt_min (by dsimp [a₂]; positivity) (by dsimp [a₃]; positivity))
  have p₈ : 0<c₈ := mul_pos (lt_min (by positivity) (by positivity)) Bp
  refine ⟨c₇,p₇,c₈,p₈,?_⟩
  intro n d ℓ u R V W D e m U np d1 l1 un un' Rn Rn' Vn Wn Dp Up bv bw bD mar bud mn
  have dp := zero_lt_one.trans_le d1
  have lp := zero_lt_one.trans_le l1
  have Hp : 0<B*n/d^4 := by positivity
  have S : 0≤n/(d^5*ℓ^10) := by positivity
  obtain ⟨h₁,h₂,h₃⟩ := discrete_bernstein_exponents np d1 l1 ap bp Vn Wn Dp bv bw bD
  have clock := deadline_clock_exponent lp Hp αp βp γp Up mar bud mn
  have x : c₇≤a₁ := min_le_left _ _
  have y : c₇≤a₂ := (min_le_right _ _).trans (min_le_left _ _)
  have z : c₇≤a₃ := (min_le_right _ _).trans (min_le_right _ _)
  have ab : c₈*n/(d^4*ℓ^2)=min (α^2/(32*β)) (α*γ/8)*((B*n/d^4)/ℓ^2) := by dsimp [c₈]; ring
  dsimp only
  refine le_trans ?_ (four_tails_to_deadline_error np.le un Rn un' Rn' (x:=(a*n/(d^3*ℓ^5))^2/(2*(V+D*(a*n/(d^3*ℓ^5))/3))) (y:=(b*n/(d^4*ℓ^5))^2/(2*(W+(b*n/(d^4*ℓ^5))/3))) (z:=3*(b*n/(d^4*ℓ^5))/16) (w:=min (e^2/(8*(4*U))) (e/(4*(2/m)))) ?_ ?_ ?_ ?_)
  · simp only [neg_div,le_refl]
  · rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_right x S).trans h₁
  · rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_right y S).trans h₂
  · rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_right z S).trans h₃
  · exact ab.le.trans clock

end GTAll.Quenched
