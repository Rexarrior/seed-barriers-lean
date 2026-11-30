import GTAll.ReferenceFourthMomentPrices
import GTAll.ReferencePhysicalCenterScales

namespace GTAll.Quenched
open Filter Topology Finset Set

/-- The selected stationary rank and its natural floor are inside the full
accessible interval, including the fallback on an atypical environment. -/
theorem selected_floor_within_endpoint (v : ReferenceCoefficients) {N d B : ℝ}
    (nr : 0≤N) (bn : 0≤B) :
    (⌊(selectedCenter v N d B).2⌋₊:ℝ)≤B*N/d^4 := by
  classical
  have cap : 0≤B*N/d^4 := div_nonneg (mul_nonneg bn nr) (by positivity)
  unfold selectedCenter
  split_ifs with h
  · have inside := (Classical.choose_spec h).2.1
    exact (Nat.floor_le inside.1).trans inside.2
  · simpa using cap

/-- Finite fourth-moment comparison promoted to a limit on one filter.
The cubic power retained from the selected seed set and the full fourth
power come from the same components as the physical Bernoulli variances.
No maximal contact probability is a premise. -/
theorem fourth_price_variance_limit {I : Type*} (l : Filter I) (C : I → Type*)
    [∀ i,Fintype (C i)] [∀ i,DecidableEq (C i)] (z : ∀ i,C i → ℕ) (S : ∀ i,Finset (C i))
    (h : I → ℕ) (p a N d : I → ℝ) (K : ℝ) {v s : ℝ} (sp : 0<s)
    (domain : ∀ᶠ i in l,0<N i ∧ 0<d i ∧ 0≤p i ∧ p i≤1 ∧ (p i*h i)*(d i)^3≤K)
    (sum3 : Tendsto (fun i => (∑ j,(z i j:ℝ)^3)/(N i*(d i)^2)) l (𝓝 s))
    (lead : Tendsto (fun i => (a i)^2*(p i*h i)*(∑ j,(z i j:ℝ)^3)) l (𝓝 v))
    (lost : Tendsto (fun i => (∑ j∈S i,(z i j:ℝ)^3)/(N i*(d i)^2)) l (𝓝 0))
    (four : Tendsto (fun i => (d i)⁻¹*(∑ j,(z i j:ℝ)^4)/(N i*(d i)^4)) l (𝓝 0)) :
    Tendsto (fun i => (a i)^2*∑ j∈univ \ S i,(z i j:ℝ)^2*(1-p i)^(h i*z i j)*(1-(1-p i)^(h i*z i j))) l (𝓝 v) := by
  let T i := (a i)^2*(p i*h i)*(∑ j,(z i j:ℝ)^3)
  let V i := (a i)^2*∑ j∈univ \ S i,(z i j:ℝ)^2*(1-p i)^(h i*z i j)*(1-(1-p i)^(h i*z i j))
  let A i := (a i)^2*(p i*h i)*N i*(d i)^2
  have factor : Tendsto A l (𝓝 (v/s)) := by
    apply (lead.div sum3 sp.ne').congr'
    filter_upwards [domain,sum3.eventually (lt_mem_nhds sp)] with i ok pos
    have np := ok.1
    have dp := ok.2.1
    have sn := (div_pos_iff_of_pos_right (mul_pos np (sq_pos_of_pos dp))).mp pos
    dsimp only [A]
    field_simp [np.ne',dp.ne',sn.ne']; ring
  have upper := (factor.mul lost).add (((factor.mul four).const_mul ((3/2)*K)))
  simp only [mul_zero,add_zero] at upper
  have paid : Tendsto (fun i => T i-V i) l (𝓝 0) := by
    apply squeeze_zero' _ _ upper
    · filter_upwards [domain] with i ok
      exact (reference_variance_fourth_price (z i) (S i) (h i) ok.2.2.1 ok.2.2.2.1 (a i)).1
    · filter_upwards [domain] with i ok
      obtain ⟨np,dp,pn,pu,hcap⟩ := ok
      have raw := (reference_variance_fourth_price (z i) (S i) (h i) pn pu (a i)).2
      apply raw.trans
      let S₄ := ∑ j,(z i j:ℝ)^4
      let T₃ := ∑ j∈S i,(z i j:ℝ)^3
      let ph := p i*(h i:ℝ)
      have zn : 0≤S₄ := sum_nonneg fun _ _ => by positivity
      have coef : 0≤(3/2:ℝ)*(a i)^2*ph*S₄/(d i)^3 := by dsimp only [ph]; positivity
      have bound := mul_le_mul_of_nonneg_left hcap coef
      change (a i)^2*ph*T₃+3/2*(a i)^2*ph^2*S₄≤A i*(T₃/(N i*(d i)^2))+3/2*K*(A i*((d i)⁻¹*S₄/(N i*(d i)^4)))
      rw [show A i*(T₃/(N i*(d i)^2))=(a i)^2*ph*T₃ by dsimp only [A,ph]; field_simp [np.ne',dp.ne']; ring]
      apply add_le_add_left
      change (3/2*(a i)^2*ph*S₄/(d i)^3)*(ph*(d i)^3)≤_*K at bound
      calc 3/2*(a i)^2*ph^2*S₄ = (3/2*(a i)^2*ph*S₄/(d i)^3)*(ph*(d i)^3) := by field_simp [dp.ne']; ring
           _ ≤ _ := bound
           _ = _ := by dsimp only [A,ph]; field_simp [np.ne',dp.ne']; ring
  have result := lead.sub paid
  rw [sub_zero] at result
  apply result.congr
  intro i
  change T i-(T i-V i)=V i
  ring

end GTAll.Quenched
