import GTAll.RetainedCenterStationarity

namespace GTAll.Quenched
open Filter Topology

/-- Exact normalized rank and budget identities at a zero stationary center.
Both equalities retain the intercept of the sampled quadratic mass and its
curvature term. The symbols t₀,h₀ are the printed deterministic equivalents. -/
theorem stationary_center_ratios {n c d q L M s γ t F k : ℝ} (np : 0<n) (cp : 0<c) (dp : 0<d) (qp : 0<q)
    (Lp : 0<L) (sp : 0<s-t*F) (sm : 0<s-t*F/2)
    (zero : retainedQueue (L*k) M s (γ*k) t F=0)
    (stat : M*retainedMass s (γ*k) t F*(s-t*F)=1) :
    let t₀ := c*n/(q*d^3)
    let h₀ := c^2*n/(q*d^4)
    let ρ := retainedMass s (γ*k) t F
    F/h₀=(ρ/t₀-(γ*k)/t₀)/((s-t*F/2)*c/d) ∧
      k/(h₀/2)=(2*(F/h₀)-(ρ/t₀)/((s-t*F)*c/d))/L := by
  let t₀ := c*n/(q*d^3)
  let h₀ := c^2*n/(q*d^4)
  let ρ := retainedMass s (γ*k) t F
  have t₀p : 0<t₀ := by dsimp [t₀]; positivity
  have h₀p : 0<h₀ := by dsimp [h₀]; positivity
  have unit : h₀=t₀*(c/d) := by dsimp [h₀,t₀]; ring
  have ρeq : ρ-γ*k=(s-t*F/2)*F := by dsimp [ρ,retainedMass]; ring
  have z : L*k+M*ρ^2/2-F=0 := zero
  change M*ρ*(s-t*F)=1 at stat
  have sq : M*ρ^2*(s-t*F)=ρ := by linear_combination ρ*stat
  have budget : (2*L*k-2*F)*(s-t*F)= -ρ := by linear_combination 2*(s-t*F)*z-sq
  have raw : 2*k=(2*F-ρ/(s-t*F))/L := by
    rw [eq_div_iff Lp.ne',eq_sub_iff_add_eq]
    field_simp [sp.ne']
    linear_combination budget
  dsimp only
  change F/h₀=(ρ/t₀-γ*k/t₀)/((s-t*F/2)*c/d) ∧ k/(h₀/2)=(2*(F/h₀)-(ρ/t₀)/((s-t*F)*c/d))/L
  rw [unit]
  constructor
  · rw [←sub_div,ρeq]
    generalize hv : s-t*F/2=v at sm ⊢
    field_simp [sm.ne']
    ring
  · rw [show k/(t₀*(c/d)/2)=(2*k)/(t₀*(c/d)) by ring,raw]
    field_simp [sp.ne',Lp.ne']
    ring

/-- The three equivalences in eq:qc-center-scales follow simultaneously
from the four normalized coefficient limits and the two exact identities.
Written on arbitrary filters, so deterministic or high-probability
subsequence applications may use the same algebraic transfer. -/
theorem center_ratio_limits {ι : Type*} {l : Filter ι}
    {mass intercept avSlope slope leaf rank seed : ι → ℝ}
    (m : Tendsto mass l (𝓝 1)) (e : Tendsto intercept l (𝓝 0))
    (av : Tendsto avSlope l (𝓝 1)) (sp : Tendsto slope l (𝓝 1)) (ll : Tendsto leaf l (𝓝 1))
    (r : ∀ᶠ i in l,rank i=(mass i-intercept i)/avSlope i)
    (k : ∀ᶠ i in l,seed i=(2*rank i-mass i/slope i)/leaf i) :
    Tendsto rank l (𝓝 1) ∧ Tendsto seed l (𝓝 1) := by
  have rr := (m.sub e).div av (by norm_num : (1:ℝ)≠0)
  have rankLim : Tendsto rank l (𝓝 1) := (by simpa only [sub_zero,div_one] using rr : Tendsto _ _ (𝓝 (1:ℝ))).congr' (r.mono (fun _ eq => eq.symm))
  have kk := ((rankLim.const_mul 2).sub (m.div sp (by norm_num))).div ll (by norm_num)
  norm_num at kk
  exact ⟨rankLim,kk.congr' (k.mono (fun _ eq => eq.symm))⟩

end GTAll.Quenched
