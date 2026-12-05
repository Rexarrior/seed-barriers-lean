import GTAll.PhysicalPassage
import GTAll.ClockQueueMargins

namespace GTAll.ClockMargins
open Filter Finset MeasureTheory GTAll.TypedMargin GTAll.Clocks GTAll.Prescribed GTAll.Rows GTAll.ERCenter
set_option autoImplicit false

/-- Signed tests for the actual mean profile on each physical clock scale.
    No response derivatives are assumed. -/
theorem physical_drift_tests (q β γ C b₀ b₁ k₀ k₁ : ℝ) (bp : 0<β) (bq : β<q) (b1 : β<1)
    (gp : 0<γ) (g1 : γ≤1) (lo : 0<b₀) (hi : 0<b₁) (kl : 0<k₀) (kh : 0<k₁) :
    ∃ L ε ρ : ℝ,0<L ∧ 0<ε ∧ 0<ρ ∧ ∀ᶠ d : ℝ in atTop,
    L/d^3≤ε/d ∧ ε/d≤β ∧ ∀ (n k : ℕ) [Nonempty (Fin n)] (deg : Fin n → ℕ)
    (ν : Fin n → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)],
    mean (fun i => (deg i:ℝ))=d → (endCount k:ℝ)=n*d → (∀ i,|(deg i:ℝ)-d|≤C*Real.sqrt d) →
    (∀ i,(ν i).real {0}=0) → q≤mean (fun i => (ν i).real {2}) →
    let g := fun i => thresholdCDF (ν i)
    let b := typedB deg d g
    let K := typedK deg d g
    let A := b^2/(2*K)
    let t := clockTime (b/K)
    Bands b₀ b₁ k₀ k₁ d b K →
    t∈Set.Icc 0 (clockTime (L/d^3)) ∧ hitProb t=b/K ∧ hitProb t≤L/d^3 ∧
    ∀ a : ℕ,let D := testDrift (k:=k) deg ν a
      ((a:ℝ)/n≤(1-γ/2)*A → D t≤ -8*(ρ*n/d^3)) ∧
      ((1+γ/2)*A≤(a:ℝ)/n →
        (∀ u,0≤u → hitProb u≤L/d^3 → 8*(ρ*n/d^3)≤D u) ∧
        (∀ u s,0≤u → L/d^3≤hitProb u → hitProb u≤ε/d → 0≤s → s≤hitProb u → 8*(ρ*n*d^3*s^2)≤D u) ∧
        (∀ u,0≤u → ε/d≤hitProb u → hitProb u≤β → 8*(ρ*n*d)≤D u)) := by
  obtain ⟨L,ε,f,Lp,εp,fp,drifts⟩ := typed_interval_drifts q β γ C b₀ b₁ k₀ k₁ bp bq b1.le gp g1 lo hi kl kh
  let a₀ := b₀^2/(2*k₁)
  have ap : 0<a₀ := by dsimp [a₀]; positivity
  obtain ⟨ρ,rp,units⟩ := queue_margin_units b1 gp kl ap fp
  refine ⟨L,ε,ρ,Lp,εp,rp,?_⟩
  filter_upwards [drifts,eventually_ge_atTop (1:ℝ),inverse_small L 2 (by decide) ε εp,
    inverse_small ε 1 (by decide) β bp] with d drift d1 small hop
  have dp : 0<d := by linarith
  have xb : L/d^3≤ε/d := by
    rw [show d^3=d^2*d by ring,←div_div]
    exact div_le_div_of_nonneg_right small.le dp.le
  have bb : ε/d≤β := by simpa using hop.le
  refine ⟨xb,bb,?_⟩
  intro n k _ deg ν _ avg mass env zero two
  dsimp only
  let g := fun i => thresholdCDF (ν i)
  let b := typedB deg d g
  let K := typedK deg d g
  let A := b^2/(2*K)
  let F := vertexResponse deg g
  intro coeff
  have hn : 0<n := Fintype.card_fin n ▸ Fintype.card_pos
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have sum : (∑ i,(deg i:ℝ))=n*d := by
    unfold mean at avg; rw [Fintype.card_fin] at avg
    calc
      _ = (n:ℝ)*((n:ℝ)⁻¹*(∑ i,(deg i:ℝ))) := by field_simp
      _ = n*d := by rw [avg]
  have sum0 : 0<∑ i,(deg i:ℝ) := sum ▸ mul_pos np dp
  have data := drift n hn deg ν avg env zero two coeff
  obtain ⟨xp,xs,low,early,middle,late⟩ := data
  have xhi : b/K≤β := xs.trans (xb.trans bb)
  have x := clock_inverse xp.le xhi b1
  have top := clock_mono xs ((xb.trans bb).trans_lt b1)
  refine ⟨⟨x.1,top⟩,x.2.1,x.2.1.le.trans xs,?_⟩
  intro a
  let α := (a:ℝ)/n
  have αp : 0≤α := by dsimp [α]; positivity
  let D := testDrift (k:=k) deg ν a
  have unit (u s : ℝ) (u0 : 0≤u) (ub : hitProb u≤β) :
      let h := α+(1-α)*F (hitProb u)-hitProb u
      (h≤ -γ*A/4 → D u≤ -8*(ρ*n/d^3)) ∧
      (γ*A/8≤h → 8*(ρ*n/d^3)≤D u) ∧
      (0≤s → s≤hitProb u → K*(hitProb u)^2/8≤F (hitProb u)-hitProb u → 8*(ρ*n*d^3*s^2)≤D u) ∧
      (f≤F (hitProb u)-hitProb u → 8*(ρ*n*d)≤D u) := by
    have z := (clock_time_hit u0).1
    have Fr : F (hitProb u)≤1 := by
      unfold F vertexResponse; apply (div_le_one sum0).mpr; apply sum_le_sum; intro i _
      apply mul_le_of_le_one_right (Nat.cast_nonneg _) (bin_range z.1 z.2.le _ (fun j => ((atom_data _ (zero i)).2.2.2.1 j).1) (fun j => ((atom_data _ (zero i)).2.2.2.1 j).2)).2
    have id := centered_drift deg ν a u0 sum0
    simp only [Fintype.card_fin,sum] at id
    change (n:ℝ)*d*Real.exp (-2*u)-meanProfile deg ν a u=n*d*(1-hitProb u)*(α+(1-α)*F (hitProb u)-hitProb u) at id
    have norm := units (s:=s) np dp ub αp Fr (seed_scale coeff dp lo kl).1 coeff.kLow
    dsimp only at norm
    rw [←id,←mass] at norm
    exact norm
  constructor
  · intro lim
    apply (unit _ 0 x.1 (x.2.1.le.trans xhi)).1
    rw [x.2.1]; exact low α αp lim
  · intro lim
    refine ⟨?_,?_,?_⟩
    · intro u hu hu'
      exact (unit u 0 hu (hu'.trans (xb.trans bb))).2.1 (early α lim _ ⟨(clock_time_hit hu).1.1,hu'⟩)
    · intro u s hu ha hb hs hz
      exact (unit u s hu (hb.trans bb)).2.2.1 hs hz (middle _ ⟨ha,hb⟩)
    · intro u hu ha hb
      exact (unit u 0 hu hb).2.2.2 (late _ ⟨ha,hb⟩)
end GTAll.ClockMargins
