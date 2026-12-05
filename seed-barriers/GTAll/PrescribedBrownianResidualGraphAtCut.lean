import GTAll.PrescribedBrownianResidualEquivalence
import GTAll.PrescribedGaussianConditionedComparison
import GTAll.PrescribedGraphSurvivalPrice

namespace GTAll.Prescribed
open GTAll.ClockQueue
open Filter Topology Real Finset MeasureTheory Set GTAll.ERCenter GTAll.Clocks GTAll.ClockMargins GTAll.Endpoints GTAll.GraphPorts GTAll.GaussianLimit
local instance residualGraphComparisonSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance residualGraphComparisonSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
set_option maxHeartbeats 1000000

/-- On the actual labelled graph with the prescribed degrees, the terminal
ignition probability and the unconditioned physical survival probability
at the sixth-root horizon differ by o(1), uniformly in the stated budgets. -/
theorem brownian_residual_graph_at_comparison_time (c C q β κ : ℝ) (cp : 0<c)
    (qp : 0<q) (βp : 0<β) (βq : β<q) (βu : β<1) (κp : 0<κ) (target : ℕ → ℕ) (tol : ℕ → ℝ)
    (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (k : ℕ → ℕ) (idx : ∀ n,Fin (endCount (k n)) ≃ (Σ i,Fin (j n i)))
    [∀ n,Fintype (DegreeGraphs (fun e => (idx n e).1))] [∀ n,Nonempty (DegreeGraphs (fun e => (idx n e).1))]
    [∀ n,MeasurableSpace (DegreeGraphs (fun e => (idx n e).1))] [∀ n,DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx n e).1))]
    (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2})
    (precision : Tendsto (fun n : ℕ => (n:ℝ)*(tol n)^2/(d n)^2) atTop atTop)
    (room : ∀ᶠ n : ℕ in atTop,0<tol n ∧ ⌈κ*n⌉₊≤target n ∧
      target n≤⌈(n:ℝ)-n*binomialDeficiency (j n) β (ν n)-n*tol n⌉₊) :
    let B n := b (j n) (d n) (thresholdCDF (ν n))
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let a₀ (n : ℕ) := brownianSeedUnit n (A n)
    Tendsto (fun n : ℕ => (d n)^4/n) atTop (𝓝 0) →
    ∀ H : ℝ,(∀ᶠ n in atTop,|B n*a₀ n|≤H) →
    let J (n : ℕ) := (d n)^2+log ((n:ℝ)+2)
    let h n := (A n*J n/n)^((6:ℝ)⁻¹)/A n
    ∀ X : ℝ,∀ ε>0,∀ᶠ n : ℕ in atTop,∀ a : Fin (n+1),(a.val:ℝ)≤X*a₀ n →
      let P := inputLaw (j n) (fun _ => ν n) a.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ a.isLt)
      |prescribedIgnition (j n) (fun _ => ν n) (idx n) (target n) a -
        P.real (passedPhysicalHorizon (idx n) (h n))|<ε := by
  intro B A a₀ sparse H signed J h X ε ep
  obtain ⟨lo,_,_,lp,_,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq βu
  have coef : ∀ᶠ n in atTop,lo*(d n)^2≤A n ∧ A n≤4*(d n)^2 := by
    filter_upwards [dg.eventually model,degrees,atoms,eventually_gt_atTop (0:ℕ)] with n m deg law nz
    have x := m n nz (j n) deg.1 deg.2.1 deg.2.2 (ν n) law.1 law.2.1 law.2.2
    exact ⟨x.1,x.2.1⟩
  have graph : ∀ᶠ n in atTop,Nonempty (DegreeGraphs (fun v => (idx n v).1)) := .of_forall (fun _ => inferInstance)
  have dp := dg.eventually_gt_atTop 0
  have dn : Tendsto (fun n : ℕ => d n/n) atTop (𝓝 0) := by
    apply squeeze_zero' (dp.mono fun n dpos => div_nonneg dpos.le (Nat.cast_nonneg _)) _ sparse
    filter_upwards [dg.eventually_ge_atTop 1] with n one
    have dd : d n≤(d n)^4 := by
      simpa only [pow_one] using (pow_le_pow_right₀ one (by decide : 1≤4))
    exact div_le_div_of_nonneg_right dd (Nat.cast_nonneg _)
  obtain ⟨timePos,_,many,_⟩ := physical_bridge_initial_tolerances lp dg sparse coef
  have rn : ∀ᶠ n in atTop,0≤h n := timePos.mono fun _ v => v.1.le
  have small := (physical_bridge_start_small lp (by norm_num : (0:ℝ)<4) dg sparse coef).2
  have big : Tendsto (fun n : ℕ => n*d n*h n) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ many
    filter_upwards [dg.eventually_ge_atTop 1,rn] with n one hn
    calc (n:ℝ)*h n ≤ ((n:ℝ)*1)*h n := by rw [mul_one]
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left one (Nat.cast_nonneg _)) hn
  have mass : ∀ᶠ n in atTop,(endCount (k n):ℝ)=n*d n := by
    filter_upwards [degrees,dp,eventually_gt_atTop (0:ℕ)] with n deg dpos nz
    exact (prescribed_original_clock_drift nz (j n) (idx n) dpos deg.2.1 (ν n) 0 (le_refl (0:ℝ))).1
  obtain ⟨caps,_,_,paid⟩ := comparison_cap_limits k mass dg dn big rn small
  have disagree := brownian_residual_terminal_equivalence c C q β κ cp qp βp βq βu κp target tol j d ν dg k idx graph degrees atoms precision room sparse H signed X (ε/2) (half_pos ep)
  filter_upwards [dg.eventually (original_initial_mass C),graph,degrees,mass,caps,rn,disagree,paid.eventually (gt_mem_nhds (half_pos ep)),
    dg.eventually_ge_atTop (|C|^2),sparse.eventually (gt_mem_nhds zero_lt_one)] with n initial valid deg M cap h0 close cheap bigD thin
  intro a hx P
  let i : Fin n := ⟨0,cap.2.1⟩
  letI : Nonempty (Fin (endCount (k n))) := ⟨(idx n).symm ⟨i,⟨0,deg.1 i⟩⟩⟩
  letI (v : Fin n) : IsProbabilityMeasure ((fun _ : Fin n => ν n) v) := inferInstanceAs (IsProbabilityMeasure (ν n))
  have dcap (v) : (j n v:ℝ)≤2*d n := by
    have sq := sqrt_le_sqrt bigD
    rw [sqrt_sq (abs_nonneg C)] at sq
    have smallC := mul_le_mul_of_nonneg_right ((le_abs_self C).trans sq) (sqrt_nonneg (d n))
    rw [mul_self_sqrt (zero_le_one.trans cap.1)] at smallC
    linarith only [(abs_le.mp (deg.2.2 v)).2,smallC]
  let ha : a.val≤Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ a.isLt
  letI : IsProbabilityMeasure P := input_probability (j n) (fun _ => ν n) a.val ha
  let E := passedPhysicalHorizon (idx n) (h n)
  let S := completedSimpleEvent (idx n)
  let D := terminalDisagreement (idx n) (h n) (target n)
  let own := fun e => (idx n e).1
  let hit := {z : ClockInput (j n) | ∃ g : DegreeGraphs own,
    pairMate (allPairs own z.1.2 z.1.1 (k n) (originalTime (idx n) z.2))∈graphMates own g.val ∧
      (target n)≤(graphTerminal g.val z.1.2 z.1.1).card}
  obtain ⟨den,num⟩ := simple_matching_ignition_probability (j n) (idx n) (fun _ => ν n) a (target n)
  have size : (d n)^2≤n := by
    have np : 0<(n:ℝ) := by exact_mod_cast cap.2.1
    exact (pow_le_pow_right₀ cap.1 (by decide : 2≤4)).trans (by linarith only [(div_lt_iff₀ np).mp thin])
  have positive := (exp_pos _).trans_le (initial (endCount (k n)) n (k n) (endCount_eq _) M size (j n) (idx n) deg.2.2)
  have ds : 0<P.real S := den.symm ▸ positive
  have ident : P.real hit/P.real S=prescribedIgnition (j n) (fun _ => ν n) (idx n) (target n) a := by
    change P.real hit=GTAll.GraphPorts.mass own (k n)*prescribedIgnition (j n) (fun _ => ν n) (idx n) (target n) a at num
    rw [num,den,mul_div_cancel_left₀ _ positive.ne']
  have diff : D=(hit \ (E ∩ S)) ∪ ((E ∩ S) \ hit) := by
    simp only [D,terminalDisagreement,hit,E,S,own,dif_pos (inferInstance : Nonempty (Fin (endCount (k n))))]
  have incA : hit⊆(E ∩ S) ∪ D := by
    rw [diff]
    intro z hz
    by_cases hx : z∈E ∩ S
    · exact Or.inl hx
    · exact Or.inr (Or.inl ⟨hz,hx⟩)
  have incB : E ∩ S⊆hit ∪ D := by
    rw [diff]
    intro z hz
    by_cases hx : z∈hit
    · exact Or.inl hx
    · exact Or.inr (Or.inr ⟨hz,hx⟩)
  have ab := (measureReal_mono (μ:=P) incA).trans (measureReal_union_le _ _)
  have ba := (measureReal_mono (μ:=P) incB).trans (measureReal_union_le _ _)
  have delta : |P.real hit-P.real (E ∩ S)|≤P.real D := abs_le.mpr ⟨by linarith only [ba],by linarith only [ab]⟩
  have first : |P.real hit/P.real S-P.real (E ∩ S)/P.real S|<ε/2 := by
    rw [←sub_div,abs_div,abs_of_pos ds]
    exact (div_le_div_of_nonneg_right delta ds.le).trans_lt (close a hx)
  have second := physical_conditioned_survival_gap (j n) (idx n) (fun _ => ν n) valid _ cap.1 cap.2.1 M
    dcap cap.2.2.2.1 cap.2.2.1 cap.2.2.2.2 h0 a.val ha
  rw [←ident]
  exact (abs_sub_le _ (P.real (E ∩ S)/P.real S) _).trans_lt ((add_lt_add first (second.trans_lt cheap)).trans_eq (add_halves ε))
end GTAll.Prescribed
