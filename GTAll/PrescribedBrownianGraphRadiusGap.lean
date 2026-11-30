import GTAll.PrescribedBrownianGraphAtComparison
import GTAll.PrescribedCompactTerminalPassage
import GTAll.PrescribedBrownianFullBridge
namespace GTAll.Prescribed
open GTAll.ClockQueue
open Filter Topology Real Finset MeasureTheory Set GTAll.ERCenter GTAll.Clocks GTAll.ClockMargins GTAll.Endpoints GTAll.GraphPorts GTAll.GaussianLimit
local instance parabolicTerminalSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance parabolicTerminalSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
set_option maxHeartbeats 1000000

/-- The true terminal probability is within 3Z/R plus an arbitrarily
small tolerance of the true finite-radius probability. The signed slope
can oscillate. The constant Z precedes the radius and tolerance. -/
theorem physical_graph_terminal_radius_gap (c C q β κ : ℝ) (cp : 0<c)
    (qp : 0<q) (βp : 0<β) (βq : β<q) (βu : β<1) (κp : 0<κ) (κq : κ<q)
    (j : ∀ n,Fin n → ℕ) (d : ℕ → ℝ)
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (dg : Tendsto d atTop atTop)
    (k : ℕ → ℕ) (idx : ∀ n,Fin (endCount (k n)) ≃ (Σ i,Fin (j n i)))
    [∀ n,Fintype (DegreeGraphs (fun e => (idx n e).1))] [∀ n,Nonempty (DegreeGraphs (fun e => (idx n e).1))]
    [∀ n,MeasurableSpace (DegreeGraphs (fun e => (idx n e).1))] [∀ n,DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx n e).1))]
    (a : ∀ n,Fin (n+1)) (degrees : ∀ᶠ n in atTop,(∀ i,0<j n i) ∧ mean (fun i => (j n i:ℝ))=d n ∧
      ∀ i,|(j n i:ℝ)-d n|≤C*sqrt (d n))
    (atoms : ∀ᶠ n in atTop,(ν n).real {0}=0 ∧ (ν n).real {1}=(1-c/d n)/d n ∧ q≤(ν n).real {2}) :
    let B n := b (j n) (d n) (thresholdCDF (ν n))
    let A n := K (j n) (d n) (thresholdCDF (ν n))
    let U (n : ℕ) := brownianSeedUnit n (A n)
    let u (n : ℕ) := brownianClockUnit n (A n)
    let P n := inputLaw (j n) (fun _ => ν n) (a n) (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (a n).isLt)
    let f n := prescribedIgnition (j n) (fun _ => ν n) (idx n) ⌈κ*n⌉₊ (a n)
    let compact (R n : ℕ) := (P n).real (passedPhysicalHorizon (idx n) (R*u n))
    Tendsto (fun n : ℕ => (d n)^4/n) atTop (𝓝 0) →
    ∀ X H : ℝ,0≤X → (∀ᶠ n in atTop,((a n).val:ℝ)≤X*U n ∧ |B n*U n|≤H) →
    ∃ Z>0,∀ R : ℕ,max 1 (16*H)≤(R:ℝ) → ∀ δ>0,∀ᶠ n in atTop,|f n-compact R n|≤3*Z/R+δ := by
  intro B A U u P f compact sparse X H Xn limits
  have bound := limits.mono (fun _ q => q.2)
  have budget := limits.mono (fun _ q => q.1)
  let J (n : ℕ) := (d n)^2+log ((n:ℝ)+2)
  let h n := (A n*J n/n)^((6:ℝ)⁻¹)/A n
  obtain ⟨lo,_,_,lp,_,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq βu
  have coef : ∀ᶠ n in atTop,lo*(d n)^2≤A n ∧ A n≤4*(d n)^2 := by
    filter_upwards [dg.eventually model,degrees,atoms,eventually_gt_atTop (0:ℕ)] with n m deg law nz
    have x := m n nz (j n) deg.1 deg.2.1 deg.2.2 (ν n) law.1 law.2.1 law.2.2
    exact ⟨x.1,x.2.1⟩
  have grow := (brownian_scales lp dg sparse coef).1
  have transfer := original_brownian_graph_at_comparison_time c C q β κ cp qp βp βq βu κp κq j d ν dg k idx degrees atoms sparse H bound X
  obtain ⟨Z,zp,bridge⟩ := original_brownian_full_bridge c C q β cp qp βp βq βu j d ν dg k idx degrees atoms sparse X Xn
  obtain ⟨time,psi,_,_⟩ := physical_bridge_initial_tolerances lp dg sparse coef
  refine ⟨Z,zp,?_⟩
  intro R rad δ δp
  have r1 : 1≤(R:ℝ) := (le_max_left _ _).trans rad
  have rp := zero_lt_one.trans_le r1
  filter_upwards [bridge,transfer δ δp,budget,bound,grow.eventually_ge_atTop 1,dg.eventually_ge_atTop 1,
    coef,time,psi.eventually_ge_atTop ((R:ℝ)^3),eventually_gt_atTop (0:ℕ),degrees]
    with n tails same bud signed unit deg kc tim bigger nz dl
  have kp := (mul_pos lp (sq_pos_of_pos (zero_lt_one.trans_le deg))).trans_le kc.1
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have jp : 0<J n := add_pos_of_pos_of_nonneg (sq_pos_of_pos (zero_lt_one.trans_le deg))
    (log_nonneg (by linarith only [np]))
  have rat := (physical_bridge_clock_identities np kp jp).1
  change (h n/u n)^3=n*(A n)^2*(h n)^3 at rat
  have up := (brownian_units np kp).2.1
  have order : (R:ℝ)*u n≤h n := (le_div_iff₀ up).mp (by
    by_contra! smaller
    have contrary := pow_lt_pow_left₀ smaller (div_nonneg tim.1.le up.le) (by decide : 3≠0)
    exact (not_lt_of_ge (bigger.trans_eq (rat.trans tim.2.1).symm)) contrary)
  let i : Fin n := ⟨0,nz⟩
  letI : Nonempty (Fin (endCount (k n))) := ⟨(idx n).symm ⟨i,⟨0,dl.1 i⟩⟩⟩
  let E := passedPhysicalHorizon (idx n) (R*u n)
  let F := passedPhysicalHorizon (idx n) (h n)
  have subset : F⊆E := by
    intro z hz
    simp only [F,E,passedPhysicalHorizon,Set.mem_setOf_eq,dif_pos (inferInstance : Nonempty (Fin (endCount (k n))))] at hz ⊢
    exact order.trans_lt hz
  have inc : E⊆F ∪ (E \ F) := fun z hz => by
    by_cases hf : z∈F
    · exact Or.inl hf
    · exact Or.inr ⟨hz,hf⟩
  have cmp := (measureReal_mono (μ:=P n) inc).trans (measureReal_union_le _ _)
  have ha := show (a n).val≤Fintype.card (Fin n) by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ (a n).isLt
  have raw := tails R (max_le r1 ((mul_le_mul_of_nonneg_left signed (by norm_num : (0:ℝ)≤16)).trans ((le_max_right _ _).trans rad))) (a n) ha bud
  have rr (m : ℕ) (mp : 1≤m) : (R:ℝ)≤(R:ℝ)^m := by simpa only [pow_one] using pow_le_pow_right₀ r1 mp
  have du : 1≤d n*U n := one_le_mul_of_one_le_of_one_le deg unit
  have third : 1≤(d n*U n)^2 := one_le_pow₀ du
  have term (a b : ℝ) (va : a≤1) (vb : (R:ℝ)≤b) : a/b≤1/(R:ℝ) :=
    (div_le_div_of_nonneg_right va (rp.trans_le vb).le).trans (one_div_le_one_div_of_le rp vb)
  have b1 := term 1 ((R:ℝ)^3) le_rfl (rr 3 (by decide))
  have b2 := term (1/U n) ((R:ℝ)^2) ((div_le_iff₀ (zero_lt_one.trans_le unit)).mpr (by simpa only [one_mul] using unit)) (rr 2 (by decide))
  have b3 := term (1/(d n*U n)^2) ((R:ℝ)^4) ((div_le_iff₀ (zero_lt_one.trans_le third)).mpr (by simpa only [one_mul] using third)) (rr 4 (by decide))
  have bd : (P n).real (E \ F)≤3*Z/R := raw.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add b1 b2) b3) zp.le).trans_eq (by ring))
  have ev : |(P n).real F-(P n).real E|≤3*Z/R := by
    rw [abs_of_nonpos (sub_nonpos.mpr (measureReal_mono subset))]
    linarith only [cmp,bd]
  have dif : |f n-(P n).real F|<δ := same (a n) bud
  change |f n-(P n).real E|≤_
  linarith only [abs_sub_le (f n) ((P n).real F) ((P n).real E),dif,ev]
end GTAll.Prescribed
