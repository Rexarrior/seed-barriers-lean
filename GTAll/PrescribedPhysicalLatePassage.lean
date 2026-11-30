import GTAll.PrescribedLateCommonPrice
import GTAll.PrescribedLateFarPrice
import GTAll.PrescribedMatchedIgnition
import GTAll.PrescribedWindowOriginalMargins
import GTAll.PrescribedWindowTrueClockDrift

namespace GTAll.Prescribed
open Filter Real Set Finset MeasureTheory GTAll.ClockMargins GTAll.ERCenter GTAll.Clocks GTAll.GraphPorts
local instance passageLateSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance passageLateSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩
set_option maxHeartbeats 900000

/-- Equation (pw-late) on the original simple completed matching, at any
comparison cut satisfying the displayed deterministic scale constraints.
Both drift margins, the simplicity lower bound and the two original
clock probabilities are derived on the same degree list. -/
theorem physical_late_passage_on_list (c C q β : ℝ) (cp : 0<c) (qp : 0<q)
    (βp : 0<β) (βq : β<q) (β1 : β<1) :
    ∃ ε>0,∃ ρ>0,∃ L>0,∃ γ>0,∀ᶠ d : ℝ in atTop,∀ (n k : ℕ),[Nonempty (Fin n)] → [Nonempty (Fin (endCount k))] →
    ∀ (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))),
    (∀ i,0<j i) → mean (fun i => (j i:ℝ))=d → (∀ i,|(j i:ℝ)-d|≤C*sqrt d) → d^2≤n →
    ∀ [Fintype (DegreeGraphs (fun e => (idx e).1))] [Nonempty (DegreeGraphs (fun e => (idx e).1))]
      [MeasurableSpace (DegreeGraphs (fun e => (idx e).1))] [DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx e).1))]
      (ν : Measure ℕ),[IsProbabilityMeasure ν] → ν.real {0}=0 → ν.real {1}=(1-c/d)/d → q≤ν.real {2} →
    ∀ (a : Fin (n+1)) (h₀ s : ℝ),0<a.val → 0<h₀ → h₀≤s → d^2*h₀≤1 → 1≤n*s →
    (a.val:ℝ)≤n*s → clockTime (ε/d)≤s*n → 8*max (b j d (thresholdCDF ν)) 0/K j d (thresholdCDF ν)≤hitProb s →
    1≤ρ*n*d*K j d (thresholdCDF ν)*s^2 → 1≤ρ*n*d →
    let P := inputLaw j (fun _ => ν) a.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ a.isLt)
    let S := completedSimpleEvent idx
    let U := clockTime β
    let Ψ := n*(K j d (thresholdCDF ν))^2*h₀^3
    P.real ({z | s<stopped idx z ∧ stopped idx z≤U} ∩ S)/P.real S ≤
      exp (96*d^2)*(L*n^2*exp (-γ*Ψ)+L*d*exp (-γ*n)) := by
  obtain ⟨ε,δ,ep,δp,margin⟩ := original_intermediate_margins c C q β qp βp βq β1
  obtain ⟨lo,_,_,lp,_,_,model⟩ := true_prescribed_maximizer c C q β qp βp βq β1
  let U := clockTime β
  let ρ := min 1 (δ/6)
  have rp : 0<ρ := lt_min zero_lt_one (by positivity)
  have r1 : ρ≤1 := min_le_left _ _
  have slack : 5*ρ<δ := by linarith only [min_le_right (1:ℝ) (δ/6),δp]
  have Un : 0≤U := (clock_inverse βp.le le_rfl β1).1
  let cv := min (ρ^2/(288*exp (4*U))) (min (ρ^2/232) (ρ^2/16))
  let cf := min (ρ^2/(8*exp (4*U)*U+2*exp (2*U))) (ρ^2/10)
  let γ := min cv cf
  let D := 2+4*(2+16/(ρ*lo))
  let F := 2+4*(2+16*U/ρ)
  let L := max D F
  have cpv : 0<cv := by dsimp [cv]; positivity
  have cpf : 0<cf := by dsimp [cf]; positivity
  have gp : 0<γ := lt_min cpv cpf
  have Lp : 0<L := (by dsimp only [D]; positivity : 0<D).trans_le (le_max_left _ _)
  refine ⟨ε,ep,ρ,rp,L,Lp,γ,gp,?_⟩
  filter_upwards [margin,model,original_initial_mass C,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (ε/β),eventually_ge_atTop (|C|^2)] with d margins coeff simpPrice d1 eb big
  intro n k instN instE j idx jp avg env pop _ _ _ _ ν instν zero one two a h₀ s apos hp order hsmall enough seed top starts te tf P S endU Ψ
  let K' := K j d (thresholdCDF ν)
  let h := clockTime (ε/d)
  let ha : a.val≤Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ a.isLt
  have nz : 0<n := Nat.zero_lt_of_lt (Classical.choice instN).isLt
  have np : 0<(n:ℝ) := by exact_mod_cast nz
  have dp := zero_lt_one.trans_le d1
  have kz := coeff n nz j jp avg env ν zero one two
  have kp : 0<K' := (mul_pos lp (sq_pos_of_pos dp)).trans_le kz.1
  have eps : ε/d≤β := (div_le_iff₀ dp).mpr (by linarith only [(div_le_iff₀ βp).mp eb])
  have ih := clock_inverse (div_nonneg ep.le dp.le) eps β1
  have hu : h≤U := clock_mono eps β1
  have cap (i) : (j i:ℝ)≤2*d := by
    have sq := sqrt_le_sqrt big
    rw [sqrt_sq (abs_nonneg C)] at sq
    have mult := mul_le_mul_of_nonneg_right ((le_abs_self C).trans sq) (sqrt_nonneg d)
    rw [mul_self_sqrt dp.le] at mult
    linarith only [(abs_le.mp (env i)).2,mult]
  have thin : ν.real {1}*d≤1 := by rw [one,div_mul_cancel₀ _ dp.ne']; linarith only [div_nonneg cp.le dp.le]
  have drift := margins n nz j jp avg env ν zero one two a.val (Nat.cast_nonneg _)
  have mass := (prescribed_original_clock_drift nz j idx dp avg ν a.val (le_refl (0:ℝ))).1
  have hm : Monotone hitProb := fun x y xy => sub_le_sub_left (exp_le_exp.mpr (neg_le_neg xy)) 1
  letI (i : Fin n) : IsProbabilityMeasure ((fun _ : Fin n => ν) i) := instν
  letI : IsProbabilityMeasure P := input_probability j (fun _ => ν) a.val ha
  have curved := (original_late_curved_interval (U:=U) j idx ν zero a.val ha apos jp d1 lp kp hp order hsmall hu enough top
    seed kz.1 kz.2.1 rp r1 cap thin te (by
      intro t ht
      have tp := (hp.trans_le order).trans_le ht.1
      have dd := drift.1 t tp.le (starts.trans (hm ht.1)) ((hm ht.2).trans_eq ih.2.1)
      rw [(prescribed_original_clock_drift nz j idx dp avg ν a.val tp.le).2]
      have gap := mul_lt_mul_of_pos_right slack (show 0<(n:ℝ)*d*K'*t^2 by positivity)
      linarith only [gap,dd])).2
  have far := (original_late_far_interval j idx ν zero a.val ha apos jp d1 ih.1 hu rp r1 mass cap thin tf (by
    intro t ht
    rw [(prescribed_original_clock_drift nz j idx dp avg ν a.val (ih.1.trans ht.1)).2]
    linarith only [drift.2 t ht,mul_lt_mul_of_pos_right slack (mul_pos np dp)])).2
  have incl : {z : ClockInput j | s<stopped idx z ∧ stopped idx z≤U} ∩ S ⊆
      {z | stopped idx z∈Icc s h} ∪ {z | stopped idx z∈Icc h U} := by
    rintro z ⟨⟨after,before⟩,_⟩
    rcases le_total (stopped idx z) h with localH|lateH
    · exact Or.inl ⟨after.le,localH⟩
    · exact Or.inr ⟨lateH,before⟩
  have raw := (measureReal_mono (μ:=P) incl).trans ((measureReal_union_le _ _).trans (add_le_add curved far))
  have den := (simple_matching_ignition_probability j idx (fun _ => ν) a 0).1
  have lb := simpPrice (endCount k) n k (endCount_eq k) mass pop j idx env
  have pn : 0≤Ψ := by dsimp only [Ψ]; positivity
  have expv : exp (-cv*Ψ)≤exp (-γ*Ψ) := exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_right (min_le_left cv cf) pn])
  have expf : exp (-cf*n)≤exp (-γ*n) := exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_right (min_le_right cv cf) np.le])
  have first := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left D F) (sq_nonneg (n:ℝ))) expv (exp_nonneg _) (by positivity : 0≤L*(n:ℝ)^2)
  have second := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right D F) dp.le) expf (exp_nonneg _) (mul_nonneg Lp.le dp.le)
  have both := raw.trans (add_le_add first second)
  rw [den]
  apply (div_le_div₀ (by positivity) both (exp_pos _) lb).trans_eq
  rw [div_eq_mul_inv,←exp_neg]; dsimp only [L]; ring_nf
end GTAll.Prescribed
