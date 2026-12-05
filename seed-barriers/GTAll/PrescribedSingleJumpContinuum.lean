import GTAll.PrescribedIndependentFourthGrid
import GTAll.PrescribedSingleJumpGate
import GTAll.PathTheorem
namespace GTAll.Path
open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology Classical
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {l r : ℝ}
/-- Continuous-time fourth-moment maximal estimate for independent
one-jump rows, including both endpoints of the observation interval. -/
theorem single_jump_paths_fourth (h : l≤r) (X : ι → Ω → Time l r → ℝ)
    (hm : ∀ i,Measurable (X i)) (hi : iIndepFun X μ)
    (hz : ∀ i x,X i x (start h)=0) (mono : ∀ i x,Monotone (X i x))
    (rc : ∀ i x t,ContinuousWithinAt (X i x) (Set.Ici t) t)
    (single : ∀ i x t,X i x t=0 ∨ X i x t=X i x (finish h))
    (endLp : ∀ i, MemLp (fun x => X i x (finish h)) 4 μ) :
    Measurable (fun x => ⨆ t, |centered X μ x t|) ∧
    Integrable (fun x => (⨆ t, |centered X μ x t|)^4) μ ∧
    (∫ x,(⨆ t, |centered X μ x t|)^4 ∂μ) ≤ 192*∫ x,(∑ i,(X i x (finish h))^2)^2 ∂μ := by
  have coord (i : ι) (t : Time l r) := (measurable_pi_apply t).comp (hm i)
  have pos (i : ι) (x : Ω) (t : Time l r) : 0≤X i x t :=
    hz i x ▸ mono i x (show start h ≤ t from t.property.1)
  have bounded (i : ι) (x : Ω) (t : Time l r) : X i x t≤X i x (finish h) := mono i x t.property.2
  have normbound (i : ι) (x : Ω) (t : Time l r) : ‖X i x t‖≤X i x (finish h) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (pos _ _ _)]; exact bounded _ _ _
  have lp (i : ι) (t : Time l r) : MemLp (fun x => X i x t) 4 μ :=
    (endLp i).mono' (coord i t).aestronglyMeasurable (Eventually.of_forall (fun x => normbound i x t))
  let P (i : ι) (t : Time l r) := ∫ x,X i x t ∂μ
  let G (x : Ω) := ∑ i,(X i x (finish h)+P i (finish h))
  have gLp : MemLp G 4 μ := memLp_finset_sum univ (fun i _ => (endLp i).add (memLp_const _))
  have bnd (x : Ω) (t : Time l r) : |centered X μ x t|≤G x := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum; intro i _
    have ep : 0≤P i t := integral_nonneg (fun x => pos i x t)
    have em : P i t≤P i (finish h) := integral_mono ((lp i t).integrable (by norm_num))
      ((endLp i).integrable (by norm_num)) (fun x => bounded i x t)
    exact (abs_sub _ _).trans (by
      change |X i x t| + |P i t| ≤ _
      rw [abs_of_nonneg (pos _ _ _),abs_of_nonneg ep]
      exact add_le_add (bounded _ _ _) em)
  have seq (x : Ω) (t : Time l r) (v : ℕ → Time l r) (hv : Tendsto v atTop (𝓝[Set.Ici t] t)) :
      Tendsto (fun n => centered X μ x (v n)) atTop (𝓝 (centered X μ x t)) := by
    have drift (i : ι) : Tendsto (fun n => P i (v n)) atTop (𝓝 (P i t)) :=
      tendsto_integral_of_dominated_convergence (fun y => X i y (finish h))
        (fun n => (coord i (v n)).aestronglyMeasurable) ((endLp i).integrable (by norm_num))
        (fun n => Eventually.of_forall (fun y => normbound i y (v n)))
        (Eventually.of_forall (fun y => (rc i y t).tendsto.comp hv))
    exact tendsto_finset_sum _ (fun i _ => ((rc i x t).tendsto.comp hv).sub (drift i))
  let M (n : ℕ) (x : Ω) := running (fun k => centered X μ x (mesh h n k)) (n+1)
  have conv (x : Ω) : Tendsto (fun n => M n x) atTop (𝓝 (⨆ t, |centered X μ x t|)) :=
    mesh_sup h _ ⟨G x,by rintro _ ⟨t,rfl⟩; exact bnd x t⟩ (seq x)
  have meas (n : ℕ) : Measurable (M n) := measurable_running _ (fun k => Finset.measurable_sum _
    (fun i _ => (coord i _).sub measurable_const)) _
  have mSup := measurable_of_tendsto_metrizable meas (tendsto_pi_nhds.mpr conv)
  have lpSup : MemLp (fun x => ⨆ t, |centered X μ x t|) 4 μ := by
    apply gLp.mono' mSup.aestronglyMeasurable
    apply Eventually.of_forall; intro x
    have bd : BddAbove (Set.range (fun t => |centered X μ x t|)) :=
      ⟨G x,by rintro _ ⟨t,rfl⟩; exact bnd x t⟩
    letI : Nonempty (Time l r) := ⟨start h⟩
    have z := (abs_nonneg (centered X μ x (start h))).trans (le_ciSup bd (start h))
    rw [Real.norm_eq_abs,abs_of_nonneg z]
    exact ciSup_le (bnd x)
  refine ⟨mSup,integral_fourth lpSup,?_⟩
  have lim := tendsto_integral_of_dominated_convergence (μ:=μ) (fun x => (G x)^4)
    (fun n => ((meas n).pow_const 4).aestronglyMeasurable) (integral_fourth gLp)
    (fun n => Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤(M n x)^4 by positivity)]
      obtain ⟨j,_,eq⟩ := running_attained (fun k => centered X μ x (mesh h n k)) (n+1)
      exact pow_le_pow_left₀ (running_nonneg _ _) (eq.trans_le (bnd x _)) 4))
    (Eventually.of_forall (fun x => (conv x).pow 4))
  apply le_of_tendsto' lim; intro n
  let grid (f : Time l r → ℝ) (k : ℕ) := f (mesh h n k)
  have mg : Measurable grid := measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
  classical
  have gates (i : ι) (x : Ω) := discrete_gate_of_step (grid (X i x)) (n+1)
    (by simp [grid,mesh_zero,hz]) ((mono i x).comp (mesh_mono h n))
    (fun k _ => by simpa only [grid,mesh_last] using single i x (mesh h n k))
  have hg := independent_single_jump_fourth (fun i => grid ∘ X i) (n+1) (fun i => mg.comp (hm i))
    (hi.comp (fun _ => grid) (fun _ => mg)) (fun i k => lp i _)
    (fun i x => (gates i x).choose) (fun i x => (gates i x).choose_spec)
  simpa only [grid,Function.comp_apply,mesh_last] using hg
end GTAll.Path
