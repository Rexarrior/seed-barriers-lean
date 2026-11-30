import Mathlib.Probability.Martingale.Basic
import Mathlib.Topology.Instances.Real.Lemmas
namespace GTAll.Clocks
open MeasureTheory Set Filter Topology
/-- Predictable sigma algebra on the half line. The generators are time-zero
events and (s, infinity) times past events at s; differences give the usual
(s,t] rectangles. -/
def physicalPredictableSpace {Ω : Type*} [m : MeasurableSpace Ω] (F : Filtration NNReal m) :
    MeasurableSpace (NNReal × Ω) :=
  MeasurableSpace.generateFrom {S |
    (∃ A,MeasurableSet[F 0] A ∧ S=({0}:Set NNReal) ×ˢ A) ∨
    ∃ s A,MeasurableSet[F s] A ∧ S=Ioi s ×ˢ A}

theorem predictable_tail {Ω : Type*} [m : MeasurableSpace Ω] (F : Filtration NNReal m)
    (s : NNReal) {A : Set Ω} (ma : MeasurableSet[F s] A) :
    MeasurableSet[physicalPredictableSpace F] (Ioi s ×ˢ A) :=
  MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨s,A,ma,rfl⟩)

theorem predictable_standard_rectangle {Ω : Type*} [m : MeasurableSpace Ω] (F : Filtration NNReal m)
    {s t : NNReal} (st : s≤t) {A : Set Ω} (ma : MeasurableSet[F s] A) :
    MeasurableSet[physicalPredictableSpace F] (Ioc s t ×ˢ A) := by
  have eq : Ioc s t ×ˢ A=(Ioi s ×ˢ A) \ (Ioi t ×ˢ A) := by
    ext p;simp only [mem_prod,mem_Ioc,mem_diff,mem_Ioi];by_cases yes : p.2∈A <;> simp [yes]
  rw [eq];exact (predictable_tail F s ma).diff (predictable_tail F t (F.mono st _ ma))

noncomputable def pastSup {Ω : Type*} (B : NNReal → Ω → ℝ) (p : NNReal × Ω) : ENNReal :=
  ⨆ q : ℚ,if (q:ℝ).toNNReal<p.1 then ENNReal.ofReal (B (q:ℝ).toNNReal p.2) else 0

theorem past_sup_predictable {Ω : Type*} [m : MeasurableSpace Ω] (F : Filtration NNReal m)
    {B : NNReal → Ω → ℝ} (ad : Adapted F B) : Measurable[physicalPredictableSpace F] (pastSup B) := by
  letI := physicalPredictableSpace F
  apply Measurable.iSup
  intro q
  let s := (q:ℝ).toNNReal
  intro A ma
  let V := (ENNReal.ofReal ∘ B s) ⁻¹' A
  have mv : MeasurableSet[F s] V := (ENNReal.measurable_ofReal.comp (ad s).measurable) ma
  by_cases zero : (0:ENNReal)∈A
  · have eq : (fun p : NNReal × Ω => if s<p.1 then ENNReal.ofReal (B s p.2) else 0) ⁻¹' A=(Ioi s ×ˢ Vᶜ)ᶜ := by
      ext p;by_cases hit : s<p.1 <;> simp [hit,zero,V,Function.comp_def]
    rw [eq]
    exact (predictable_tail F s mv.compl).compl
  · have eq : (fun p : NNReal × Ω => if s<p.1 then ENNReal.ofReal (B s p.2) else 0) ⁻¹' A=Ioi s ×ˢ V := by
      ext p;by_cases hit : s<p.1 <;> simp [hit,zero,V,Function.comp_def]
    rw [eq]
    exact predictable_tail F s mv

theorem past_sup_recovers_continuous {Ω : Type*} (B : NNReal → Ω → ℝ) (w : Ω)
    (zero : B 0 w=0) (cont : Continuous (fun t => B t w)) (mono : Monotone (fun t => B t w)) (t : NNReal) :
    (pastSup B (t,w)).toReal=B t w := by
  have nonneg : 0≤B t w := zero ▸ mono (show (0:NNReal)≤t from zero_le _)
  suffices eq : pastSup B (t,w)=ENNReal.ofReal (B t w) by rw [eq,ENNReal.toReal_ofReal nonneg]
  apply le_antisymm
  · apply iSup_le
    intro q
    by_cases early : (q:ℝ).toNNReal<t
    · simp only [early,if_pos];exact ENNReal.ofReal_le_ofReal (mono early.le)
    · simp [early]
  · by_cases atZero : t=0
    · simp [atZero,zero]
    obtain ⟨seq,_,below,lim⟩ := Real.exists_seq_rat_strictMono_tendsto (t:ℝ)
    have tl : Tendsto (fun n => ((seq n:ℚ):ℝ).toNNReal) atTop (𝓝 t) := by
      have continuousClip : Continuous Real.toNNReal := continuous_real_toNNReal
      simpa only [Real.toNNReal_coe] using continuousClip.continuousAt.tendsto.comp lim
    have bl : Tendsto (fun n => ENNReal.ofReal (B ((seq n:ℝ).toNNReal) w)) atTop (𝓝 (ENNReal.ofReal (B t w))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (cont.continuousAt.tendsto.comp tl)
    apply le_of_tendsto' bl
    intro n
    have early : (seq n:ℝ).toNNReal<t := by
      simpa only [Real.toNNReal_coe] using (Real.toNNReal_lt_toNNReal_iff (show (0:ℝ)<t from (show (0:NNReal)<t from pos_iff_ne_zero.mpr atZero))).mpr (below n)
    have h := le_iSup (fun q : ℚ => if (q:ℝ).toNNReal<t then ENNReal.ofReal (B (q:ℝ).toNNReal w) else 0) (seq n)
    simpa only [early,if_true,pastSup] using h
end GTAll.Clocks
