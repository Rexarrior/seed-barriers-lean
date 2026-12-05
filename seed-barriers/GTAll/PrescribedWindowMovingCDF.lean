import GTAll.AnnealedCDFContinuity
import Mathlib.Topology.Sequences

namespace GTAll.GaussianLimit
open MeasureTheory Filter Topology Set

/-- Pointwise Gaussian half-line limits remain valid at a moving cut that
converges. The rows need only be monotone, so this applies to the original
physical distribution functions including their atoms at finite n. -/
theorem moving_gaussian_cut {ι : Type*} {l : Filter ι} (F : ι → ℝ → ℝ)
    (mono : ∀ i,Monotone (F i)) (fixed : ∀ x,Tendsto (fun i => F i x) l (𝓝 (standardCDF x)))
    {x : ι → ℝ} {v : ℝ} (limit : Tendsto x l (𝓝 v)) :
    Tendsto (fun i => F i (x i)) l (𝓝 (standardCDF v)) := by
  apply tendsto_order.mpr
  constructor
  · intro a av
    obtain ⟨δ,δp,mod⟩ := Metric.continuousAt_iff.mp (show ContinuousAt standardCDF v from continuous_standardCDF.continuousAt) (standardCDF v-a) (sub_pos.mpr av)
    have close := mod (x:=v-δ/2) (show dist (v-δ/2) v<δ by rw [Real.dist_eq]; rw [show v-δ/2-v= -(δ/2) by ring,abs_neg,abs_of_pos (half_pos δp)]; linarith)
    rw [Real.dist_eq,abs_lt] at close
    have down : a<standardCDF (v-δ/2) := by linarith only [close.1]
    filter_upwards [(fixed _).eventually (lt_mem_nhds down),limit.eventually (lt_mem_nhds (show v-δ/2<v by linarith))] with i left side
    exact left.trans_le (mono i side.le)
  · intro a va
    obtain ⟨δ,δp,mod⟩ := Metric.continuousAt_iff.mp (show ContinuousAt standardCDF v from continuous_standardCDF.continuousAt) (a-standardCDF v) (sub_pos.mpr va)
    have close := mod (x:=v+δ/2) (show dist (v+δ/2) v<δ by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos δp)]; linarith)
    rw [Real.dist_eq,abs_lt] at close
    have up : standardCDF (v+δ/2)<a := by linarith only [close.2]
    filter_upwards [(fixed _).eventually (gt_mem_nhds up),limit.eventually (gt_mem_nhds (show v<v+δ/2 by linarith))] with i right side
    exact (mono i side.le).trans_lt right

/-- The uniform-on-bounded-seed-coordinates interpretation of a Gaussian
half-line limit. In particular x need not converge along the full sequence. -/
theorem bounded_moving_gaussian_cut (F : ℕ → ℝ → ℝ) (mono : ∀ n,Monotone (F n))
    (fixed : ∀ y,Tendsto (fun n => F n y) atTop (𝓝 (standardCDF y))) (x : ℕ → ℝ) (X : ℝ)
    (bounded : ∀ᶠ n in atTop,|x n|≤X) :
    Tendsto (fun n => F n (x n)-standardCDF (x n)) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ns seq
  have compact := seq.eventually bounded
  have inside : ∃ᶠ i in atTop,x (ns i)∈Icc (-X) X := compact.frequently.mono (fun _ hi => abs_le.mp hi)
  obtain ⟨v,_,φ,inc,conv⟩ := isCompact_Icc.tendsto_subseq' inside
  refine ⟨φ,?_⟩
  have sub := seq.comp inc.tendsto_atTop
  have moves := moving_gaussian_cut (fun i => F (ns (φ i))) (fun i => mono _) (fun y => (fixed y).comp sub) conv
  simpa only [sub_self] using moves.sub (continuous_standardCDF.continuousAt.tendsto.comp conv)

end GTAll.GaussianLimit
