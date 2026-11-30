import GTAll.PrescribedGaussianPathTail
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
namespace GTAll.Prescribed
open Set Real Filter Topology MeasureTheory ProbabilityTheory

/-- On almost every original Brownian path the quadratic normalization
tends to zero along the full real half-line. Integer horizons control
the intermediate times using the continuum maximum inequality. -/
theorem gaussian_path_subquadratic {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ → Ω → ℝ) (bm : ∀ t,Measurable (B t))
    (ct : ∀ᵐ ω ∂P,ContinuousOn (fun t => B t ω) (Ici 0))
    (law : ∀ T,0<T → P.map (B T)=gaussianReal 0 T.toNNReal)
    (gauss : ∀ T,0<T → ∀ t∈Icc 0 T,P.map (fun ω => B T ω-B t ω)=gaussianReal 0 (T-t).toNNReal)
    (future : ∀ T,0<T → ∀ t∈Icc 0 T,∀ (I : Type) [Fintype I] (s : I → ℝ), (∀ i,s i∈Icc 0 t) →
      IndepFun (fun ω i => B (s i) ω) (fun ω => B T ω-B t ω) P) :
    ∀ᵐ ω ∂P,Tendsto (fun t : ℝ => B t ω/t^2) atTop (𝓝 0) := by
  let E (n : ℕ) := {ω | ∃ t∈Icc (0:ℝ) (n+1),2*((n:ℝ)+1) < |B t ω|}
  let g (n : ℕ) := 4*exp (-(n:ℝ))
  have price (n : ℕ) : P.real (E n)≤g n := by
    let T := (n:ℝ)+1
    have tp : 0<T := by dsimp only [T]; positivity
    have h := gaussian_continuum_absolute_tail P B bm tp (by positivity : 0<2*T) (law T tp)
      (ct.mono fun _ p => p.mono (fun _ ht => ht.1)) (gauss T tp) (future T tp)
    have id : -((2*T)^2)/(2*T)= -(2*T) := by field_simp; ring
    rw [id] at h
    apply h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num))
    dsimp only [T]
    linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have sum : Summable g := Real.summable_exp_neg_nat.mul_left 4
  have finite : (∑' n,P (E n))≠⊤ := by
    apply ne_top_of_le_ne_top (b:=∑' n,ENNReal.ofReal (g n)) _ (ENNReal.tsum_le_tsum (fun n => ?_))
    · rw [←ENNReal.ofReal_tsum_of_nonneg (fun n => by dsimp only [g]; positivity) sum]
      exact ENNReal.ofReal_ne_top
    · calc P (E n) = ENNReal.ofReal (P.real (E n)) := (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
           _ ≤ _ := ENNReal.ofReal_le_ofReal (price n)
  filter_upwards [ae_eventually_not_mem (μ:=P) finite] with ω eventual
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventual
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [eventually_ge_atTop (N:ℝ),eventually_ge_atTop (1:ℝ),eventually_gt_atTop (4/ε)] with t large one margin
  have tn := zero_le_one.trans one
  have floor : N≤⌊t⌋₊ := Nat.le_floor large
  have inside : t∈Icc (0:ℝ) ((⌊t⌋₊:ℝ)+1) := ⟨tn,(Nat.lt_floor_add_one t).le⟩
  have bound : |B t ω|≤2*((⌊t⌋₊:ℝ)+1) := le_of_not_gt (fun cross => hN _ floor ⟨t,inside,cross⟩)
  have grow : |B t ω|≤4*t := by linarith only [bound,Nat.floor_le tn,one]
  have room := (div_lt_iff₀ ep).mp margin
  have tp := zero_lt_one.trans_le one
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (sq_nonneg t)]
  exact (div_lt_iff₀ (sq_pos_of_pos tp)).mpr (by nlinarith only [grow,mul_lt_mul_of_pos_right room tp])
end GTAll.Prescribed
