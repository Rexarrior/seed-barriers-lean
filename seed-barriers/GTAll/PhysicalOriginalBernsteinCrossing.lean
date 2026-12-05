import GTAll.PhysicalIntegratedExponentialBound
import GTAll.PhysicalRightContinuousVille
import GTAll.PhysicalExponentialPaths
namespace GTAll.Clocks
open MeasureTheory Set Finset GTAll.Pairing GTAll.ClockQueue Real

theorem original_one_sided_clock_crossing {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) [Nonempty (Fin (endCount (k+1)))] (owner : Fin (endCount (k+1)) → V) (R : V → ℕ) (seed : Finset V)
    (g : ℝ → ℝ) (cg : Continuous g) (r : NNReal) {θ b v a : ℝ} (θpos : 0<θ) (small : θ*b<3)
    (bounded : ∀ x∈Icc (0:ℝ) r,|g x|≤b) :
    let n := k+1
    let P := clockProduct (endCount n)
    P.real {w | ∃ t≤r,a<actualJumpPay owner R seed n g t w-actualExposure owner R seed n g t w ∧
          actualExposure owner R seed n (fun x => (g x)^2) t w≤v}≤exp (-θ*a+θ^2*v/(2*(1-θ*b/3))) := by
  intro n P
  let f := markedRingFiltration owner R seed n
  let c := θ^2/(2*(1-θ*b/3))
  have c0 : 0≤c := div_nonneg (sq_nonneg _) (by linarith only [small])
  let level := exp (θ*a-c*v)
  obtain ⟨Z,mart,positive,path⟩ := physical_exponential_path_properties k owner R seed (fun x => θ*g x) (continuous_const.mul cg)
  have inc : {w | ∃ t≤r,a<actualJumpPay owner R seed n g t w-actualExposure owner R seed n g t w ∧
          actualExposure owner R seed n (fun x => (g x)^2) t w≤v}≤ᵐ[P] {w | ∃ t≤r,level<Z t w} := by
    filter_upwards [path,exposure_bernstein_bound owner R seed n (endCount_eq n) g cg r θ b θpos.le small bounded]
      with w hw bound hit
    obtain ⟨t,tr,high,low⟩ := hit
    refine ⟨t,tr,?_⟩
    rw [(hw.2 t).1,actual_jump_pay_const_mul]
    apply exp_lt_exp.mpr
    have ex := bound t tr
    change _≤θ*actualExposure owner R seed n g t w+c*actualExposure owner R seed n (fun x => (g x)^2) t w at ex
    linarith only [ex,mul_lt_mul_of_pos_left high θpos,mul_le_mul_of_nonneg_left low c0]
  have mmean : (∫ w,Z r w ∂P)=1 := by
    have step := mart.setIntegral_eq (show (0:NNReal)≤r from zero_le _) (@MeasurableSet.univ _ (f 0))
    simp only [setIntegral_univ] at step
    rw [←step,integral_congr_ae (path.mono fun w hw => hw.1)]
    simp
  have ville := physical_ville_over_calendar P f Z mart (fun t w => (positive t w).le) r
    (a:=level) (exp_pos _) (path.mono fun w hw t => (hw.2 t).2)
  have mono := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae inc)
  apply mono.trans (ville.trans_eq ?_)
  rw [mmean,one_div,←exp_neg]
  congr 1
  dsimp [c];ring

theorem original_optimized_clock_crossing {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) [Nonempty (Fin (endCount (k+1)))] (owner : Fin (endCount (k+1)) → V) (R : V → ℕ) (seed : Finset V)
    (g : ℝ → ℝ) (cg : Continuous g) (r : NNReal) {b v a : ℝ} (bp : 0≤b) (vp : 0<v) (ap : 0<a)
    (bounded : ∀ x∈Icc (0:ℝ) r,|g x|≤b) :
    let n := k+1
    (clockProduct (endCount n)).real {w | ∃ t≤r,a<actualJumpPay owner R seed n g t w-actualExposure owner R seed n g t w ∧
          actualExposure owner R seed n (fun x => (g x)^2) t w≤v}≤exp (-a^2/(2*(v+b*a/3))) := by
  intro n
  let D := v+b*a/3
  have dp : 0<D := add_pos_of_pos_of_nonneg vp (div_nonneg (mul_nonneg bp ap.le) (by norm_num))
  let θ := a/D
  have θp : 0<θ := div_pos ap dp
  have small : θ*b<3 := by
    dsimp [θ];rw [div_mul_eq_mul_div];apply (div_lt_iff₀ dp).mpr;dsimp [D];linarith only [vp,mul_comm a b]
  apply (original_one_sided_clock_crossing k owner R seed g cg r θp small bounded (v:=v) (a:=a)).trans_eq
  congr 1
  have de : 1-θ*b/3=v/D := by dsimp [θ];field_simp [dp.ne'];dsimp [D];ring
  rw [de]
  dsimp [θ]
  field_simp [dp.ne',vp.ne'];ring
end GTAll.Clocks
