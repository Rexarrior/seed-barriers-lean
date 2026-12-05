import GTAll.PrescribedDegree
import GTAll.PrescribedEvenPopulationRounding
namespace GTAll.Prescribed
open Set Filter Topology Real

/-- For the exact half-population split, a difference of order sqrt(d)
between the two degree classes determines the limiting normalized variance.
The input is the actual variance identity for those classes. -/
theorem half_population_variance_limit (d delta variance : ℕ → ℝ) (z : ℝ)
    (pos : ∀ᶠ n in atTop,0<d n) (separation : Tendsto (fun n => delta n/sqrt (d n)) atTop (𝓝 z))
    (physical : ∀ᶠ n : ℕ in atTop,variance n=((n/2:ℕ):ℝ)*((n-n/2:ℕ):ℝ)*(2*delta n)^2/n^2) :
    Tendsto (fun n => variance n/d n) atTop (𝓝 (z^2)) := by
  obtain ⟨left,right⟩ := halves_of_population
  have limit := (((left.mul right).const_mul 4).mul (separation.pow 2))
  have unit : 4*((1/2:ℝ)*(1/2))=1 := by norm_num
  rw [unit,one_mul] at limit
  apply limit.congr'
  filter_upwards [physical,pos,eventually_gt_atTop (0:ℕ)] with n eq dp nz
  rw [eq,div_pow,Real.sq_sqrt dp.le]
  ring

/-- With the paper's exact threshold-one mass, d b converges to c+1-v
when the normalized empirical degree variance converges to v. -/
theorem linear_deficit_from_variance_limit (c : ℝ) (d v b : ℕ → ℝ) {V : ℝ}
    (dg : Tendsto d atTop atTop) (variance : Tendsto v atTop (𝓝 V))
    (physical : ∀ᶠ n in atTop,b n=(c+1-v n)/d n+c*(v n-1)/d n^2) :
    Tendsto (fun n => d n*b n) atTop (𝓝 (c+1-V)) := by
  have main := (tendsto_const_nhds (x:=c+1)).sub variance
  have rest := (((variance.sub (tendsto_const_nhds (x:=(1:ℝ)))).const_mul c).div_atTop dg)
  have lim := main.add rest
  rw [add_zero] at lim
  apply lim.congr'
  filter_upwards [physical,dg.eventually_gt_atTop 0] with n row dp
  change c+1-v n+c*(v n-1)/d n=d n*b n
  rw [row]
  field_simp [dp.ne']
  ring
end GTAll.Prescribed
