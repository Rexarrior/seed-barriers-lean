import GTAll.OrdinarySubcriticalStep
import GTAll.OrdinaryPowerSums

namespace GTAll.Quenched
open Finset MeasureTheory Real GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Regrouping the original completed graph tape by service row preserves the
full product law, including all post-extinction marks. -/
theorem completed_ordinary_rows (n : ℕ) (v : V) (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let table (b : Address n V → Bool) (i : Fin n) (u : V) := latent {v} (fun _ => 1) b (i,u)
    (Measure.pi (fun _ : Address n V => μ)).map table=Measure.pi (fun _ : Fin n => Measure.pi (fun _ : V => μ)) := by
  let cur (x : Cell n V → Bool) (i : Fin n) (u : V) := x (i,u)
  let P := Measure.pi (fun _ : Cell n V => μ)
  have regroup : P.map cur=Measure.pi (fun _ : Fin n => Measure.pi (fun _ : V => μ)) := by
    apply Measure.ext_of_singleton
    intro y
    have fiber : cur ⁻¹' {y}={fun a : Fin n × V => y a.1 a.2} := by
      ext x
      constructor
      · intro h; funext a; exact congrFun (congrFun (show cur x=y from h) a.1) a.2
      · rintro rfl; rfl
    rw [Measure.map_apply (measurable_of_countable cur) (measurableSet_singleton _),fiber]
    rw [←Set.univ_pi_singleton,Measure.pi_pi,←Set.univ_pi_singleton,Measure.pi_pi]
    simp_rw [←Set.univ_pi_singleton (y _),Measure.pi_pi]
    exact Fintype.prod_prod_type _
  change (Measure.pi _).map (cur ∘ latent {v} (fun _ => 1))=_
  rw [←Measure.map_map (measurable_of_countable _) (measurable_of_countable _),latent_product]
  exact regroup

/-- At every original root the finite connected-component size has a sharp
subcritical exponential-moment bound. The excess above one is δ/2, supplying
the factor δ that would be lost by integrating the ordinary exponential tail. -/
theorem original_root_exponential (n : ℕ) (room : Fintype.card V≤n) (v : V) (μ : Measure Bool)
    [IsProbabilityMeasure μ] (sub : (Fintype.card V:ℝ)*μ.real {true}<1) :
    let δ := 1-(Fintype.card V:ℝ)*μ.real {true}
    (∫ b : Address n V → Bool,exp ((δ^2/4)*(ordinaryRootSize (graph b) v:ℝ))
      ∂Measure.pi (fun _ : Address n V => μ))≤1+δ/2 := by
  let δ := 1-(Fintype.card V:ℝ)*μ.real {true}
  let θ := δ^2/4
  let u := log (1+δ/2)
  let P := Measure.pi (fun _ : Address n V => μ)
  let row := Measure.pi (fun _ : V => μ)
  let table (b : Address n V → Bool) (i : Fin n) (w : V) := latent {v} (fun _ => 1) b (i,w)
  let F (x : Fin n → (V → Bool)) := exp (θ*(busyVisits (List.ofFn (fun i => offspring (x i))) 1:ℝ))
  have dp : 0<δ := sub_pos.mpr sub
  have un : 0≤u := Real.log_nonneg (le_add_of_nonneg_right (div_nonneg dp.le (by norm_num)))
  have one : 0<1+δ/2 := by linarith
  have cmp (b) : exp (θ*(ordinaryRootSize (graph b) v:ℝ))≤F (table b) := by
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (show 0≤θ by positivity)
    have size : ordinaryRootSize (graph b) v=(univ.filter (fun w => (graph b).Reachable v w)).card := by
      unfold ordinaryRootSize; apply congrArg Finset.card; ext w; simp only [mem_filter,mem_univ,true_and]
    rw [size]
    exact_mod_cast component_le_busy_visits n room v b
  apply (integral_mono (μ:=P) Integrable.of_finite Integrable.of_finite cmp).trans
  have push := completed_ordinary_rows n v μ
  change P.map table=Measure.pi (fun _ : Fin n => row) at push
  rw [←integral_map (measurable_of_countable table).aemeasurable (measurable_of_countable F).aestronglyMeasurable,push]
  have bound := finite_busy_exponential row (offspring (V:=V)) θ u un (ordinary_exponential_step (V:=V) μ sub) n 1
  simpa [F,u,exp_log one] using bound

end GTAll.Quenched
