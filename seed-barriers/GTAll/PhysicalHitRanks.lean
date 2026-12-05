import GTAll.FirstHitLaw

set_option autoImplicit false

namespace GTAll.HitTimes
open scoped Classical
open MeasureTheory GTAll.Marks Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

def finiteRows (H : ℕ) (z : (V → ℕ) × (Cell H V → Bool)) (v : V) : Row H :=
  (z.1 v,fun j => z.2 (j,v))

theorem finite_rows (S : Finset V) (H : ℕ) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    MeasurePreserving (finiteRows (V:=V) H) ((Measure.pi (fun _ : V => ν)).prod (Measure.pi (fun _ : Cell H V => μ)))
      (Measure.pi (fun _ : V => rowLaw H ν μ)) := by
  let fresh := (MeasurePreserving.id (Measure.pi (fun _ : V => ν))).skew_product
    (measurable_of_countable (Function.uncurry (latent (n:=H) S)))
    (Filter.Eventually.of_forall (fun r => latent_product (n:=H) S r μ))
  refine ⟨measurable_of_countable _,?_⟩
  rw [←fresh.map_eq,Measure.map_map (measurable_of_countable _) fresh.measurable]
  exact rows_product S ν μ

/-- One common random variable for *all* ranks up to H, constructed from the
    actual physical adaptive graph and the same extended iid latent tape. -/
noncomputable def categories {n : ℕ} (S : Finset V) (H : ℕ) (z : (V → ℕ) × Innovations n V) (i : {v // v∉S}) :=
  timeCategory H (finiteRows H (z.1,prefixTape H (fullTape S z.1 z.2)) i.val)

theorem categories_law {n : ℕ} (S : Finset V) (H : ℕ) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    MeasurePreserving (categories (n:=n) S H) ((Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ))
      (Measure.pi (fun _ : {v // v∉S} => categoryLaw H ν μ)) := by
  classical
  let labels := Measure.pi (fun _ : V => ν)
  haveI : IsProbabilityMeasure labels := by dsimp [labels]; infer_instance
  haveI : IsProbabilityMeasure (rowLaw H ν μ) := by unfold rowLaw; infer_instance
  have joint : MeasurePreserving (fun z : (V → ℕ) × Innovations n V => (z.1,fullTape S z.1 z.2))
      (labels.prod (innovationLaw n V μ)) (labels.prod (Measure.infinitePi (fun _ : ℕ × V => μ))) :=
    ⟨measurable_fst.prodMk (fullTape_measurable S),full_joint S labels μ⟩
  have pref : MeasurePreserving (prefixTape H) (Measure.infinitePi (fun _ : ℕ × V => μ))
      (Measure.pi (fun _ : Cell H V => μ)) := ⟨prefix_measurable _,prefix_product H μ⟩
  have raw := (finite_rows S H ν μ).comp (((MeasurePreserving.id labels).prod pref).comp joint)
  let b := categoryLaw H ν μ
  have toTime := measurePreserving_pi (fun _ : V => rowLaw H ν μ) (fun _ : V => b)
    (f:=fun _ => timeCategory H) (fun _ => ⟨measurable_of_countable _,rfl⟩)
  let restrict (f : V → Fin (H+2)) (i : {v // v∉S}) := f i.val
  have sub : MeasurePreserving restrict (Measure.pi (fun _ : V => b)) (Measure.pi (fun _ : {v // v∉S} => b)) := by
    have split := measurePreserving_piEquivPiSubtypeProd (fun _ : V => b) (fun v => v∉S)
    have fst : MeasurePreserving Prod.fst
        ((Measure.pi (fun _ : {v // v∉S} => b)).prod (Measure.pi (fun _ : {v // ¬v∉S} => b)))
        (Measure.pi (fun _ : {v // v∉S} => b)) := ⟨measurable_fst, by simp⟩
    exact fst.comp split
  exact sub.comp (toTime.comp raw)

end GTAll.HitTimes
