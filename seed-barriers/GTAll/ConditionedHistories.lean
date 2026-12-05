import GTAll.HistoryMixture

namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Clocks
open scoped Classical
set_option autoImplicit false
variable {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]

/-- Uniform simple completions are exactly the conditional law of the
    unbiased matching, including every event on its full outcome. -/
theorem finite_conditioned {X : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (H : Finset X) (hp : H.Nonempty) (A : Set X) :
    let U := (PMF.uniformOfFintype X).toMeasure
    U.real (A ∩ (H:Set X))/U.real (H:Set X)=(PMF.uniformOfFinset H hp).toMeasure.real A := by
  classical
  have Hp : 0<(H.card:ℝ) := by exact_mod_cast card_pos.mpr hp
  have Xp : 0<(Fintype.card X:ℝ) := by positivity
  dsimp only
  have id : (univ.filter (fun x : X => x∈A ∩ (H:Set X)))=H.filter (fun x => x∈A) := by ext; simp [and_comm]
  rw [measureReal_def,PMF.toMeasure_uniformOfFintype_apply _ MeasurableSet.of_discrete,ENNReal.toReal_div,
    measureReal_def,PMF.toMeasure_uniformOfFintype_apply _ MeasurableSet.of_discrete,ENNReal.toReal_div,
    measureReal_def,PMF.toMeasure_uniformOfFinset_apply _ _ MeasurableSet.of_discrete,ENNReal.toReal_div]
  simp only [id,ENNReal.toReal_natCast]
  have all : univ.filter (fun x : X => x∈(H:Set X))=H := by ext; simp
  simp only [Fintype.card_subtype,id,all]; field_simp

/-- An event may involve all external data, all revealed pairs and the
    predictable policy. External data have arbitrary law and are independent
    of the initial full matching. -/
theorem conditioned_histories (owner : E → V) (D : ℕ) (cap : ∀ i,(ownerRow owner i).card≤D)
    [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (choose : Ω → ReserveRule E) (valid : ∀ ω h R,R.Nonempty → choose ω h R∈R)
    (simple : (univ.filter (fun f : Perfect E => SimpleEnds owner f.val)).Nonempty)
    (m : ℕ) (pop : 2*m≤Fintype.card E) (event : Ω → List (E × E) → Prop)
    (meas : MeasurableSet {z : Ω × Perfect E | event z.1 (reveal (choose z.1) z.2 m [] univ)}) :
    let H := univ.filter (fun f : Perfect E => SimpleEnds owner f.val)
    let U := (PMF.uniformOfFinset (univ : Finset (Perfect E)) (simple.mono (subset_univ _))).toMeasure
    let S := (PMF.uniformOfFinset H simple).toMeasure
    let A := {z : Ω × Perfect E | event z.1 (reveal (choose z.1) z.2 m [] univ)}
    |(μ.prod S).real A-(μ.prod U).real A|≤(m:ℝ)*(2*((D+1)*D):ℕ)/((Fintype.card E:ℝ)-2*m+1) := by
  classical
  dsimp only
  apply mix_history_bounds μ _ _ _ _ meas meas
  intro ω
  let A := {f : Perfect E | event ω (reveal (choose ω) f m [] univ)}
  let G := fun h => if event ω h then (1:ℝ) else 0
  have h := history_distance owner D cap (by obtain ⟨f,hf⟩ := simple; exact ⟨f,(mem_filter.mp hf).2⟩)
    (choose ω) (valid ω) G (by intro h; dsimp [G]; split <;> constructor <;> norm_num) m pop
  simpa only [finite_uniform_test,G,Set.mem_setOf_eq] using h

end GTAll.Enumeration
