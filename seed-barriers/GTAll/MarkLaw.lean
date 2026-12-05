import GTAll.MarkPolicy
import Mathlib.MeasureTheory.Measure.Prod

namespace GTAll.Marks
open MeasureTheory Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

abbrev Row (n : ℕ) := ℕ × (Fin n → Bool)
abbrev Input (n : ℕ) (V : Type*) := (V → ℕ) × (Address n V → Bool)

noncomputable def experiment (n : ℕ) (V : Type*) [Fintype V] (ν : Measure ℕ)
    (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] : Measure (Input n V) :=
  (Measure.pi (fun _ : V => ν)).prod (Measure.pi (fun _ : Address n V => μ))

noncomputable def rowLaw (n : ℕ) (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ] :
    Measure (Row n) := ν.prod (Measure.pi (fun _ : Fin n => μ))

noncomputable def rows (S : Finset V) (s : Input n V) (v : V) : Row n :=
  (s.1 v, fun i => latent S s.1 s.2 (i,v))

instance (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (rowLaw n ν μ) := by unfold rowLaw; infer_instance

private theorem pi_atom {I α : Type*} [Fintype I] [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] (x : I → α) : (Measure.pi (fun _ : I => μ)) {x} = ∏ i, μ {x i} := by
  rw [← Set.univ_pi_singleton x, Measure.pi_pi]

/-- Fixed S, arbitrary iid natural-valued thresholds. Original edges and
    labels start in product measure. After adaptive exposure the *joint* law
    of threshold and latent mark rows is still the indicated product. -/
theorem rows_product (S : Finset V) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    (experiment n V ν μ).map (rows S) = Measure.pi (fun _ : V => rowLaw n ν μ) := by
  classical
  apply Measure.ext_of_singleton
  intro y
  let r : V → ℕ := fun v => (y v).1
  let x : Cell n V → Bool := fun c => (y c.2).2 c.1
  have fiber : (rows S) ⁻¹' {y} = {r} ×ˢ ((latent S r) ⁻¹' {x}) := by
    ext s
    change (rows S s = y) ↔ s.1 = r ∧ latent S r s.2 = x
    constructor
    · intro h
      have hr : s.1 = r := funext (fun v => congrArg Prod.fst (congrFun h v))
      refine ⟨hr, ?_⟩
      funext c
      rw [← hr]
      exact congrFun (congrArg Prod.snd (congrFun h c.2)) c.1
    · rintro ⟨hr,hx⟩
      funext v
      apply Prod.ext (congrFun hr v)
      funext i
      change latent S s.1 s.2 (i,v) = _
      rw [hr]
      exact congrFun hx (i,v)
  have atom := congrArg (fun m : Measure (Cell n V → Bool) => m {x}) (latent_product S r μ)
  change (Measure.map _ _) {x} = (Measure.pi (fun _ : Cell n V => μ)) {x} at atom
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)] at atom
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), fiber,
    experiment,Measure.prod_prod,atom,pi_atom,pi_atom,pi_atom]
  rw [Fintype.prod_prod_type_right, ← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro v _
  change ν {(y v).1} * (∏ i : Fin n, μ {(y v).2 i}) =
    (ν.prod (Measure.pi (fun _ : Fin n => μ))) {y v}
  rw [← pi_atom]
  have eqset : ({y v} : Set (Row n)) = {(y v).1} ×ˢ {(y v).2} := Set.singleton_prod_singleton.symm
  rw [eqset,Measure.prod_prod]

def rowCount (t : ℕ) (b : Fin n → Bool) : ℕ :=
  (univ.filter (fun i : Fin n => i.val < t ∧ b i)).card

def crossed (t : ℕ) (r : Row n) := decide (r.1 ≤ rowCount t r.2)

/-- A binomial law is the distribution of the number of successes among a
    finite family of independent bits, each with common law b. -/
noncomputable def binomLaw (I : Type*) [Fintype I] (b : Measure Bool) : Measure ℕ :=
  (Measure.pi (fun _ : I => b)).map (fun f => (univ.filter (fun i : I => f i = true)).card)

/-- The one-row success law has mass at true equal to the probability that
    an independent threshold is met by t marks. -/
noncomputable def hitLaw (t n : ℕ) (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ] :=
  (rowLaw n ν μ).map (crossed t)

theorem hit_parameter (t n : ℕ) (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ] :
    hitLaw t n ν μ {true} =
    (rowLaw n ν μ) {z | z.1 ≤ rowCount t z.2} := by
  rw [hitLaw,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  congr 1
  ext z
  simp [crossed]

theorem nonseed_law (S : Finset V) (t : ℕ) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    (experiment n V ν μ).map (fun s => (univ.filter
      (fun i : {v // v ∉ S} => crossed t (rows S s i.val) = true)).card) =
      binomLaw {v // v ∉ S} (hitLaw t n ν μ) := by
  classical
  let b := hitLaw t n ν μ
  haveI : IsProbabilityMeasure (rowLaw n ν μ) := by unfold rowLaw; infer_instance
  haveI : IsProbabilityMeasure b := isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have im := (measurePreserving_pi (fun _ : V => rowLaw n ν μ) (fun _ : V => b)
    (f := fun _ => crossed t) (fun _ => ⟨measurable_of_countable _,rfl⟩)).map_eq
  let restriction (f : V → Bool) (v : {v // v ∉ S}) := f v.val
  have sub : (Measure.pi (fun _ : V => b)).map restriction =
      Measure.pi (fun _ : {v // v ∉ S} => b) := by
    let a (_ : {v // v ∉ S} → Bool) (v : {v // v ∉ S}) : V := v.val
    have hh := replay_product b (fun _ => 0) a (fun _ _ _ _ => rfl)
      (fun _ => Subtype.val_injective) 1 (fun _ => Nat.zero_lt_one)
    simpa [a,replay,restriction] using hh
  unfold binomLaw
  rw [← sub, ← im, ← rows_product S ν μ]
  simp only [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

end GTAll.Marks
