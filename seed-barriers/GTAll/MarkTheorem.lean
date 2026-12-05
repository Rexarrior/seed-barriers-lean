import GTAll.Continuation
import GTAll.BinomialLaw

namespace GTAll.Marks
open MeasureTheory Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

def prefixTape (m : ℕ) (z : Tape V) : Cell m V → Bool := fun c => z (c.1.val,c.2)

omit [Fintype V] [DecidableEq V] in
theorem prefix_measurable (m : ℕ) : Measurable (prefixTape (V:=V) m) :=
  measurable_pi_iff.mpr (fun c => measurable_pi_apply (c.1.val,c.2))

/-- Every finite collection of columns of the single infinite iid tape has
    the expected product marginal. -/
theorem prefix_product (m : ℕ) (μ : Measure Bool) [IsProbabilityMeasure μ] :
    (Measure.infinitePi (fun _ : ℕ × V => μ)).map (prefixTape m) =
      Measure.pi (fun _ : Cell m V => μ) := by
  classical
  apply Measure.ext_of_singleton
  intro x
  let embed (i : Cell m V) : ℕ × V := (i.1.val,i.2)
  have inj : Function.Injective embed := by
    intro a b h
    exact Prod.ext (Fin.ext (congrArg (Prod.fst : ℕ × V → ℕ) h)) (congrArg (Prod.snd : ℕ × V → V) h)
  let B (j : ℕ × V) : Set Bool := if h : j.1 < m then {x (⟨j.1,h⟩,j.2)} else Set.univ
  have fiber : prefixTape m ⁻¹' {x} = Set.pi (↑(univ.image embed)) B := by
    ext w
    change (prefixTape m w = x) ↔ (∀ j ∈ univ.image embed, w j ∈ B j)
    constructor
    · intro h j hj
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      simpa [B,embed,i.1.isLt,prefixTape] using congrFun h i
    · intro h
      funext i
      simpa [B,embed,i.1.isLt,prefixTape] using h (embed i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  rw [Measure.map_apply (prefix_measurable m) (measurableSet_singleton _),fiber,
    Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete),
    Finset.prod_image inj.injOn, ← Set.univ_pi_singleton x,Measure.pi_pi]
  exact prod_congr rfl (fun i _ => by simp [B,embed,i.1.isLt])

abbrev Innovations (n : ℕ) (V : Type*) := (Address n V → Bool) × Tape V

noncomputable def innovationLaw (n : ℕ) (V : Type*) [Fintype V] (μ : Measure Bool)
    [IsProbabilityMeasure μ] : Measure (Innovations n V) :=
  (Measure.pi (fun _ : Address n V => μ)).prod (Measure.infinitePi (fun _ : ℕ × V => μ))

instance (μ : Measure Bool) [IsProbabilityMeasure μ] : IsProbabilityMeasure (innovationLaw n V μ) := by
  unfold innovationLaw; infer_instance

noncomputable def fullTape (S : Finset V) (R : V → ℕ) (w : Innovations n V) :=
  splice (latent S R w.1,w.2)

private theorem with_tail {Y Z T W : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace T] [MeasurableSpace W] (f : Y × Z → W) (hf : Measurable f) :
    Measurable (fun p : Y × (Z × T) => f (p.1,p.2.1)) := by
  have h : Measurable (fun p : Y × (Z × T) => (p.1,p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  exact hf.comp h

set_option maxHeartbeats 1000000 in
theorem fullTape_measurable (S : Finset V) :
    Measurable (Function.uncurry (fullTape (n:=n) S)) := by
  have h₁ : Measurable (fun p : (V → ℕ) × Innovations n V => latent S p.1 p.2.1) :=
    with_tail (fun p : (V → ℕ) × (Address n V → Bool) => latent S p.1 p.2) (measurable_of_countable _)
  exact splice_measurable.comp (h₁.prodMk (measurable_snd.comp measurable_snd))

/-- Product law of the threshold vector and the complete infinite mark array;
    this identity holds for each seed set and any law of the threshold vector. -/
theorem full_joint (S : Finset V) (lawR : Measure (V → ℕ)) [IsProbabilityMeasure lawR]
    (μ : Measure Bool) [IsProbabilityMeasure μ] :
    (lawR.prod (innovationLaw n V μ)).map (fun p => (p.1,fullTape S p.1 p.2)) =
      lawR.prod (Measure.infinitePi (fun _ : ℕ × V => μ)) :=
  ((MeasurePreserving.id lawR).skew_product (fullTape_measurable S)
    (Filter.Eventually.of_forall (fun r => extended_product (n:=n) S r μ))).map_eq

/-- Count by time t in the common, unbounded tape. -/
def lastingCount (S : Finset V) (r : V → ℕ) (z : Tape V) (t : ℕ) :=
  nonseedCount S r (prefixTape t z) t

/-- No restriction on deterministic t, including times after all vertices have
    been served. Realized by the same graph, thresholds and infinite tape. -/
theorem full_count_law (S : Finset V) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (μ : Measure Bool) [IsProbabilityMeasure μ] (t : ℕ) :
    ((Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)).map
      (fun p => lastingCount S p.1 (fullTape S p.1 p.2) t) =
    binomLaw {v // v ∉ S} (hitLaw t t ν μ) := by
  let labels := Measure.pi (fun _ : V => ν)
  haveI : IsProbabilityMeasure labels := by dsimp [labels]; infer_instance
  have joint : MeasurePreserving (fun p : (V → ℕ) × Innovations n V => (p.1,fullTape S p.1 p.2))
      (labels.prod (innovationLaw n V μ)) (labels.prod (Measure.infinitePi (fun _ : ℕ × V => μ))) :=
    ⟨measurable_fst.prodMk (fullTape_measurable S),full_joint S labels μ⟩
  have pref : MeasurePreserving (prefixTape t) (Measure.infinitePi (fun _ : ℕ × V => μ))
      (Measure.pi (fun _ : Cell t V => μ)) := ⟨prefix_measurable _,prefix_product t μ⟩
  have full := ((MeasurePreserving.id labels).prod pref).comp joint
  have finite := (MeasurePreserving.id labels).skew_product
    (measurable_of_countable (Function.uncurry (latent (n:=t) S)))
    (Filter.Eventually.of_forall (fun r => latent_product (n:=t) S r μ))
  let test (p : (V → ℕ) × (Cell t V → Bool)) := nonseedCount S p.1 p.2 t
  have hf := congrArg (Measure.map test) full.map_eq
  have hs := congrArg (Measure.map test) finite.map_eq
  rw [Measure.map_map (measurable_of_countable _) full.measurable] at hf
  rw [Measure.map_map (measurable_of_countable _) finite.measurable] at hs
  exact (hf.trans hs.symm).trans (count_law (n:=t) S t ν μ).2

/-- Values up to n are identical to the finite coupled array, pathwise. -/
theorem lasting_eq (S : Finset V) (r : V → ℕ) (w : Innovations n V) (t : ℕ) (ht : t ≤ n) :
    lastingCount S r (fullTape S r w) t = nonseedCount S r (latent S r w.1) t := by
  have cnt (v : V) : count (prefixTape t (fullTape S r w)) t v = count (latent S r w.1) t v := by
    apply card_bij (fun i _ => Fin.castLE ht i)
    · intro i hi
      apply mem_filter.mpr
      refine ⟨mem_univ _,i.isLt,?_⟩
      simpa [prefixTape,fullTape,splice,i.isLt.trans_le ht] using (mem_filter.mp hi).2.2
    · exact fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
    · intro j hj
      obtain ⟨ltj,b⟩ := (mem_filter.mp hj).2
      refine ⟨⟨j.val,ltj⟩,mem_filter.mpr ⟨mem_univ _,ltj,?_⟩,Fin.ext rfl⟩
      simpa [prefixTape,fullTape,splice,j.isLt] using b
  simp [lastingCount,nonseedCount,cnt]

theorem full_extinction (hn : Fintype.card V ≤ n) (S : Finset V) (r : V → ℕ) (w : Innovations n V) :
    let T := (closure (graph w.1) r S).card
    let L (t : ℕ) : ℤ := S.card + (lastingCount S r (fullTape S r w) t : ℤ) - t
    L T = 0 ∧ ∀ t < T, 0 < L t := by
  obtain ⟨bound,zero,prior⟩ := extinction_queue hn S r w.1
  dsimp only at bound zero prior ⊢
  refine ⟨?_,fun t ht => ?_⟩
  · rw [lasting_eq S r w _ bound]; exact zero
  · rw [lasting_eq S r w t (ht.le.trans bound)]; exact prior t ht


/-- The Bernoulli parameter used in the count law is exactly
    Pr{Bin(t,p) ≥ R}, using an independent copy of the label R. -/
theorem threshold_binomial_parameter (t : ℕ) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    hitLaw t t ν μ {true} = (ν.prod (binomLaw (Fin t) μ)) {z | z.1 ≤ z.2} := by
  have hr : MeasurePreserving (rowCount (n:=t) t) _ _ :=
    ⟨measurable_of_countable _,row_count_law μ t (le_refl t)⟩
  have hp := (MeasurePreserving.id ν).prod hr
  rw [hit_parameter]
  exact hp.measure_preimage (MeasurableSet.of_discrete : MeasurableSet {z : ℕ × ℕ | z.1 ≤ z.2}).nullMeasurableSet

section
local instance : MeasurableSpace (Finset V) := ⊤
local instance : DiscreteMeasurableSpace (Finset V) := ⟨fun _ => trivial⟩

set_option maxHeartbeats 1000000 in
/-- Joint independence for every law of the seed and threshold inputs. -/
theorem seeds_labels_independent_array (θ : Measure (Finset V × (V → ℕ))) [IsProbabilityMeasure θ]
    (μ : Measure Bool) [IsProbabilityMeasure μ] :
    (θ.prod (innovationLaw n V μ)).map (fun p => (p.1,fullTape p.1.1 p.1.2 p.2)) =
      θ.prod (Measure.infinitePi (fun _ : ℕ × V => μ)) := by
  let f (sr : Finset V × (V → ℕ)) (w : Innovations n V) := fullTape sr.1 sr.2 w
  have h₁ : Measurable (fun p : (Finset V × (V → ℕ)) × Innovations n V =>
      latent p.1.1 p.1.2 p.2.1) :=
    with_tail (fun p : (Finset V × (V → ℕ)) × (Address n V → Bool) => latent p.1.1 p.1.2 p.2)
      (measurable_of_countable _)
  have hm : Measurable (Function.uncurry f) :=
    splice_measurable.comp (h₁.prodMk (measurable_snd.comp measurable_snd))
  exact ((MeasurePreserving.id θ).skew_product hm
    (Filter.Eventually.of_forall (fun sr => extended_product (n:=n) sr.1 sr.2 μ))).map_eq

end

/-- Lemma fm-marks: the original edge marginal, infinite iid array at fixed
    seeds and thresholds, pathwise first zero, and binomial count at every
    deterministic time conditional on the fixed seed identities. -/
theorem mark_array_and_extinction (hn : Fintype.card V ≤ n) (S : Finset V)
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    ((Measure.pi (fun _ : Address n V => μ)).map
      (fun ω (e : {e : Sym2 V // ¬e.IsDiag}) => ω (.inl e.val)) =
      Measure.pi (fun _ : {e : Sym2 V // ¬e.IsDiag} => μ)) ∧
    (∀ r : V → ℕ, (innovationLaw n V μ).map (fullTape S r) =
      Measure.infinitePi (fun _ : ℕ × V => μ)) ∧
    (∀ (r : V → ℕ) (w : Innovations n V),
      let T := (closure (graph w.1) r S).card
      let L (t : ℕ) : ℤ := S.card + (lastingCount S r (fullTape S r w) t : ℤ) - t
      L T = 0 ∧ ∀ t < T, 0 < L t) ∧
    (∀ t k : ℕ,
      let Q := (ν.prod (binomLaw (Fin t) μ)) {z | z.1 ≤ z.2}
      let m := Fintype.card V-S.card
      ((Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ))
        {p | lastingCount S p.1 (fullTape S p.1 p.2) t = k} =
        m.choose k * Q^k * (1-Q)^(m-k)) := by
  refine ⟨original_edges μ,fun _ => extended_product _ _ _,full_extinction hn S,?_⟩
  intro t k
  have h := congrArg (fun m : Measure ℕ => m {k}) (full_count_law (n:=n) S ν μ t)
  change (Measure.map _ _) {k} = (binomLaw _ _) {k} at h
  haveI : IsProbabilityMeasure (hitLaw t t ν μ) :=
    isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  rw [binomial_mass,threshold_binomial_parameter, (count_law (n:=n) S t ν μ).1] at h
  have hm : Measurable (fun p : (V → ℕ) × Innovations n V =>
      lastingCount S p.1 (fullTape S p.1 p.2) t) := by
    have g : Measurable (fun p : (V → ℕ) × Innovations n V =>
      (p.1,prefixTape t (fullTape S p.1 p.2))) :=
      measurable_fst.prodMk ((prefix_measurable t).comp (fullTape_measurable S))
    exact (measurable_of_countable (fun p : (V → ℕ) × (Cell t V → Bool) =>
      nonseedCount S p.1 p.2 t)).comp g
  rw [Measure.map_apply hm (measurableSet_singleton _)] at h
  exact h

end GTAll.Marks
