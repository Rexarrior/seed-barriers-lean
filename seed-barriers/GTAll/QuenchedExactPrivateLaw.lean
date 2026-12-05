import GTAll.OriginalPhaseEnergy
namespace GTAll.Service
open MeasureTheory Finset GTAll.Clocks
open Classical
local instance (priority := 2000) exactPrivateFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq
local instance privateSeedMeas {n k : ℕ} : MeasurableSpace (ExactSeeds n k) := ⊤
local instance privateSeedDisc {n k : ℕ} : DiscreteMeasurableSpace (ExactSeeds n k) := ⟨fun _ => trivial⟩
local instance privateFinsetMeas {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance privateFinsetDisc {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Forgetting the size certificate in the private exact seed law gives
the ambient seed measure used by the original graph decision tree. -/
theorem original_private_seed_pushforward {n k : ℕ} (kn : k≤n) :
    (fixedSeedLaw kn).map (fun S : ExactSeeds n k => S.val)=
      seeds k (by simpa using kn : k≤Fintype.card (Fin n)) := by
  apply Measure.ext_of_singleton
  intro S
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton S)]
  unfold seeds
  rw [PMF.toMeasure_apply_singleton _ S (measurableSet_singleton S),PMF.uniformOfFinset_apply]
  by_cases ok : S∈seedOptions (V:=Fin n) k
  · let s : ExactSeeds n k := ⟨S,ok⟩
    letI : Nonempty (ExactSeeds n k) := ⟨s⟩
    have fiber : (fun z : ExactSeeds n k => z.val) ⁻¹' {S}={s} := by
      ext z
      exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val (show z=s from h)⟩
    rw [fiber,if_pos ok]
    unfold fixedSeedLaw
    rw [PMF.toMeasure_apply_singleton _ s (measurableSet_singleton s),PMF.uniformOfFintype_apply]
    simp only [ExactSeeds,Fintype.card_coe]
  · have fiber : (fun z : ExactSeeds n k => z.val) ⁻¹' {S}=∅ := by
      apply Set.eq_empty_iff_forall_not_mem.mpr
      intro z h
      apply ok
      exact (show z.val=S from h) ▸ z.property
    rw [fiber,measure_empty,if_neg ok]

/-- Equality of the seed averages before taking a variance or Dirichlet
form. This holds for every fixed numerical delay and original graph bit word. -/
theorem original_private_seed_integral {n k : ℕ} (kn : k≤n) (f : Finset (Fin n) → ℂ) :
    (∫ S,f S ∂seeds k (by simpa using kn : k≤Fintype.card (Fin n)))=
    ∫ S : ExactSeeds n k,f S.val ∂fixedSeedLaw kn := by
  rw [←original_private_seed_pushforward kn]
  exact integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable f).aestronglyMeasurable
end GTAll.Service
