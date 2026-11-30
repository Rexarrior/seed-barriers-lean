import GTAll.OriginalPhaseEnergy
import GTAll.RevealmentTheorem
namespace GTAll.Service
open Finset Set MeasureTheory GTAll.Clocks GTAll.Revealment
open Classical
local instance fixedQuerySeedSpace {n a : ℕ} : MeasurableSpace (ExactSeeds n a) := ⊤
local instance fixedQuerySeedDiscrete {n a : ℕ} : DiscreteMeasurableSpace (ExactSeeds n a) := ⟨fun _ => trivial⟩
local instance (priority := 2000) fixedQueryEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

/-- The private exact-budget law used in the Fourier and energy identities
and the fixed-cardinality subset law of the graph are exactly the same. -/
theorem actual_private_seed_measure {n a : ℕ} (ha : a≤n)
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))] :
    (fixedSeedLaw ha).map (fun s : ExactSeeds n a => s.val)=seeds a (by simpa using ha) := by
  classical
  let U := seedOptions (V:=Fin n) a
  letI : Nonempty (ExactSeeds n a) := by
    obtain ⟨S,hS⟩ := seed_nonempty (V:=Fin n) a (by simpa using ha); exact ⟨⟨S,hS⟩⟩
  ext A hA
  rw [Measure.map_apply (measurable_of_countable _) hA]
  unfold fixedSeedLaw seeds
  rw [PMF.toMeasure_uniformOfFintype_apply _ MeasurableSet.of_discrete,PMF.toMeasure_uniformOfFinset_apply _ _ hA]
  let e : ↥((fun s : ExactSeeds n a => s.val) ⁻¹' A) ≃ ↥(U.filter (fun s => s∈A)) :=
    { toFun := fun s => ⟨s.1.1,mem_filter.mpr ⟨s.1.2,s.2⟩⟩
      invFun := fun s => ⟨⟨s.1,(mem_filter.mp s.2).1⟩,(mem_filter.mp s.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have num := Fintype.card_congr e
  rw [Fintype.card_coe] at num
  have den : Fintype.card (ExactSeeds n a)=U.card := Fintype.card_coe _
  rw [num,den]

/-- A tree querying an original bit with arbitrary private seed gives
precisely the product probability of the corresponding read event.
The order of integration agrees with private Fourier revealment. -/
theorem original_address_probability {ι Ω α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (p : ι → ℝ) (hp : ∀ i,0<p i ∧ p i<1)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Tree ι α) (i : ι) :
    addressProbability p μ T i=(μ.prod (cube p hp)).real {z : Ω×Bits ι | i∈((T z.1).run z.2).1} := by
  classical
  let E := {z : Ω×Bits ι | i∈((T z.1).run z.2).1}
  let f := E.indicator (fun _ => (1:ℝ))
  have value (z : Ω×Bits ι) : f z=(if i∈((T z.1).run z.2).1 then 1 else 0) := by
    simp only [f,E,Set.indicator_apply,Set.mem_setOf_eq]
  have prod := integral_prod f (Integrable.of_finite (μ:=μ.prod (cube p hp)))
  have right : (μ.prod (cube p hp)).real E=∫ z,f z ∂μ.prod (cube p hp) := (integral_indicator_one MeasurableSet.of_discrete).symm
  change _=(μ.prod (cube p hp)).real E
  rw [right,prod]
  unfold addressProbability
  rw [joint_integral p _ (fun _ => Integrable.of_finite)]
  apply integral_congr_ae
  refine .of_forall (fun s => ?_)
  simp only [cube_integral,value]
end GTAll.Service
