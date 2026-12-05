import GTAll.SeedMixtureBound
import GTAll.SeedContacts
namespace GTAll.Quenched
open MeasureTheory Set GTAll.Clocks
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
local instance (priority := 1100) privateSeedSpace : MeasurableSpace (Finset V) := ⊤
local instance privateSeedDiscrete : DiscreteMeasurableSpace (Finset V) := ⟨fun _ => trivial⟩

omit [DecidableEq V] in
/-- Price an arbitrary exceptional private seed event just once, under
the actual fixed-size sampling law, before integrating over free bits. -/
theorem private_seed_exception_price (a : ℕ) (ha : a≤Fintype.card V) (Q : Measure Ω) [IsProbabilityMeasure Q]
    (A : Set (Finset V)) (F : Finset V → Set Ω) {c : ℝ} (cn : 0≤c)
    (paid : ∀ S,S∉A → Q.real (F S)≤c) :
    ((seeds a ha).prod Q).real {z : Finset V×Ω | z.2∈F z.1}≤(seeds a ha).real A+c := by
  classical
  let E S := if S∈A then ∅ else F S
  have on (S : Finset V) : Q.real (E S)≤c := by
    by_cases hit : S∈A
    · simpa only [E,if_pos hit,measureReal_empty] using cn
    · simpa only [E,if_neg hit] using paid S hit
  have individual := finite_mixture_bound (seeds a ha) Q E on
  have sub : {z : Finset V×Ω | z.2∈F z.1} ⊆ (A ×ˢ (univ : Set Ω)) ∪ {z | z.2∈E z.1} := by
    rintro ⟨S,b⟩ hb
    by_cases hit : S∈A
    · exact Or.inl ⟨hit,mem_univ _⟩
    · exact Or.inr (by simpa only [E,if_neg hit,mem_setOf_eq] using hb)
  have single : ((seeds a ha).prod Q).real (A ×ˢ (univ : Set Ω))=(seeds a ha).real A := by
    rw [measureReal_prod_prod,measureReal_univ_eq_one,mul_one]
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans (add_le_add single.le individual))

theorem private_seed_block_price (a : ℕ) (ha : a≤Fintype.card V) (Q : Measure Ω) [IsProbabilityMeasure Q]
    (block : Finset V) (F : Finset V → Set Ω) {c : ℝ} (cn : 0≤c)
    (paid : ∀ S,Disjoint S block → Q.real (F S)≤c) :
    ((seeds a ha).prod Q).real {z : Finset V×Ω | z.2∈F z.1}≤(a/(Fintype.card V:ℝ))*block.card+c := by
  classical
  apply (private_seed_exception_price a ha Q (seedHit block) F cn (fun S hs => paid S (not_not.mp hs))).trans
  exact add_le_add_right (seed_hit_union a ha block) _
end GTAll.Quenched
