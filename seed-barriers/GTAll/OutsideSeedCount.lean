import GTAll.SeedContacts
import GTAll.PhysicalSigns

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Clocks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
local instance outsideSeedCountFinsetSpace : MeasurableSpace (Finset V) := ⊤
local instance outsideSeedCountFinsetDiscrete : DiscreteMeasurableSpace (Finset V) := ⟨fun _ => trivial⟩

/-- Marginal mean on the fixed-size seed law for any deterministic class. -/
theorem seed_class_mean (k : ℕ) (hk : k≤Fintype.card V) (L : Finset V) :
    (∫ S : Finset V,((S∩L).card:ℝ) ∂seeds k hk)=(k/(Fintype.card V:ℝ))*L.card := by
  let g (v : V) (S : Finset V) := if v∈S then (1:ℝ) else 0
  have point (S : Finset V) : ((S∩L).card:ℝ)=∑ v∈L,g v S := by
    simp [g,sum_ite_mem,inter_comm]
  have marg (v : V) : (∫ S,g v S ∂seeds k hk)=(k/(Fintype.card V:ℝ)) := by
    let ev := {S : Finset V | v∈S}
    have eq : g v=ev.indicator (fun _ => (1:ℝ)) := by funext S; simp [ev,g,Set.indicator_apply]
    rw [eq]
    rw [integral_indicator MeasurableSet.of_discrete,setIntegral_const]
    simpa [ev] using uniform_seed_marginal k hk v
  simp_rw [point]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  simp [marg,nsmul_eq_mul,mul_comm]

/-- Negative correlations pay only for the small complementary class.
    Fixing the total k identifies the outside centered count with the
    negative of the centered ordinary count almost surely. -/
theorem outside_seed_variance (k : ℕ) (hk : k≤Fintype.card V) (O : Finset V) :
    variance (fun S : Finset V => ((S \ O).card:ℝ)) (seeds k hk)≤(k/(Fintype.card V:ℝ))*O.card := by
  let μ := seeds (V:=V) k hk
  let inside (S : Finset V) : ℝ := (S∩O).card
  let outside (S : Finset V) : ℝ := (S \ O).card
  let A (v : ↥O) : Finset V := {v.val}
  have distinct (u v : ↥O) (ne : u≠v) : Disjoint (A u) (A v) := by
    have nv : u.val≠v.val := fun eq => ne (Subtype.ext eq)
    simpa [A] using Ne.symm nv
  have form (S : Finset V) : (∑ v : ↥O,seedContribution (A v) S)=inside S := by
    simp [A,seedContribution,seedHit,inside,Finset.sum_coe_sort,sum_ite_mem,inter_comm,Finset.filter_attach,Finset.filter_mem_eq_inter]
    apply card_bij (fun a _ => a.val)
    · intro a ha; exact mem_inter.mpr ⟨a.property,(mem_filter.mp ha).2⟩
    · exact fun _ _ _ _ eq => Subtype.ext eq
    · intro a ha
      exact ⟨⟨a,(mem_inter.mp ha).1⟩,mem_filter.mpr ⟨Finset.mem_attach _ _,(mem_inter.mp ha).2⟩,rfl⟩
  have bound := seeded_mass_variance k hk A distinct
  change variance (fun S => ∑ v : ↥O,seedContribution (A v) S) μ≤_ at bound
  simp_rw [form] at bound
  have actual : outside =ᵐ[μ] fun S => (k:ℝ)-inside S := by
    filter_upwards [GTAll.ClockMargins.seeds_card_ae k hk] with S h
    have m := card_sdiff_add_card_inter S O
    dsimp [inside,outside]
    exact eq_sub_of_add_eq (by exact_mod_cast m.trans h)
  have changeMean : (∫ S,outside S ∂μ)=(k:ℝ)-(∫ S,inside S ∂μ) := by
    rw [integral_congr_ae actual,integral_sub (integrable_const _) Integrable.of_finite,integral_const]
    simp
  have veq : variance outside μ=variance inside μ := by
    rw [variance_eq_integral (measurable_of_countable _).aemeasurable,
        variance_eq_integral (measurable_of_countable _).aemeasurable,changeMean]
    apply integral_congr_ae
    filter_upwards [actual] with S hs
    rw [hs]; ring
  change variance outside μ≤_
  rw [veq]
  simpa [A] using bound

end GTAll.Quenched
