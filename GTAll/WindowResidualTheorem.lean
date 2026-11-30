import GTAll.WindowResidualPhysical
import GTAll.ConditionalFirstPrefix

namespace GTAll.ERCenter
open MeasureTheory Finset GTAll.Rows GTAll.Marks GTAll.SeedCoupling GTAll.Clocks Real

/-- Transfer a seedwise upper bound to the uniform independent seed law
without applying it to sets with incorrect cardinality. -/
theorem uniform_seed_event_price {n : ℕ} (k : Fin (n+1))
    [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : Finset (Fin n) → Set Ω) {b : ℝ}
    (ub : ∀ S : Finset (Fin n),S.card=k.val → P.real (E S)≤b) :
    let θ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
    (θ.prod P).real {z | z.2∈E z.1}≤b := by
  intro θ
  let U := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
  let hk := Nat.le_of_lt_succ k.isLt
  have law : MeasurePreserving (segment hk) U θ := ⟨measurable_of_countable _,segment_law hk⟩
  let A := {z : Finset (Fin n) × Ω | z.2∈E z.1}
  have eq := congrArg ENNReal.toReal ((law.prod (MeasurePreserving.id P)).measure_preimage A.to_countable.measurableSet.nullMeasurableSet)
  change (U.prod P).real (Prod.map (segment hk) id ⁻¹' A)=(θ.prod P).real A at eq
  change (θ.prod P).real A≤b
  rw [←eq]
  exact finite_mixture_bound U P (fun s => E (segment hk s)) (fun s => ub _ (segment_card _ s))

local instance residualOrderSpace {n : ℕ} : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
local instance residualOrderDiscrete {n : ℕ} : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩
local instance residualSeedSpace {n : ℕ} : MeasurableSpace (Finset (Fin n)) := ⊤
local instance residualSeedDiscrete {n : ℕ} : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Both displayed residual inequalities on the original independent graph
with uniform exact-size seeds. The statement covers every feasible seed
budget and every positive population, hence also the window budget. -/
theorem original_window_residual {n : ℕ} (np : 0<n) (k : Fin (n+1)) (κ : ℝ)
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    let θ := seeds (V:=Fin n) k.val (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt)
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (Measure.pi (fun _ : Address n (Fin n) => μ))
    let η := (ν.prod (binomLaw (Fin ⌊κ*n⌋₊) μ)).real {z | z.2<z.1}
    let size (z : Finset (Fin n) × ((Fin n → ℕ) × (Address n (Fin n) → Bool))) := (closure (graph z.2.2) z.2.1 z.1).card
    (θ.prod P).real {z | ⌈κ*n⌉₊≤size z ∧ (n:ℝ)*η+(n:ℝ)^(2/3:ℝ)<(n-size z:ℕ)}≤exp (-2*(n:ℝ)^(1/3:ℝ)) ∧
    (θ.prod P).real {z | ⌈κ*n⌉₊≤size z ∧ size z<n}≤((n:ℝ)-k.val)*η := by
  intro θ P η size
  let e := (n:ℝ)^(2/3:ℝ)
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  have ep : 0<e := Real.rpow_pos_of_pos nr _
  have expo : -2*e^2/(n:ℝ)= -2*(n:ℝ)^(1/3:ℝ) := by
    dsimp only [e]
    rw [←Real.rpow_natCast ((n:ℝ)^(2/3:ℝ)) 2,←Real.rpow_mul nr.le]
    field_simp
    rw [show (2:ℝ)*2/3=1/3+1 by norm_num,Real.rpow_add_one nr.ne']
    ring
  haveI : IsProbabilityMeasure P := Measure.prod.instIsProbabilityMeasure _ _
  let G (S : Finset (Fin n)) (z : (Fin n → ℕ) × (Address n (Fin n) → Bool)) := (closure (graph z.2) z.1 S).card
  have bd (S : Finset (Fin n)) := original_residual_prices S ⌊κ*n⌋₊ ⌈κ*n⌉₊ (Nat.floor_le_ceil _) ν μ ep
  constructor
  · apply uniform_seed_event_price k P (fun S => {z | ⌈κ*n⌉₊≤G S z ∧ (n:ℝ)*η+e<(n-G S z:ℕ)})
    intro S _
    by_cases full : S.card=n
    · have all (z) : G S z=n := by
        have lo := card_le_card (closure_least (graph z.2) z.1 S).1
        have hi := (closure (graph z.2) z.1 S).card_le_univ
        simp only [Fintype.card_fin] at hi
        exact le_antisymm hi (full ▸ lo)
      have non : 0≤(n:ℝ)*η := mul_nonneg nr.le measureReal_nonneg
      have nil : {z | ⌈κ*n⌉₊≤G S z ∧ (n:ℝ)*η+e<(n-G S z:ℕ)}=∅ := by
        apply Set.eq_empty_iff_forall_not_mem.mpr
        intro z hz
        have neg := hz.2
        rw [all,Nat.sub_self,Nat.cast_zero] at neg
        linarith
      rw [nil,measureReal_empty]; positivity
    · have sc : S.card≤n := by simpa only [Fintype.card_fin] using S.card_le_univ
      have mp : 0<((n-S.card:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt (lt_of_le_of_ne sc full)
      have mn : ((n-S.card:ℕ):ℝ)≤n := by exact_mod_cast Nat.sub_le n S.card
      have price := (bd S).1
      apply (measureReal_mono ?_).trans (price.trans (exp_le_exp.mpr ?_))
      · intro z hz
        exact ⟨hz.1,(add_le_add_right (mul_le_mul_of_nonneg_right mn measureReal_nonneg) _).trans_lt hz.2⟩
      · rw [←expo]
        have cmp := div_le_div_of_nonneg_left (sq_nonneg e) mp mn
        linarith only [cmp,show -2*e^2/((n-S.card:ℕ):ℝ)= -2*(e^2/((n-S.card:ℕ):ℝ)) by ring,
          show -2*e^2/(n:ℝ)= -2*(e^2/(n:ℝ)) by ring]
  · apply uniform_seed_event_price k P (fun S => {z | ⌈κ*n⌉₊≤G S z ∧ G S z<n})
    intro S sk
    have le := Nat.le_of_lt_succ k.isLt
    simpa only [sk,Nat.cast_sub le] using (bd S).2

end GTAll.ERCenter
