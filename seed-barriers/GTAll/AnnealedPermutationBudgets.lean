import GTAll.AnnealedIntermediateProbability
import GTAll.PermutedSeeds

namespace GTAll.ERCenter
open Finset MeasureTheory GTAll.Marks GTAll.Clocks GTAll.SeedCoupling Filter Real
open Classical

noncomputable def prefixTemplate {n : ℕ} (k : Fin (n+1)) : Finset (Fin n) :=
  (univ : Finset (Fin k.val)).map (Fin.castLEEmb (Nat.le_of_lt_succ k.isLt))

theorem prefix_template_card {n : ℕ} (k : Fin (n+1)) : (prefixTemplate k).card=k := by simp [prefixTemplate]

/-- The prefix of a single independently sampled uniform permutation has
the manuscript's exact-size seed measure at each deterministic budget. -/
theorem original_prefix_seed_law {n : ℕ} (k : Fin (n+1))
    [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))] :
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure.map (imageSet (prefixTemplate k))=
      seeds (V:=Fin n) k (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ k.isLt) := by
  simpa only [prefix_template_card] using uniform_image (prefixTemplate k)

/-- Joint failure probability for all n+1 budgets on a single original
graph and one independent ordering. The interval includes the exact
left endpoint M₀. Any subsequent environment-dependent budget is covered
by this union on the same graph and the same ordering. -/
theorem original_all_prefixes_late_band (c q₀ L₀ κ : ℝ) (cp : 0<c) (qp : 0<q₀) (κp : 0<κ)
    (kq : κ<q₀) (large : 1+16*c/q₀<L₀/2) :
    ∃ b>0,∀ᶠ d : ℝ in atTop,∀ (n : ℕ),d^5≤n →
    ∀ (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ],
    ν.real {0}=0 → ν.real {1}=(1-c/d)/d → q₀≤ν.real {2} → μ.real {true}=d/n →
    ∀ [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))],
    let U := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure
    let T := Measure.pi (fun _ : Fin n => ν)
    let P := Measure.pi (fun _ : Address n (Fin n) => μ)
    let size (perm : Equiv.Perm (Fin n)) (z : (Fin n → ℕ) × (Address n (Fin n) → Bool)) (k : Fin (n+1)) :=
      (closure (graph z.2) z.1 (imageSet (prefixTemplate k) perm)).card
    (U.prod (T.prod P)).real {w | ∃ k,⌊L₀*n/d^3⌋₊≤size w.1 w.2 k ∧ size w.1 w.2 k<⌈κ*n⌉₊}
      ≤2*((n:ℝ)+1)^2*exp (-(b*n/d^5)) := by
  obtain ⟨b,bp,bound⟩ := uniform_original_late_band c q₀ L₀ κ cp qp κp kq large
  refine ⟨b,bp,?_⟩
  filter_upwards [bound] with d valid
  intro n n5 ν μ _ _ zero one two rate _ _ U T P size
  let F := fun (perm : Equiv.Perm (Fin n)) (k : Fin (n+1)) =>
    {z : (Fin n → ℕ) × (Address n (Fin n) → Bool) | ⌊L₀*n/d^3⌋₊≤size perm z k ∧ size perm z k<⌈κ*n⌉₊}
  have proj : MeasurePreserving Prod.fst (innovationLaw n (Fin n) μ) P :=
    ⟨measurable_fst,by simp [innovationLaw,P,Measure.map_fst_prod]⟩
  have law := (MeasurePreserving.id T).prod proj
  have fixed (perm) (k : Fin (n+1)) : (T.prod P).real (F perm k)≤2*((n:ℝ)+1)*exp (-(b*n/d^5)) := by
    let S := imageSet (prefixTemplate k) perm
    rw [←show (T.prod (innovationLaw n (Fin n) μ)).real (Prod.map id Prod.fst ⁻¹' F perm k)=(T.prod P).real (F perm k) from
      congrArg ENNReal.toReal (law.measure_preimage (F perm k).to_countable.measurableSet.nullMeasurableSet)]
    apply (measureReal_mono _).trans (valid n n5 ν μ zero one two rate S)
    intro z hz
    exact closure_from_floor_requires_zero S z _ _ hz.1 hz.2
  apply finite_mixture_bound U (T.prod P) (fun perm => {z | ∃ k,z∈F perm k})
  intro perm
  rw [show {z | ∃ k,z∈F perm k}=⋃ k∈(univ : Finset (Fin (n+1))),F perm k by ext z; simp]
  apply (measureReal_biUnion_finset_le univ (F perm)).trans
  apply (sum_le_sum (s:=univ) (fun k _ => fixed perm k)).trans_eq
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
  ring

end GTAll.ERCenter
