import Hypercube.TraceCone
import Hypercube.TraceOperator
import Hypercube.SixTime
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! At equality in the rank bound, conjugating the antipodal shift into the
seed basis identifies a diagonal entry with the response to a single seed. -/

namespace Hypercube.TraceTime

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open RankTime
open Polynomial

noncomputable section

private theorem seed_finrank {d : ℕ} (r : ℕ) (A : Set (Vertex d)) :
    Module.finrank ℚ (A → Fin r → ℚ) = r * A.ncard := by
  classical
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id, Set.fintypeCard_eq_ncard, Nat.mul_comm]

private def seedEquiv {d r : ℕ} {A : Set (Vertex d)}
    (hA : Percolates (hypercube d) r A) (hD : r * A.ncard = D d r) :
    Params d r ≃ₗ[ℚ] (A → Fin r → ℚ) :=
  (sample r (fun _ => false) A).linearEquivOfInjective (sample_injective (fun _ => false) hA)
    (by rw [finrank_params, seed_finrank, hD])

/-- If the antipodal shift has nonzero trace, one single-seed input produces
a nonzero label at the antipode of its seed. The parameter vector vanishes on
every other seed. -/
theorem antipodal_self_response {d r : ℕ} {A : Set (Vertex d)}
    (hA : Percolates (hypercube d) r A) (hD : r * A.ncard = D d r)
    (U : Params d r →ₗ[ℚ] Params d r)
    (hU : ∀ c (x : Vertex d), fieldP (U c) (support (fun _ => false) x) =
      fieldP c (support (fun _ => false) (fun i => !(x i))))
    (htrace : LinearMap.trace ℚ (Params d r) U ≠ 0) :
    ∃ (a : A) (c : Params d r),
      (∀ y ∈ A, y ≠ a.val → fieldP c (support (fun _ => false) y) = 0) ∧
      fieldP c (support (fun _ => false) (fun i => !(a.val i))) ≠ 0 := by
  classical
  let I := Σ _ : A, Fin r
  let curry : (I → ℚ) ≃ₗ[ℚ] (A → Fin r → ℚ) :=
    LinearEquiv.piCurry ℚ (fun _ _ => ℚ)
  let e : Params d r ≃ₗ[ℚ] (I → ℚ) := (seedEquiv hA hD).trans curry.symm
  let b := Pi.basisFun ℚ I
  let f := e.conj U
  have he (c : Params d r) (i : I) : e c i = sample r (fun _ => false) A c i.1 i.2 := rfl
  have htrace' : LinearMap.trace ℚ (I → ℚ) f ≠ 0 := by
    simpa only [f, LinearMap.trace_conj'] using htrace
  rw [LinearMap.trace_eq_matrix_trace ℚ b, Matrix.trace] at htrace'
  have hex : ∃ i : I, f (b i) i ≠ 0 := by
    by_contra! hz
    apply htrace'
    exact Finset.sum_eq_zero fun i _ => by
      simpa only [Matrix.diag_apply, LinearMap.toMatrix_apply, b, Pi.basisFun_repr] using hz i
  obtain ⟨i, hi⟩ := hex
  let c := e.symm (b i)
  have hc : e c = b i := e.apply_symm_apply _
  refine ⟨i.1, c, ?_, ?_⟩
  · intro y hy hne
    have hz : sample r (fun _ => false) A c ⟨y, hy⟩ = 0 := by
      funext j
      let k : I := ⟨⟨y, hy⟩, j⟩
      have hik : i ≠ k := fun h => hne (congrArg (fun p : I => p.1.val) h).symm
      change sample r (fun _ => false) A c k.1 k.2 = 0
      simpa only [he, b, Pi.basisFun_apply, Pi.single_eq_of_ne' hik] using congrFun hc k
    change degreeLTEquiv ℚ r ⟨_, field_low c (support (fun _ => false) y)⟩ = 0 at hz
    exact congrArg Subtype.val ((degreeLTEquiv ℚ r).map_eq_zero_iff.mp hz)
  · intro hz
    apply hi
    have hz' : fieldP (U c) (support (fun _ => false) i.1.val) = 0 :=
      (hU c i.1.val).trans hz
    change (e.conj U) (b i) i = 0
    rw [LinearEquiv.conj_apply_apply, he]
    change degreeLTEquiv ℚ r ⟨_, field_low (U c) (support (fun _ => false) i.1.val)⟩ i.2 = 0
    have heq : (⟨_, field_low (U c) (support (fun _ => false) i.1.val)⟩ : degreeLT ℚ r) = 0 :=
      Subtype.ext hz'
    simp [heq]

/-- From some seed a path to its antipode follows any prescribed selection
of at least `r` adjacent earlier parents at each nonseed. -/
theorem antipodal_walk_of_parents {d r : ℕ} {A : Set (Vertex d)}
    (hA : Percolates (hypercube d) r A) (hD : r * A.ncard = D d r)
    (htrace : LinearMap.trace ℚ (Params d r) (antipodalOperator d r) ≠ 0)
    (parents : Vertex d → Set (Vertex d))
    (hParents : ∀ y ∉ A, r ≤ (parents y).ncard ∧
      ∀ z ∈ parents y, (hypercube d).Adj z y ∧ firstRound hA z < firstRound hA y) :
    ∃ (a : A) (w : (hypercube d).Walk a.val (fun i => !(a.val i))),
      w.support.IsChain (fun u v => u ∈ parents v ∧ firstRound hA u < firstRound hA v) := by
  classical
  obtain ⟨a, c, hSeed, hx⟩ :=
    antipodal_self_response hA hD (antipodalOperator d r) fieldP_antipodalOperator htrace
  let nonzero (y : Vertex d) : Prop := fieldP c (support (fun _ => false) y) ≠ 0
  have hStart (y : Vertex d) (hy : y ∈ A) (hn : nonzero y) : y = a.val := by
    by_contra h
    exact hn (hSeed y hy h)
  have hStep (y : Vertex d) (hy : y ∉ A) (hn : nonzero y) :
      ∃ z, nonzero z ∧ z ∈ parents y ∧
        (hypercube d).Adj z y ∧ firstRound hA z < firstRound hA y := by
    obtain ⟨hCount, hEarly⟩ := hParents y hy
    by_contra h
    have hz : ∀ z ∈ parents y, fieldP c (support (fun _ => false) z) = 0 := by
      intro z hz
      by_contra hnonzero
      exact h ⟨z, hnonzero, hz, hEarly z hz⟩
    have hsub : parents y ⊆ (hypercube d).neighborSet y ∩ parents y :=
      fun z hz => ⟨(hEarly z hz).1.symm, hz⟩
    exact hn (propagate (fun _ => false) c hz (hCount.trans (Set.ncard_le_ncard hsub)))
  obtain ⟨w, hw, _⟩ := cone_walk hA hStart hStep hx
  exact ⟨a, w, hw⟩

/-- If the seed budget attains the rank bound and the antipodal trace is
nonzero, every completion takes at least the diameter of the cube. -/
theorem diameter_le_completion {d r n : ℕ} {A : Set (Vertex d)}
    (hD : r * A.ncard = D d r)
    (htrace : LinearMap.trace ℚ (Params d r) (antipodalOperator d r) ≠ 0)
    (hFull : infectIter (hypercube d) r A n = Set.univ) : d ≤ n := by
  have hA : Percolates (hypercube d) r A := fun x => ⟨n, hFull ▸ Set.mem_univ x⟩
  obtain ⟨a, c, hSeed, hx⟩ :=
    antipodal_self_response hA hD (antipodalOperator d r) fieldP_antipodalOperator htrace
  exact localized_field_antipode_le_completion hA hFull hSeed hx

end

end Hypercube.TraceTime

namespace Hypercube.Time

open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
open RankTime

theorem six_deadline_five_excluded : SixDeadlineFiveExcluded := by
  intro A hcard hFull
  have hD : 4 * A.ncard = D 6 4 := by rw [hcard]; decide
  have htrace : LinearMap.trace ℚ (Params 6 4) (antipodalOperator 6 4) ≠ 0 := by
    rw [trace_antipodalOperator_six]
    decide
  have hn := TraceTime.diameter_le_completion hD htrace hFull
  omega

/-- The unrestricted optimum at the minimum seed budget in dimension six. -/
theorem six_t_eq_six : t 6 = 6 := six_t_eq_six_of_deadline six_deadline_five_excluded

/-- Every prescribed ball of radius at least four attains the six-round optimum. -/
theorem six_tR_eq_six (o : Vertex 6) {R : ℕ} (hR : 4 ≤ R) : tR 6 R o = 6 :=
  six_tR_eq_six_of_deadline six_deadline_five_excluded o hR

/-- Every four-neighbour percolator of size 78 in dimension eleven takes
at least eleven rounds to infect the cube. -/
theorem eleven_time_lower {A : Set (Vertex 11)} (hcard : A.ncard = 78) : 11 ≤ time A := by
  have hD : 4 * A.ncard = D 11 4 := by rw [hcard]; decide
  have htrace : LinearMap.trace ℚ (Params 11 4) (antipodalOperator 11 4) ≠ 0 := by
    rw [trace_antipodalOperator_eleven]
    decide
  refine le_iInf fun n => le_iInf fun hFull => ?_
  exact_mod_cast TraceTime.diameter_le_completion hD htrace hFull

/-- The diameter lower bound at the minimum seed budget in dimension eleven. -/
theorem eleven_t_lower : 11 ≤ t 11 := by
  have hmin : m (hypercube 11) 4 = 78 := by
    rw [platform_statement 11 (by decide) (by decide)]
    decide
  exact le_iInf fun A => le_iInf fun hcard => eleven_time_lower (hcard.trans hmin)

theorem eleven_tR_lower (R : ℕ) (o : Vertex 11) : 11 ≤ tR 11 R o :=
  eleven_t_lower.trans (t_le_tR 11 R o)

end Hypercube.Time
