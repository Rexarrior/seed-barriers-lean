import Hypercube.Platform
import Hypercube.SyncTime
import Mathlib.InformationTheory.Hamming
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! Synchronous lower bounds from the squarefree polynomial labels in
`Hypercube.Rank`, with arbitrary threshold and coordinates based at an antipode. -/
namespace Hypercube.RankTime

open Polynomial Finset
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
noncomputable section

variable {d r : ℕ}

abbrev Vertex := Time.Vertex
abbrev Params (d r : ℕ) := (s : Finset (Fin d)) → (Fin (r - s.card) → ℚ)
def factor (s : Finset (Fin d)) : ℚ[X] := ∏ i ∈ s, (X - C (i.val : ℚ))
def coeffP (c : Params d r) (s : Finset (Fin d)) : ℚ[X] :=
  ((degreeLTEquiv ℚ (r - s.card)).symm (c s)).val
def term (c : Params d r) (s : Finset (Fin d)) : ℚ[X] := factor s * coeffP c s
def fieldP (c : Params d r) (s : Finset (Fin d)) : ℚ[X] := ∑ t ∈ s.powerset, term c t
def support (o x : Vertex d) := univ.filter (fun i => x i ≠ o i)
private theorem term_low (c : Params d r) (s : Finset (Fin d)) : term c s ∈ degreeLT ℚ r := by
  have h := mem_degreeLT.mp ((degreeLTEquiv ℚ (r - s.card)).symm (c s)).prop
  change (coeffP c s).degree < _ at h
  by_cases hz : coeffP c s = 0
  · simp [term, hz]
  rw [← natDegree_lt_iff_degree_lt hz] at h
  have ha : (factor s).natDegree ≤ s.card := by
    simpa only [factor, natDegree_X_sub_C, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] using (natDegree_prod_le s (fun (i : Fin d) => (X : ℚ[X]) - C (i.val : ℚ)))
  have hb : (factor s * coeffP c s).natDegree ≤ (factor s).natDegree + (coeffP c s).natDegree := natDegree_mul_le
  by_cases ht : term c s = 0
  · simp [ht]
  rw [mem_degreeLT]
  rw [← natDegree_lt_iff_degree_lt ht]
  unfold term
  omega
theorem field_low (c : Params d r) (s : Finset (Fin d)) : fieldP c s ∈ degreeLT ℚ r :=
  (degreeLT ℚ r).sum_mem fun t _ => term_low c t

-- In coordinates based at the chosen centre, each small support is itself
-- a point of the radius-(r-1) ball. Recover its coefficient by triangularity.
private theorem recover (c : Params d r) (h : ∀ s, s.card < r → fieldP c s = 0) : c = 0 := by
  classical
  funext s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.card < r
    · have he : term c s = 0 := by
        have hh := h s hs
        unfold fieldP at hh
        rw [Finset.sum_eq_single s] at hh
        · exact hh
        · intro t hts ht
          have hi := ih t (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hts, ht⟩)
          simp [term, coeffP, hi]
        · simp
      have hf : factor s ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero _)
      have hz := (mul_eq_zero.mp he).resolve_left hf
      have hh : (degreeLTEquiv ℚ (r - s.card)).symm (c s) = 0 := Subtype.ext hz
      exact (degreeLTEquiv ℚ (r - s.card)).symm.injective (by simpa using hh)
    · funext i
      have hi := i.isLt
      omega

private theorem eval_insert (c : Params d r) (s : Finset (Fin d)) (i : Fin d) (hi : i ∉ s) :
    (fieldP c (insert i s)).eval (i.val : ℚ) = (fieldP c s).eval (i.val : ℚ) := by
  rw [fieldP, sum_powerset_insert hi, eval_add, eval_finsetSum]
  suffices hh : ∀ t ∈ s.powerset, (term c (insert i t)).eval (i.val : ℚ) = 0 by
    simp [Finset.sum_eq_zero hh, fieldP, eval_finsetSum]
  intro t ht
  have hnot : i ∉ t := fun hit => hi (mem_powerset.mp ht hit)
  simp [term, factor, Finset.prod_insert hnot]

private theorem eval_erase (c : Params d r) (s : Finset (Fin d)) (i : Fin d) :
    (fieldP c s).eval (i.val : ℚ) = (fieldP c (s.erase i)).eval (i.val : ℚ) := by
  by_cases hi : i ∈ s
  · simpa [hi] using eval_insert c (s.erase i) i (Finset.notMem_erase i s)
  · simp [hi]

private theorem direction {x y : Vertex d} (h : (hypercube d).Adj x y) : DiffOne x y := by
  obtain ⟨_, hxy | hyx⟩ := h
  · exact hxy
  · obtain ⟨i, hi, hj⟩ := hyx
    exact ⟨i, Ne.symm hi, fun j hj' => (hj j hj').symm⟩

theorem propagate (o : Vertex d) (c : Params d r) {x : Vertex d} {A : Set (Vertex d)}
    (ha : ∀ y ∈ A, fieldP c (support o y) = 0)
    (hx : r ≤ ((hypercube d).neighborSet x ∩ A).ncard) : fieldP c (support o x) = 0 := by
  classical
  let N := (hypercube d).neighborSet x ∩ A
  have spec (y : N) := direction y.property.1
  let dir (y : N) : Fin d := (spec y).choose
  have hd (y : N) : x (dir y) ≠ y.val (dir y) ∧ ∀ j, j ≠ dir y → x j = y.val j :=
    (spec y).choose_spec
  have inj : Function.Injective dir := by
    intro a b hab
    apply Subtype.ext
    funext j
    by_cases hj : j = dir a
    · have h1 := (hd a).1
      have h2 := (hd b).1
      rw [← hab] at h2
      subst j
      have hb (u v w : Bool) (hv : u ≠ v) (hw : u ≠ w) : v = w := by
        cases u <;> cases v <;> cases w <;> simp_all
      exact hb _ _ _ h1 h2
    · exact ((hd a).2 j hj).symm.trans ((hd b).2 j (hab ▸ hj))
  by_contra hn
  apply hn
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun y : N => ((dir y).val : ℚ))
  · intro a b h
    apply inj
    apply Fin.ext
    change ((dir a).val : ℚ) = ((dir b).val : ℚ) at h
    exact_mod_cast h
  · intro y
    have he : (support o x).erase (dir y) = (support o y.val).erase (dir y) := by
      ext j
      by_cases hj : j = dir y
      · simp [hj]
      · simp [support, hj, (hd y).2 j hj]
    rw [eval_erase c (support o x) (dir y), he, ← eval_erase, ha y.val y.property.2, eval_zero]
  · have hl := (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp (field_low c (support o x)))
    apply hl.trans_le
    simpa only [N, Set.fintypeCard_eq_ncard] using hx
def sample (r : ℕ) (o : Vertex d) (A : Set (Vertex d)) : Params d r →ₗ[ℚ] (A → Fin r → ℚ) where
  toFun c x := degreeLTEquiv ℚ r ⟨_, field_low c (support o x.val)⟩
  map_add' c b := by
    funext x
    change degreeLTEquiv ℚ r _ = degreeLTEquiv ℚ r _ + degreeLTEquiv ℚ r _
    rw [← map_add]; congr 1; apply Subtype.ext
    simp [fieldP, term, coeffP, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' k c := by
    funext x
    change degreeLTEquiv ℚ r _ = k • degreeLTEquiv ℚ r _
    rw [← map_smul]; congr 1; apply Subtype.ext
    simp [fieldP, term, coeffP, Pi.smul_apply, Finset.smul_sum]

/-- Dimension of the space of squarefree polynomial labels at threshold `r`. -/
def D (d r : ℕ) : ℕ := ∑ j ∈ range r, (r - j) * d.choose j

private theorem parameter_count (d r : ℕ) :
    (∑ s : Finset (Fin d), (r - s.card)) = D d r := by
  classical
  have hh := Finset.sum_powerset_apply_card (fun m => r - m) (x := (univ : Finset (Fin d)))
  simp only [powerset_univ, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at hh
  rw [hh]
  simp only [D, mul_comm (r - _)]
  rcases le_total (d + 1) r with h | h
  · apply Finset.sum_subset (Finset.range_mono h)
    intro j _ hj
    have hj' : d < j := by simp only [mem_range] at hj; omega
    simp [Nat.choose_eq_zero_of_lt hj']
  · symm
    apply Finset.sum_subset (Finset.range_mono h)
    intro j _ hj
    have hj' : r ≤ j := by simpa using hj
    simp [Nat.sub_eq_zero_of_le hj']

private theorem nonzero_label (o : Vertex d) (A : Set (Vertex d)) (h : r * A.ncard < D d r) :
    ∃ c : Params d r, c ≠ 0 ∧ ∀ x ∈ A, fieldP c (support o x) = 0 := by
  classical
  have hinj : ¬ Function.Injective (sample r o A) := by
    intro hsample
    have hdim := LinearMap.finrank_le_finrank_of_injective hsample
    change Module.finrank ℚ ((s : Finset (Fin d)) → Fin (r - s.card) → ℚ) ≤
      Module.finrank ℚ (A → Fin r → ℚ) at hdim
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype] at hdim
    have hle : (∑ s : Finset (Fin d), (r - s.card)) ≤ r * A.ncard := by
      simpa only [Module.finrank_pi, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Nat.cast_id, Set.fintypeCard_eq_ncard, Nat.mul_comm] using hdim
    exact h.not_ge ((parameter_count d r) ▸ hle)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hinj
  push Not at hinj
  obtain ⟨c, hc, hne⟩ := hinj
  refine ⟨c, hne, ?_⟩
  intro x hx
  have hh := congrFun (LinearMap.mem_ker.mp hc) (⟨x, hx⟩ : A)
  change degreeLTEquiv ℚ r ⟨_, field_low c (support o x)⟩ = 0 at hh
  exact congrArg Subtype.val ((degreeLTEquiv ℚ r).map_eq_zero_iff.mp hh)

private theorem exists_small_nonzero (o : Vertex d) {c : Params d r} (hc : c ≠ 0) :
    ∃ x : Vertex d, (support o x).card < r ∧ fieldP c (support o x) ≠ 0 := by
  classical
  by_contra! h
  apply hc
  apply recover
  intro s hs
  let x : Vertex d := fun i => if i ∈ s then !(o i) else o i
  have he : support o x = s := by
    ext i
    by_cases hi : i ∈ s <;> simp [support, x, hi]
  simpa only [he] using h x (by simpa only [he] using hs)

/-- The full set of seed labels determines the parameter vector when the seeds percolate. -/
theorem sample_injective (o : Vertex d) {A : Set (Vertex d)}
    (hA : Percolates (hypercube d) r A) : Function.Injective (sample r o A) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro c hc
  change sample r o A c = 0 at hc
  have hz : ∀ n, ∀ x ∈ infectIter (hypercube d) r A n, fieldP c (support o x) = 0 := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hh := congrFun hc (⟨x, hx⟩ : A)
      change degreeLTEquiv ℚ r ⟨_, field_low c (support o x)⟩ = 0 at hh
      exact congrArg Subtype.val ((degreeLTEquiv ℚ r).map_eq_zero_iff.mp hh)
    | succ n ih =>
      intro x hx
      rcases hx with old | new
      · exact ih x old
      · exact propagate o c ih new
  by_contra hne
  obtain ⟨x, _, hnonzero⟩ := exists_small_nonzero o hne
  obtain ⟨n, hn⟩ := hA x
  exact hnonzero (hz n x hn)

/-- The parameter rank is the sum of the free coefficients over all squarefree supports. -/
theorem finrank_params (d r : ℕ) : Module.finrank ℚ (Params d r) = D d r := by
  classical
  rw [Module.finrank_pi_fintype]
  simpa only [Module.finrank_pi, Fintype.card_fin] using parameter_count d r

private theorem antipode_card (a x : Vertex d) :
    (support (fun i => !(a i)) x).card + hammingDist a x = d := by
  classical
  have he : support (fun i => !(a i)) x = univ.filter (fun i => ¬ a i ≠ x i) := by
    ext i
    simp [support, eq_comm]
  rw [he, hammingDist, Nat.add_comm, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

private theorem hammingDist_adj {x y : Vertex d} (h : (hypercube d).Adj x y) :
    hammingDist x y = 1 := by
  obtain ⟨i, hi, he⟩ := direction h
  have hs : univ.filter (fun j => x j ≠ y j) = {i} := by
    ext j
    by_cases hj : j = i
    · simpa [hj] using hi
    · simp [hj, he j hj]
  simp [hammingDist, hs]

theorem hammingDist_le_length {x y : Vertex d} (w : (hypercube d).Walk x y) :
    hammingDist x y ≤ w.length := by
  induction w with
  | nil => simp
  | @cons u v w huv p ih =>
    have h := hammingDist_triangle u v w
    rw [hammingDist_adj huv] at h
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- The first synchronous round in which `x` is infected. -/
def firstRound {A : Set (Vertex d)} (hA : Percolates (hypercube d) r A) (x : Vertex d) : ℕ := by
  classical
  exact Nat.find (hA x)

theorem firstRound_mem {A : Set (Vertex d)} (hA : Percolates (hypercube d) r A)
    (x : Vertex d) : x ∈ infectIter (hypercube d) r A (firstRound hA x) := by
  classical
  exact Nat.find_spec (hA x)

theorem firstRound_le {A : Set (Vertex d)} (hA : Percolates (hypercube d) r A)
    {x : Vertex d} {n : ℕ} (hx : x ∈ infectIter (hypercube d) r A n) :
    firstRound hA x ≤ n := by
  classical
  exact Nat.find_min' (hA x) hx

private theorem causal_walk (o : Vertex d) {c : Params d r} {A : Set (Vertex d)}
    (hA : Percolates (hypercube d) r A) (a : Vertex d)
    (hzero : ∀ y ∈ A \ {a}, fieldP c (support o y) = 0)
    (x : Vertex d) (hnz : fieldP c (support o x) ≠ 0) :
    ∃ w : (hypercube d).Walk a x,
      w.support.IsChain (fun u v => firstRound hA u < firstRound hA v) ∧
      w.length ≤ firstRound hA x := by
  classical
  generalize he : firstRound hA x = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    have hx : x ∈ infectIter (hypercube d) r A n := he ▸ firstRound_mem hA x
    cases n with
    | zero =>
      have hxa : x = a := by
        by_contra hne
        exact hnz (hzero x ⟨hx, hne⟩)
      subst x
      exact ⟨.nil, List.isChain_singleton _, by simp⟩
    | succ n =>
      have hnew : r ≤ ((hypercube d).neighborSet x ∩ infectIter (hypercube d) r A n).ncard := by
        rcases hx with hold | hnew
        · have := firstRound_le hA hold
          omega
        · exact hnew
      have hy : ∃ y ∈ (hypercube d).neighborSet x ∩ infectIter (hypercube d) r A n,
          fieldP c (support o y) ≠ 0 := by
        by_contra! hy
        exact hnz (propagate o c hy (by simpa [← Set.inter_assoc] using hnew))
      obtain ⟨y, ⟨hxy, hy⟩, hyz⟩ := hy
      have hyt : firstRound hA y < n + 1 := Nat.lt_succ_of_le (firstRound_le hA hy)
      obtain ⟨w, hw, hlen⟩ := ih (firstRound hA y) hyt y hyz rfl
      refine ⟨w.concat hxy.symm, ?_, ?_⟩
      · rw [SimpleGraph.Walk.support_concat]
        apply hw.append (List.isChain_singleton x)
        intro u hu v hv
        have hu' : y = u := by simpa [List.getLast?_eq_some_getLast w.support_ne_nil] using hu
        have hv' : x = v := by simpa using hv
        simpa [← hu', ← hv', he] using hyt
      · rw [SimpleGraph.Walk.length_concat]
        omega

/-- Under the strict rank condition, each seed starts a causal path to a vertex
at distance at least `d - r + 1`. Every edge of the path strictly increases the
actual first infection round. The path length is bounded by the endpoint's round. -/
theorem rank_propagation (_hr : 1 ≤ r) (hrd : r ≤ d) {A : Set (Vertex d)}
    (hA : Percolates (hypercube d) r A) (hD : r * (A.ncard - 1) < D d r)
    {a : Vertex d} (ha : a ∈ A) :
    ∃ (x : Vertex d) (w : (hypercube d).Walk a x),
      d - r + 1 ≤ Time.dist a x ∧ w.IsPath ∧
      w.support.IsChain (fun u v => firstRound hA u < firstRound hA v) ∧
      Time.dist a x ≤ w.length ∧ w.length ≤ firstRound hA x := by
  let o : Vertex d := fun i => !(a i)
  obtain ⟨c, hc, hz⟩ := nonzero_label o (A \ {a}) (by simpa [Set.ncard_sdiff_singleton_of_mem ha] using hD)
  obtain ⟨x, hsmall, hx⟩ := exists_small_nonzero o hc
  obtain ⟨w, hw, hlen⟩ := causal_walk o hA a hz x hx
  have hcard := antipode_card a x
  change (support o x).card + Time.dist a x = d at hcard
  have : Trans (fun u v => firstRound hA u < firstRound hA v)
      (fun u v => firstRound hA u < firstRound hA v)
      (fun u v => firstRound hA u < firstRound hA v) := ⟨Nat.lt_trans⟩
  have hp := List.isChain_iff_pairwise.mp hw
  have hpath : w.IsPath :=
    (w.isPath_def).mpr (hp.imp (fun h e => (ne_of_lt h) (congrArg (firstRound hA) e)))
  exact ⟨x, w, by omega, hpath, hw, hammingDist_le_length w, hlen⟩

/-- Every round at which the whole cube is infected satisfies the rank time bound. -/
theorem rank_round_lower (hr : 1 ≤ r) (hrd : r ≤ d) {A : Set (Vertex d)} {n : ℕ}
    (hfull : infectIter (hypercube d) r A n = Set.univ)
    (hD : r * (A.ncard - 1) < D d r) :
    d - r + 1 ≤ n := by
  classical
  have hA : Percolates (hypercube d) r A := fun x => ⟨n, by simp [hfull]⟩
  have hne : A.Nonempty := by
    by_contra h
    have he := Set.not_nonempty_iff_eq_empty.mp h
    have empty_iter (j : ℕ) : infectIter (hypercube d) r A j = ∅ := by
      induction j with
      | zero => exact he
      | succ j ih =>
        change infectStep (hypercube d) r (infectIter (hypercube d) r A j) = ∅
        rw [ih]
        have hr₀ : ¬ r ≤ 0 := by omega
        simp [infectStep, hr₀]
    have hx := Set.mem_univ (fun _ : Fin d => false)
    rw [← hfull, empty_iter] at hx
    exact hx
  obtain ⟨a, ha⟩ := hne
  obtain ⟨x, w, hd, _, _, hlen, htime⟩ := rank_propagation hr hrd hA hD ha
  exact hd.trans (hlen.trans (htime.trans (firstRound_le hA (by simp [hfull]))))

private theorem six_D_four (d : ℕ) :
    6 * D d 4 = d * (d ^ 2 + 3 * d + 14) + 24 := by
  have hD (n : ℕ) : D n 4 = 4 + 3 * n + 2 * n.choose 2 + n.choose 3 := by
    simp [D, Finset.sum_range_succ]
  simp only [hD]
  have h2 (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.choose_succ_succ]; simp; nlinarith
  induction d with
  | zero => decide
  | succ d ih =>
    simp only [show (3 : ℕ) = 2 + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith [h2 d]

/-- At the minimum four-neighbour seed budget in dimension at least six,
every completion requires at least `d - 3` rounds. -/
theorem time_lower_of_minimum {d : ℕ} (hd : 6 ≤ d) {A : Set (Vertex d)}
    (hcard : A.ncard = m (hypercube d) 4) :
    ((d - 3 : ℕ) : WithTop ℕ) ≤ Time.time A := by
  have hD : 4 * (A.ncard - 1) < D d 4 := by
    rw [hcard, platform_statement d (by omega) (by omega)]
    have he := six_D_four d
    omega
  apply le_iInf
  intro n
  apply le_iInf
  intro hn
  have h := rank_round_lower (r := 4) (by decide) (by omega) hn hD
  exact_mod_cast (show d - 3 ≤ n by omega)

/-- The fastest process among minimum-cardinality four-neighbour seed sets
takes at least `d - 3` synchronous rounds for every `d ≥ 6`. -/
theorem t_lower {d : ℕ} (hd : 6 ≤ d) :
    ((d - 3 : ℕ) : WithTop ℕ) ≤ Time.t d := by
  apply le_iInf
  intro A
  apply le_iInf
  exact time_lower_of_minimum hd

end
end Hypercube.RankTime
