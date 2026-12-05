import GTAll.FirstHitOriginalJumps
namespace GTAll.Clocks
open MeasureTheory Set Finset Filter Topology Real
open Classical

theorem actual_first_hit_sum_jump_bound {n : ℕ} (j : Fin n → ℕ) (seed : Finset (Fin n))
    (ν : Measure ℕ) [IsProbabilityMeasure ν] (weight : Fin n → ℝ) {B : ℝ} (bp : 0≤B)
    (bounded : ∀ i,i∉seed → |weight i|≤B) :
    let q := ν.real {1}
    let P := Measure.pi fun i => clockRowLaw (j i) ν
    let S := Finset.univ \ seed
    let M := fun (t : NNReal) (w : ∀ i,(Fin (j i) → ℝ) × ℕ) =>
      ∑ i∈S,weight i*(rowHitCount (j i) t (w i)-firstRowExposure (j i) q t (w i))
    ∀ᵐ w ∂P,∀ t : NNReal,∃ l : ℝ,Tendsto (fun s => M s w) (𝓝[<] t) (𝓝 l) ∧ |M t w-l|≤B := by
  intro q P S M
  filter_upwards [no_simultaneous_row_times j ν] with w distinct
  intro t
  let J i := rowHitCount (j i) t (w i)-strictHitCount (j i) t (w i)
  let left i := weight i*(strictHitCount (j i) t (w i)-firstRowExposure (j i) q t (w i))
  let prog i s := rowHitCount (j i) (s:NNReal) (w i)-firstRowExposure (j i) q s (w i)
  refine ⟨∑ i∈S,left i,?_,?_⟩
  · apply tendsto_finset_sum
    intro i _
    have count : Tendsto (fun s : NNReal => rowHitCount (j i) s (w i)) (𝓝[<] t) (𝓝 (strictHitCount (j i) t (w i))) :=
      tendsto_const_nhds.congr' ((first_hit_left_value (j i) t (w i)).1.mono fun _ h => h.symm)
    have age := (original_row_first_hit_predictable_bracket (j i) ν).2.2.2 (w i)
    exact tendsto_const_nhds.mul (count.sub (age.2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  · have eq : M t w-(∑ i∈S,left i)=∑ i∈S,weight i*J i := by
      dsimp only [M,left,J];rw [←sum_sub_distrib];apply sum_congr rfl;intro i _;ring
    rw [eq]
    by_cases some : ∃ i∈S,J i≠0
    · obtain ⟨i,ins,on⟩ := some
      have iHit := ((first_hit_left_value (j i) t (w i)).2).resolve_left on
      obtain ⟨a,atime⟩ := iHit.2
      rw [sum_eq_single i]
      · change |weight i*(rowHitCount (j i) t (w i)-strictHitCount (j i) t (w i))|≤_
        rw [iHit.1,mul_one]
        exact bounded i (mem_sdiff.mp ins).2
      · intro k _ ne
        apply mul_eq_zero_of_right (weight k)
        by_contra hit
        obtain ⟨b,btime⟩ := (((first_hit_left_value (j k) t (w k)).2).resolve_left hit).2
        exact distinct k i ne b a (btime.trans atime.symm)
      · intro bad;exact (bad ins).elim
    · rw [sum_eq_zero (fun i hi => mul_eq_zero_of_right _ (not_not.mp (fun ne => some ⟨i,hi,ne⟩))),abs_zero]
      exact bp
end GTAll.Clocks
