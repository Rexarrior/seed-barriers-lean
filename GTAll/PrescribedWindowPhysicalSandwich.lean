import GTAll.PhysicalSigns

namespace GTAll.ClockMargins
open Finset Set MeasureTheory GTAll.Clocks GTAll.ClockQueue GTAll.Pairing

/-- Exact two inclusions of eq:pw-sandwich for the original physical
prescribed-degree pairing queue, simultaneously at any nonnegative time
horizon and positive normalization. The finite degree list, seed set and
rows in H and W are the same at every time, including true extinction. -/
theorem physical_gaussian_sandwich {n k : ℕ} [Nonempty (Fin (endCount k))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (deg : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i)))
    (ν : Fin n → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)] (a : ℕ) (ha : a≤Fintype.card (Fin n))
    (ap : 0<a) (positive : ∀ i,0<deg i) :
    ∀ᵐ z ∂inputLaw deg ν a ha,∀ (g σ : ℝ),0≤g → 0<σ →
    let M := (endCount k:ℝ)
    let time := originalTime idx z.2
    let p := activePrefix (fun v => (idx v).1) z.1.2 z.1.1 k ∅ (priorityList (Tuple.sort time))
    let W (u : ℝ) := M-1-2*(ringsBy time p u:ℝ)
    let H u := ∑ i,nonseedRow deg z.1.1 u i (z.2 i,z.1.2 i)
    let F u := M*Real.exp (-2*u)
    let Y u := (F u-H u)/σ
    let err u := |W u-F u|
    let e := (sSup (err '' Icc 0 (min g (stopped idx z)))+1)/σ
    let low := sInf (Y '' Icc 0 g)
    (e<low → g<stopped idx z) ∧ (g<stopped idx z → -e≤low) := by
  filter_upwards [sample_signs deg idx ν a ha ap positive] with z sign
  intro g σ gn sp M time p W H F Y err e low
  let τ := stopped idx z
  have mp : 0≤M := Nat.cast_nonneg _
  have boundF (u : ℝ) (un : 0≤u) : 0≤F u ∧ F u≤M := by
    exact ⟨mul_nonneg mp (Real.exp_pos _).le,mul_le_of_le_one_right mp (Real.exp_le_one_iff.mpr (by linarith))⟩
  have boundH (u : ℝ) : H u ≤ ∑ i,(deg i:ℝ) := by
    apply sum_le_sum
    intro i _
    unfold nonseedRow
    split_ifs
    · exact Nat.cast_nonneg _
    · exact (inactive_range _ _ _).2
  have lowbdd : BddBelow (Y '' Icc 0 g) := by
    refine ⟨-(∑ i,(deg i:ℝ))/σ,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    apply div_le_div_of_nonneg_right _ sp.le
    linarith only [(boundF u hu.1).1,boundH u]
  have errbdd : BddAbove (err '' Icc 0 (min g τ)) := by
    refine ⟨2*M+1+2*(p.length:ℝ),?_⟩
    rintro _ ⟨u,hu,rfl⟩
    have ringLe : (ringsBy time p u:ℝ)≤p.length := by
      change (((p.filter _).length:ℕ):ℝ)≤_
      exact_mod_cast List.length_filter_le _ _
    have ringN := Nat.cast_nonneg (α:=ℝ) (ringsBy time p u)
    have L := Nat.cast_nonneg (α:=ℝ) p.length
    have f := boundF u hu.1
    change |M-1-2*(ringsBy time p u:ℝ)-F u|≤_
    exact abs_le.mpr ⟨by linarith only [ringLe,mp,f.2],by linarith only [ringN,mp,L,f.1]⟩
  have atTime (u : ℝ) (un : 0≤u) (ug : u≤g) (ut : u≤τ) :
      |W u-F u|≤sSup (err '' Icc 0 (min g τ)) :=
    le_csSup errbdd (mem_image_of_mem err (show u∈Icc 0 (min g τ) from ⟨un,le_min ug ut⟩))
  have qeq (u : ℝ) : W u-H u = sampleQueue idx z u := rfl
  constructor
  · intro success
    by_contra! dead
    have upper : low≤Y τ := csInf_le lowbdd (mem_image_of_mem Y ⟨sign.1.le,dead⟩)
    have atStop := (abs_le.mp (atTime τ sign.1.le dead le_rfl)).1
    have endQ := (qeq τ).trans sign.2.2
    have gap := (div_lt_div_iff_of_pos_right sp).mp (show
      (sSup (err '' Icc 0 (min g τ))+1)/σ < (F τ-H τ)/σ from success.trans_le upper)
    linarith only [atStop,endQ,gap]
  · intro survives
    apply le_csInf (s:=Y '' Icc 0 g) ⟨Y 0,Set.mem_image_of_mem Y (show (0:ℝ)∈Icc 0 g from ⟨le_rfl,gn⟩)⟩
    rintro _ ⟨u,hu,rfl⟩
    have prior := hu.2.trans_lt survives
    have queue : 0≤W u-H u := (sign.2.1 u hu.1 prior).trans_eq (qeq u).symm
    have wt := (abs_le.mp (atTime u hu.1 hu.2 prior.le)).2
    change -((sSup (err '' Icc 0 (min g τ))+1)/σ)≤(F u-H u)/σ
    rw [←neg_div]
    apply div_le_div_of_nonneg_right _ sp.le
    linarith only [queue,wt]

end GTAll.ClockMargins
