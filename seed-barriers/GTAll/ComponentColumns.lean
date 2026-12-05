import GTAll.WeightedEntryTimes
import GTAll.ClockMean
import GTAll.CubeProbability

namespace GTAll.Quenched
open MeasureTheory ProbabilityTheory Finset GTAll.Path GTAll.Revealment
open Classical

/-- The first completed column with a relevant true cell. Columns are
    numbered starting at one, and H+1 represents the no-hit outcome. -/
noncomputable def columnTime (H z : ℕ) (x : Bits (Fin H × Fin z)) :=
  ((insert (H+1) ((univ.filter fun i : Fin H => ∃ j,x (i,j)=true).image fun i => i.val+1))).min'
    (insert_nonempty _ _)

theorem time_has_cell (H z : ℕ) (x : Bits (Fin H × Fin z)) (h : columnTime H z x ≤ H) :
    ∃ i : Fin H,∃ j : Fin z, x (i,j)=true ∧ i.val+1=columnTime H z x := by
  have mem := min'_mem (insert (H+1) ((univ.filter fun i : Fin H => ∃ j,x (i,j)=true).image fun i => i.val+1))
    (insert_nonempty _ _)
  change columnTime H z x ∈ _ at mem
  rcases mem_insert.mp mem with last | real
  · omega
  · obtain ⟨i,hn,eq⟩ := mem_image.mp real
    obtain ⟨j,yes⟩ := (mem_filter.mp hn).2
    exact ⟨i,j,yes,eq⟩

theorem interval_hit_probability (H z u v : ℕ) (room : u+v≤H) {p : ℝ} (hp : 0<p) (h1 : p<1) :
    let ν := cube (fun _ : Fin H × Fin z => p) (fun _ => ⟨hp,h1⟩)
    ν.real {x | u<columnTime H z x ∧ columnTime H z x≤u+v} ≤ p*v*z := by
  let ν := cube (fun _ : Fin H × Fin z => p) (fun _ => ⟨hp,h1⟩)
  let cell (j : Fin v × Fin z) : Fin H × Fin z := (⟨u+j.1.val,by have := j.1.isLt; omega⟩,j.2)
  let yes (j : Fin v × Fin z) := {x : Bits (Fin H × Fin z) | x (cell j)=true}
  have sub : {x | u<columnTime H z x ∧ columnTime H z x≤u+v} ⊆ ⋃ j,yes j := by
    rintro x ⟨lo,hi⟩
    obtain ⟨i,j,on,eq⟩ := time_has_cell H z x (hi.trans room)
    let a : Fin v := ⟨i.val-u,by omega⟩
    have id : cell (a,j)=(i,j) := Prod.ext (Fin.ext (by dsimp [cell,a]; omega)) rfl
    exact Set.mem_iUnion.mpr ⟨(a,j),by simpa [yes,id] using on⟩
  have prob (j : Fin v × Fin z) : ν.real (yes j)=p := by
    have push := GTAll.Clocks.coordinate_law (fun _ : Fin H × Fin z => coin p h1.le) (cell j)
    change (Measure.pi (fun _ : Fin H × Fin z => coin p h1.le)).real ((Function.eval (cell j)) ⁻¹' {true})=_
    rw [←map_measureReal_apply push.measurable (measurableSet_singleton true),push.map_eq,coin_atom _ hp.le h1.le]
    rfl
  have upper := (measureReal_mono (μ:=ν) sub).trans (measureReal_iUnion_fintype_le (μ:=ν) yes)
  simpa [prob,Fintype.card_prod,mul_assoc,mul_comm,mul_left_comm] using upper

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The actual weighted component counts on a completed independent U
    array, including an arbitrary realized set of seeded components and
    any interval through the available ranks. -/
theorem column_modulus (H : ℕ) (z : C → ℕ) (seeded : Finset C) (u v : ℕ) (room : u+v≤H)
    {p : ℝ} (hp : 0<p) (h1 : p<1) :
    let ν (c : C) := cube (fun _ : Fin H × Fin (z c) => p) (fun _ => ⟨hp,h1⟩)
    let P := Measure.pi ν
    let F (x : ∀ c,Bits (Fin H × Fin (z c))) (h : ℕ) := ∑ c,if c∈seeded ∨ columnTime H (z c) (x c)≤h then (z c:ℝ) else 0
    let Z x h := F x h-∫ y,F y h ∂P
    (∫ x,(running (fun j => Z x (u+j)-Z x u) v)^2 ∂P) ≤ 16*p*v*∑ c : C,(z c:ℝ)^3 := by
  let ν (c : C) := cube (fun _ : Fin H × Fin (z c) => p) (fun _ => ⟨hp,h1⟩)
  let P := Measure.pi ν
  let T (c : C) (x : ∀ c,Bits (Fin H × Fin (z c))) := columnTime H (z c) (x c)
  let Z (c : C) : ℝ := if c∈seeded then 0 else z c
  let row (x : ∀ c,Bits (Fin H × Fin (z c))) (h : ℕ) (c : C) : ℝ :=
    if c∈seeded ∨ T c x≤h then z c else 0
  let inc (h : ℕ) (x : ∀ c,Bits (Fin H × Fin (z c))) := ∑ c,if u<T c x ∧ T c x≤u+h then Z c else 0
  have mp (c) := GTAll.Clocks.coordinate_law ν c
  have coords : iIndepFun (fun c => Function.eval c) P := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun c => (mp c).aemeasurable)).mpr
    simp only [fun c => (mp c).map_eq]; exact Measure.map_id
  have tm c : Measurable (T c) := (measurable_of_countable (columnTime H (z c))).comp (mp c).measurable
  have ind : iIndepFun T P := coords.comp (fun c => columnTime H (z c)) (fun _ => measurable_of_countable _)
  have bound := entry_modulus T tm ind Z (fun c => by dsimp [Z]; split <;> positivity) u v
  have eq (x) (h : ℕ) : (∑ c,row x (u+h) c)-(∑ c,row x u c)=inc h x := by
    rw [←sum_sub_distrib]; apply sum_congr rfl; intro c _
    by_cases s : c∈seeded
    · simp [row,s,Z]
    · by_cases past : T c x≤u
      · have later : T c x≤u+h := by omega
        simp [row,s,Z,past,later,not_lt.mpr past]
      · by_cases later : T c x≤u+h <;> simp [row,s,Z,past,later,lt_of_not_ge past]
  have centered (x) (h : ℕ) :
      ((∑ c,row x (u+h) c)-∫ y,∑ c,row y (u+h) c ∂P)-((∑ c,row x u c)-∫ y,∑ c,row y u c ∂P)=
      inc h x-∫ y,inc h y ∂P := by
    simp_rw [←eq]
    rw [integral_sub Integrable.of_finite Integrable.of_finite]; ring
  change (∫ x,(running (fun h => ((∑ c,row x (u+h) c)-∫ y,∑ c,row y (u+h) c ∂P)-
    ((∑ c,row x u c)-∫ y,∑ c,row y u c ∂P)) v)^2 ∂P) ≤ _
  simp_rw [centered]
  apply bound.trans
  rw [show 16*p*(v:ℝ)*(∑ c : C,(z c:ℝ)^3) = 16*∑ c : C,(p*v)*(z c:ℝ)^3 by rw [mul_sum,mul_sum]; ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum; intro c _
  have h := interval_hit_probability H (z c) u v room hp h1
  have proj : P.real {x | u<T c x ∧ T c x≤u+v}= (ν c).real {y | u<columnTime H (z c) y ∧ columnTime H (z c) y≤u+v} := by
    rw [←(mp c).map_eq,map_measureReal_apply (mp c).measurable MeasurableSet.of_discrete]; rfl
  rw [proj]
  by_cases yes : c∈seeded
  · simp [Z,yes]; positivity
  · simp only [Z,if_neg yes]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring)

end GTAll.Quenched
