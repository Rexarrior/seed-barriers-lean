import GTAll.ComponentColumns
import GTAll.MarkArray

namespace GTAll.Quenched
open MeasureTheory ProbabilityTheory Finset GTAll.Revealment
open Classical

/-- The no-hit event is exactly the all-zero cylinder of the original
    prefix of the completed array, including at rank zero. -/
theorem column_no_hit_iff (H z h : ℕ) (room : h≤H) (x : Bits (Fin H × Fin z)) :
    h<columnTime H z x ↔ ∀ i : Fin h,∀ j : Fin z,x (i.castLE room,j)=false := by
  constructor
  · intro later i j
    cases yes : x (i.castLE room,j) with
    | false => rfl
    | true =>
      have hit : i.castLE room∈univ.filter (fun k : Fin H => ∃ j,x (k,j)=true) := mem_filter.mpr ⟨mem_univ _,j,yes⟩
      have atRank := min'_le (insert (H+1) ((univ.filter fun k : Fin H => ∃ j,x (k,j)=true).image fun k => k.val+1))
        ((i.castLE room).val+1) (mem_insert_of_mem (mem_image_of_mem _ hit))
      change columnTime H z x ≤ i.val+1 at atRank
      have := i.isLt
      omega
  · intro off
    by_contra neg
    have below : columnTime H z x≤h := le_of_not_gt neg
    obtain ⟨k,j,hit,slot⟩ := time_has_cell H z x (below.trans room)
    let i : Fin h := ⟨k.val,by omega⟩
    have eq : i.castLE room=k := Fin.ext rfl
    have no := off i j
    rw [eq,hit] at no
    contradiction

theorem column_no_hit_probability (H z h : ℕ) (room : h≤H) {p : ℝ} (hp : 0<p) (h1 : p<1) :
    (cube (fun _ : Fin H × Fin z => p) (fun _ => ⟨hp,h1⟩)).real {x | h<columnTime H z x}=(1-p)^(h*z) := by
  let I := Fin h × Fin z
  let J := Fin H × Fin z
  let take : I ↪ J := ⟨fun ij => (ij.1.castLE room,ij.2),fun i j eq =>
    Prod.ext (Fin.ext (congrArg (fun k : J => k.1.val) eq)) (congrArg (fun k : J => k.2) eq)⟩
  let f (x : Bits J) (ij : I) := x (take ij)
  let P := cube (fun _ : J => p) (fun _ => ⟨hp,h1⟩)
  let Q := cube (fun _ : I => p) (fun _ => ⟨hp,h1⟩)
  have map : P.map f=Q := GTAll.Marks.independent_subset (coin p h1.le) take
  have same : {x | h<columnTime H z x}=f ⁻¹' {(fun _ : I => false)} := by
    ext x
    change h<columnTime H z x ↔ f x=(fun _ : I => false)
    rw [column_no_hit_iff H z h room]
    exact ⟨fun zeros => funext (fun ij => zeros ij.1 ij.2),fun eq i j => congrFun eq (i,j)⟩
  rw [same,←map_measureReal_apply (measurable_of_countable f) (measurableSet_singleton _),map]
  change (cube (fun _ : I => p) _).real _=_
  rw [cube_atom]
  simp [mass,weight,I,Fintype.card_prod]

/-- At fixed environment and exact seed set the actual component-count
    integral under the product U law is the retained explicit mean. -/
theorem exact_column_mean {C : Type*} [Fintype C] [DecidableEq C] (H h : ℕ) (room : h≤H)
    (z : C → ℕ) (seeded : Finset C) {p : ℝ} (hp : 0<p) (h1 : p<1) :
    let ν c := cube (fun _ : Fin H × Fin (z c) => p) (fun _ => ⟨hp,h1⟩)
    let P := Measure.pi ν
    (∫ x,∑ c,if c∈seeded ∨ columnTime H (z c) (x c)≤h then (z c:ℝ) else 0 ∂P)=
      ∑ c,if c∈seeded then (z c:ℝ) else z c*(1-(1-p)^(h*z c)) := by
  let ν c := cube (fun _ : Fin H × Fin (z c) => p) (fun _ => ⟨hp,h1⟩)
  let P := Measure.pi ν
  dsimp only
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  apply sum_congr rfl
  intro c _
  by_cases seed : c∈seeded
  · simp [seed]
  · simp only [seed,false_or,if_false]
    let E := {x : Bits (Fin H × Fin (z c)) | columnTime H (z c) x≤h}
    let g (x : Bits (Fin H × Fin (z c))) : ℝ := if x∈E then z c else 0
    have m := GTAll.Clocks.coordinate_law ν c
    have eq : Eᶜ={x | h<columnTime H (z c) x} := by ext; simp [E]
    have prob := measureReal_compl (μ:=ν c) (s:=E) MeasurableSet.of_discrete
    rw [eq,column_no_hit_probability H (z c) h room hp h1] at prob
    change (∫ x,g (x c) ∂P)=_
    have coord : (∫ x,g (x c) ∂P)=∫ y,g y ∂ν c := by
      have law : P.map (Function.eval c)=ν c := m.map_eq
      rw [←law,integral_map m.aemeasurable (measurable_of_countable g).aestronglyMeasurable]
    rw [coord]
    have indicator : g=E.indicator (fun _ => (z c:ℝ)) := by funext x; simp [g,Set.indicator_apply]
    rw [indicator,integral_indicator MeasurableSet.of_discrete,setIntegral_const,smul_eq_mul]
    rw [measureReal_univ_eq_one] at prob
    have yes : (ν c).real E=1-(1-p)^(h*z c) := by linarith only [prob]
    rw [yes,mul_comm]

end GTAll.Quenched
