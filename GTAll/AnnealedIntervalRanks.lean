import GTAll.ERMaximal

set_option autoImplicit false

namespace GTAll.HitTimes
open Finset Fintype MeasureTheory GTAll.Marks Set
open scoped Classical ENNReal

theorem aggregate_increment {I X : Type*} [Fintype I] [DecidableEq X]
    (p : X → ℝ) {A B : Finset X} (h : A⊆B) (y : I → X) :
    aggregate p (B\A) y = aggregate p B y - aggregate p A y := by
  classical
  have inc : mass p (B\A)=mass p B-mass p A := by
    unfold mass
    linarith only [Finset.sum_sdiff h (f:=p)]
  unfold aggregate
  rw [←sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases a : y i∈A
  · simp [score,inc,a,h a]
  · by_cases b : y i∈B <;> simp [score,inc,a,b] <;> ring

/-- Centered marking-row increments on the actual adaptive graph, uniformly
over a deterministic interval. Only the crossing mass in this interval
is charged, including when the interval starts after physical extinction. -/
theorem physical_interval_maximum {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (S : Finset V) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (u v : ℕ) {e : ℝ} (ep : 0<e) :
    let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
    P.real {w | ∃ j≤v,e< |centeredCount S ν μ (u+j) w-centeredCount S ν μ u w|}
      ≤ 16*Fintype.card {i // i∉S}*(erParameter ν μ (u+v)-erParameter ν μ u)/e^2 := by
  classical
  let I := {i // i∉S}
  let H := u+v
  let b := categoryLaw H ν μ
  let p := fun x => b.real {x}
  let s := fun j => rankSet H (u+j)\rankSet H u
  let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw n V μ)
  let U := {y : I → Fin (H+2) | ∃ j≤v,e< |aggregate p (s j) y|}
  have mono : Monotone s := by
    intro j k h x hx
    exact mem_sdiff.mpr ⟨rank_sets_mono H (Nat.add_le_add_left h u) (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have oid (w : (V → ℕ) × Innovations n V) (t) (ht : t≤H) :
      aggregate p (rankSet H t) (categories S H w)=centeredCount S ν μ t w := by
    rw [aggregate_count,category_count S H t ht,rank_parameter ht ν μ]; rfl
  have hu : u≤H := Nat.le_add_right u v
  have pre : {w : (V → ℕ) × Innovations n V | ∃ j≤v,e< |centeredCount S ν μ (u+j) w-centeredCount S ν μ u w|}=
      categories S H ⁻¹' U := by
    ext w
    change (∃ j≤v, _) ↔ ∃ j≤v, _
    have id (j) (hj : j≤v) : aggregate p (s j) (categories S H w) =
        centeredCount S ν μ (u+j) w-centeredCount S ν μ u w := by
      rw [show s j=rankSet H (u+j)\rankSet H u from rfl,aggregate_increment p (rank_sets_mono H (Nat.le_add_right u j)),
        oid w _ (Nat.add_le_add_left hj u),oid w _ hu]
    constructor <;> rintro ⟨j,hj,h⟩
    · exact ⟨j,hj,(id j hj).symm ▸ h⟩
    · exact ⟨j,hj,id j hj ▸ h⟩
  have hmass : mass p (s v)=erParameter ν μ (u+v)-erParameter ν μ u := by
    have a := rank_parameter (H:=H) (t:=u) hu ν μ
    have z := rank_parameter (H:=H) (t:=u+v) le_rfl ν μ
    change mass p (rankSet H u)=erParameter ν μ u at a
    change mass p (rankSet H (u+v))=erParameter ν μ (u+v) at z
    rw [←z,←a]
    unfold mass
    exact eq_sub_of_add_eq (Finset.sum_sdiff (rank_sets_mono H hu) (f:=p))
  dsimp only
  rw [pre]
  have law := categories_law (n:=n) S H ν μ
  have eq := congrArg ENNReal.toReal (law.measure_preimage U.to_countable.measurableSet.nullMeasurableSet)
  change P.real (categories S H ⁻¹' U)=_ at eq
  rw [eq,←hmass]
  exact (rank_probability (I:=I) b s mono v ep).1

end GTAll.HitTimes
