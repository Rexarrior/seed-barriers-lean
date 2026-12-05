import GTAll.StoppedRootTape
import GTAll.FreeBernoulliCoordinate

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

noncomputable def rootGate (u : V) (a : Cell n V) (x : Cell n V → Bool) : ℝ := if rootLive u x a.1.val then 1 else 0

noncomputable def rootInnovation (u : V) (p : ℝ) (a : Cell n V) (x : Cell n V → Bool) :=
  rootGate u a x*centeredMark p (x a)

private theorem gate_unread (u : V) (a b : Cell n V) (le : a.1.val≤b.1.val) (x y : Cell n V → Bool)
    (agree : ∀ c,c≠b → x c=y c) : rootGate u a x=rootGate u a y := by
  have same (c : Cell n V) (lt : c.1.val<a.1.val) : x c=y c :=
    agree _ (fun eq => (Nat.not_lt_of_ge le) (eq ▸ lt))
  have h := (root_past u a.1.val x y same).2
  simp only [rootGate,h]

/-- Mean and diagonal payment for each actually reached row cell,
    conditional on the physical first-zero rule through earlier rows. -/
theorem stopped_cell_moments (u : V) (a : Cell n V) (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let p := μ.real {true}
    let P := Measure.pi (fun _ : Cell n V => μ)
    (∫ x,rootInnovation u p a x ∂P)=0 ∧
      (∫ x,(rootInnovation u p a x)^2 ∂P)=(∫ x,rootGate u a x ∂P)*(p*(1-p)) := by
  let p := μ.real {true}
  let P := Measure.pi (fun _ : Cell n V => μ)
  let gate := rootGate u a
  have free := independent_free_bit μ a gate (centeredMark p) (gate_unread u a a le_rfl)
  have moments := centered_mark_moments μ
  have second := independent_free_bit μ a gate (fun b => (centeredMark p b)^2) (gate_unread u a a le_rfl)
  have sq (x) : (rootInnovation u p a x)^2=gate x*(centeredMark p (x a))^2 := by
    by_cases h : rootLive u x a.1.val <;> simp [rootInnovation,gate,rootGate,h]
  refine ⟨free.trans (by rw [moments.1,mul_zero]),?_⟩
  change (∫ x,(rootInnovation u p a x)^2 ∂P)=_
  simp_rw [sq]
  exact second.trans (by rw [moments.2])

private theorem centered_pair_before (u : V) (a b : Cell n V) (le : a.1.val≤b.1.val) (ne : a≠b)
    (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let p := μ.real {true}
    (∫ x,rootInnovation u p a x*rootInnovation u p b x ∂Measure.pi (fun _ : Cell n V => μ))=0 := by
  let p := μ.real {true}
  let W (x : Cell n V → Bool) := rootInnovation u p a x*rootGate u b x
  have past (x y) (h : ∀ c,c≠b → x c=y c) : W x=W y := by
    dsimp only [W,rootInnovation]; rw [gate_unread u a b le x y h,gate_unread u b b le_rfl x y h,h a ne]
  have prod (x) : rootInnovation u p a x*rootInnovation u p b x=W x*centeredMark p (x b) := by
    dsimp [W,rootInnovation]; ring
  have factor := independent_free_bit μ b W (centeredMark p) past
  change (∫ x,rootInnovation u p a x*rootInnovation u p b x ∂_)=0
  simp_rw [prod]
  exact factor.trans (by rw [(centered_mark_moments μ).1,mul_zero])

/-- Innovations of two distinct cells are orthogonal, including two
    different targets within one reached row. -/
theorem stopped_cells_orthogonal (u : V) (a b : Cell n V) (ne : a≠b) (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let p := μ.real {true}
    (∫ x,rootInnovation u p a x*rootInnovation u p b x ∂Measure.pi (fun _ : Cell n V => μ))=0 := by
  rcases le_total a.1.val b.1.val with ab|ba
  · exact centered_pair_before u a b ab ne μ
  · simpa only [mul_comm] using centered_pair_before u b a ba ne.symm μ

/-- Isometry and zero mean for the sum stopped at the physical rule,
    without an independence assumption between the stopping time and rows. -/
theorem stopped_tape_moments (u : V) (μ : Measure Bool) [IsProbabilityMeasure μ] :
    let p := μ.real {true}
    let P := Measure.pi (fun _ : Cell n V => μ)
    let Z (x : Cell n V → Bool) := ∑ a,rootInnovation u p a x
    let paid (x : Cell n V → Bool) := ∑ a : Cell n V,rootGate u a x
    (∫ x,Z x ∂P)=0 ∧ (∫ x,(Z x)^2 ∂P)=(∫ x,paid x ∂P)*(p*(1-p)) := by
  let p := μ.real {true}
  let P := Measure.pi (fun _ : Cell n V => μ)
  let D := rootInnovation u p (n:=n)
  have mean (a) : (∫ x,D a x ∂P)=0 := (stopped_cell_moments u a μ).1
  have diag (a) : (∫ x,(D a x)^2 ∂P)=(∫ x,rootGate u a x ∂P)*(p*(1-p)) := (stopped_cell_moments u a μ).2
  have expand (x) : (∑ a,D a x)^2=∑ a,∑ b,D a x*D b x := by rw [pow_two,sum_mul]; simp only [mul_sum]
  have collapse (a : Cell n V) : (∑ b,∫ x,D a x*D b x ∂P)=∫ x,(D a x)^2 ∂P := by
    rw [sum_eq_single a]
    · simp only [pow_two]
    · exact fun b _ ne => stopped_cells_orthogonal u a b ne.symm μ
    · simp
  constructor
  · change (∫ x,∑ a,D a x ∂P)=0
    rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]; simp [mean]
  · change (∫ x,(∑ a,D a x)^2 ∂P)=_
    simp_rw [expand]
    simp only [integral_finset_sum _ (fun _ _ => Integrable.of_finite),collapse,diag,sum_mul]
    rfl

end GTAll.Quenched
