import GTAll.RaceKernel

namespace GTAll.Clocks

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable def clockProduct (n : ℕ) := Measure.pi (fun _ : Fin n => lifetime)

instance (n : ℕ) : IsProbabilityMeasure (clockProduct n) := by unfold clockProduct; infer_instance

/-- Indexed version of the disintegration: reserve end r without observing it,
    prescribe winner j among the other m+1 labels, retain every residual. -/
theorem reserve_then_race (m : ℕ) (r : Fin (m+2)) (j : Fin (m+1))
    (A : Set ℝ) (B : Set (Fin m → ℝ)) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    clockProduct (m+2) {w | let t := w (r.succAbove j)
      t∈A ∧ (∀ i,t<w (r.succAbove (j.succAbove i))) ∧ (fun i => w (r.succAbove (j.succAbove i))-t)∈B}=
      ENNReal.ofReal (((m:ℝ)+1)⁻¹)*expMeasure ((m:ℝ)+1) A*clockProduct m B := by
  let first := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+2) => ℝ) r
  let second := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) j
  let C := {p : ℝ × (Fin m → ℝ) | p.1∈A ∧ (∀ i,p.1<p.2 i) ∧ (fun i => p.2 i-p.1)∈B}
  have eq : {w : Fin (m+2) → ℝ | let t := w (r.succAbove j)
      t∈A ∧ (∀ i,t<w (r.succAbove (j.succAbove i))) ∧ (fun i => w (r.succAbove (j.succAbove i))-t)∈B}=
      first ⁻¹' (univ ×ˢ (second ⁻¹' C)) := by
    ext w; exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩
  rw [eq]
  have detach := (measurePreserving_piFinSuccAbove (fun _ : Fin (m+2) => lifetime) r).measure_preimage_emb first.measurableEmbedding (univ ×ˢ (second ⁻¹' C))
  have pick := (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => lifetime) j).measure_preimage_emb second.measurableEmbedding C
  change (clockProduct (m+2)) (first ⁻¹' _)=_
  rw [show (clockProduct (m+2)) (first ⁻¹' _)=(lifetime.prod (clockProduct (m+1))) (univ ×ˢ (second ⁻¹' C)) from detach,
    Measure.prod_prod,measure_univ,one_mul,show (clockProduct (m+1)) (second ⁻¹' C)=(lifetime.prod (clockProduct m)) C from pick]
  exact exponential_race_kernel m A B ha hb

/-- A branch fixes only reservations and successive winners, in the labels still
    present after deleting the previous pair. The residual event at the end is arbitrary. -/
inductive RaceBranch : ℕ → ℕ → Type where
  | stop (n : ℕ) : RaceBranch n n
  | draw {m z} (reserve : Fin (m+2)) (winner : Fin (m+1)) (A : Set ℝ)
      (measurable_time : MeasurableSet A) (tail : RaceBranch m z) : RaceBranch (m+2) z

noncomputable def RaceBranch.event {n z : ℕ} : RaceBranch n z → Set (Fin z → ℝ) → Set (Fin n → ℝ)
  | .stop _, B => B
  | .draw r j A _ tail, B => {w | let t := w (r.succAbove j)
      t∈A ∧ (∀ i,t<w (r.succAbove (j.succAbove i))) ∧ (fun i => w (r.succAbove (j.succAbove i))-t)∈tail.event B}

noncomputable def RaceBranch.mass {n z : ℕ} : RaceBranch n z → ℝ≥0∞
  | .stop _ => 1
  | .draw (m:=m) _ _ A _ tail => ENNReal.ofReal (((m:ℝ)+1)⁻¹)*expMeasure ((m:ℝ)+1) A*tail.mass

theorem branch_measurable {n z : ℕ} (branch : RaceBranch n z) {B : Set (Fin z → ℝ)} (hb : MeasurableSet B) :
    MeasurableSet (branch.event B) := by
  induction branch with
  | stop => exact hb
  | @draw m z r j A ha tail ih =>
    let t := fun w : Fin (m+2) → ℝ => w (r.succAbove j)
    let u := fun (w : Fin (m+2) → ℝ) (i : Fin m) => w (r.succAbove (j.succAbove i))
    have eq : (RaceBranch.draw r j A ha tail).event B=t ⁻¹' A ∩ ((⋂ i,{w | t w<u w i}) ∩ (fun w i => u w i-t w) ⁻¹' tail.event B) := by ext; simp [RaceBranch.event,t,u]
    have mt : Measurable t := measurable_pi_apply _
    have mu (i : Fin m) : Measurable (fun w => u w i) := measurable_pi_apply _
    rw [eq]
    exact (ha.preimage mt).inter ((MeasurableSet.iInter fun i => measurableSet_lt mt (mu i)).inter
      ((ih hb).preimage (measurable_pi_lambda _ fun i => (mu i).sub mt)))

theorem branch_factorization {n z : ℕ} (branch : RaceBranch n z) {B : Set (Fin z → ℝ)} (hb : MeasurableSet B) :
    clockProduct n (branch.event B)=branch.mass*clockProduct z B := by
  induction branch with
  | stop => simp [RaceBranch.event,RaceBranch.mass]
  | @draw m z r j A ha tail ih =>
    rw [RaceBranch.event,reserve_then_race m r j A (tail.event B) ha (branch_measurable tail hb),ih hb,RaceBranch.mass]; simp only [mul_assoc]

end GTAll.Clocks
