import GTAll.DeadlineWordHybrid
import GTAll.DeadlineColumnBound
import GTAll.DeadlineTwoMean
import GTAll.DeadlineHigherRows

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks GTAll.Revealment GTAll.Path
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

noncomputable def expectedMass (M : Model V C) (seeded : Finset C) (p : ℝ) (h : ℕ) : ℝ :=
  ∑ c,let z := (members M c).card
    if c∈seeded then (z:ℝ) else z*(1-(1-p)^(h*z))

/-- At a fixed initial component set, the joint flat iid word controls
ordinary mass deviations uniformly up to its true short service horizon. -/
theorem flat_column_tail (M : Model V C) (seeded : Finset C) (u n : ℕ) {p D t : ℝ}
    (hp : 0<p) (h1 : p<1) (Dp : 0<D) (maximum : ∀ c,((members M c).card:ℝ)≤D) (tp : 0<t) :
    let W := Measure.pi (fun _ : PhysicalCell V u n => coin p h1.le)
    let z (c : C) := (members M c).card
    W.real {w | ∃ h≤u,t≤|(ordinaryMass z seeded u (wordColumns M w) h:ℝ)-expectedMass M seeded p h|}≤
      2*((u:ℝ)+1)*Real.exp (-(t^2)/(2*(p*u*(∑ c : C,(z c:ℝ)^3)+D*t/3))) := by
  let z (c : C) := (members M c).card
  let F (x : ∀ c,Bits (Fin u × Fin (z c))) h := ∑ c,if c∈seeded ∨ columnTime u (z c) (x c)≤h then (z c:ℝ) else 0
  let P := Measure.pi (fun c => cube (fun _ : Fin u × Fin (z c) => p) (fun _ => ⟨hp,h1⟩))
  let W := Measure.pi (fun _ : PhysicalCell V u n => coin p h1.le)
  let E := {x | t≤running (fun h => F x h-∫ y,F y h ∂P) u}
  have map : W.map (wordColumns M)=P := injective_grouped_bits _ (componentWordEmbedding M u n) (coin p h1.le)
  have cost : P.real E≤_ := column_deadline_bernstein u z seeded hp h1 Dp maximum tp
  apply le_trans _ cost
  rw [←map,map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  apply measureReal_mono (μ:=W) (h₂:=measure_ne_top _ _)
  rintro w ⟨h,hu,large⟩
  have mean := exact_column_mean u h hu z seeded hp h1
  change (∫ y,F y h ∂P)=expectedMass M seeded p h at mean
  have mass (x) : (ordinaryMass z seeded u x h:ℝ)=F x h := by
    simp only [ordinaryMass,F,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
  rw [mass,←mean] at large
  exact large.trans (le_running (fun h => F (wordColumns M w) h-∫ y,F y h ∂P) hu)

/-- The two row exceptions on the same flat iid word: exact two-hit
centering, plus all higher threshold counts, uniformly up to total rank R. -/
theorem flat_mark_tails {n u : ℕ} (L₂ L₃ seed : Finset V) (q : V → ℕ) (R : ℕ)
    (two : ∀ v∈L₂ \ seed,q v=2) (three : ∀ v∈L₃ \ seed,3≤q v) (room : R≤n)
    {p t : ℝ} (hp : 0<p) (h1 : p<1) (tp : 0<t) (higher : ((L₃ \ seed).card:ℝ)*(R.choose 3:ℝ)*p^3≤t/2) :
    let W := Measure.pi (fun _ : PhysicalCell V u n => coin p h1.le)
    let N := ((L₂ \ seed).card:ℝ)
    let B (L : Finset V) (w : PhysicalCell V u n → Bool) (r : ℕ) := ((bornOutside L seed q n (wordMarks w) r).card:ℝ)
    W.real {w | (∃ r≤R,t≤|B L₂ w r-N*twoBirth p r|) ∨ (∃ r≤R,t≤B L₃ w r)}≤
      2*((R:ℝ)+1)*Real.exp (-(t^2)/(2*(N*(R.choose 2:ℝ)*p^2+t/3)))+2*Real.exp (-(3*t/16)) := by
  let W := Measure.pi (fun _ : PhysicalCell V u n => coin p h1.le)
  let P := Measure.pi (fun _ : V => cube (fun _ : Fin n => p) (fun _ => ⟨hp,h1⟩))
  let addr : (Σ _ : V,Fin n) ↪ PhysicalCell V u n := ⟨fun k => .inr (k.1,k.2),by
    rintro ⟨v,i⟩ ⟨v',i'⟩ h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj h); rfl⟩
  have map : W.map wordMarks=P := injective_grouped_bits _ addr (coin p h1.le)
  let N := ((L₂ \ seed).card:ℝ)
  let B (L : Finset V) (x : V → Fin n → Bool) (r : ℕ) := ((bornOutside L seed q n x r).card:ℝ)
  let E := {x | t≤running (fun r => B L₂ x r-∫ y,B L₂ y r ∂P) R}
  let H := {x | ∃ r≤R,t≤B L₃ x r}
  have row := (deadline_mark_rows L₂ seed q 2 R (fun _ mem => (two _ mem).ge) room hp h1 tp).2
  have high := deadline_higher_rows L₃ seed q R three room hp h1 tp higher
  have cost : P.real (E∪H)≤_ := (measureReal_union_le _ _).trans (add_le_add row high)
  apply le_trans _ cost
  rw [←map,map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  apply measureReal_mono (μ:=W) (h₂:=measure_ne_top _ _)
  rintro w (⟨r,hr,bad⟩|bad)
  · left
    have eq : (∫ y,B L₂ y r ∂P)=N*twoBirth p r := deadline_two_mean L₂ seed q two r (hr.trans room) hp h1
    change t≤|B L₂ (wordMarks w) r-N*twoBirth p r| at bad
    rw [←eq] at bad
    exact bad.trans (le_running (fun r => B L₂ (wordMarks w) r-∫ y,B L₂ y r ∂P) hr)
  · exact Or.inr bad

end GTAll.Service
