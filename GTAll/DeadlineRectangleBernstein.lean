import GTAll.DeadlineWordCertification

namespace GTAll.Service
open Finset MeasureTheory GTAll.Quenched GTAll.Marks GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- The short rectangle's whole discrete failure costs exactly the three
Bernstein bounds of the manuscript, before simplifying their scales. The hypotheses
are deterministic mass, mask and finite population bounds. -/
theorem rectangle_rank_bernstein (M : Model V C) (order : List (C × V)) (u R cap : ℕ) (room : R≤Fintype.card V)
    (outside : ∀ v∈M.slow,2≤M.threshold v) (ρ : ℕ → ℝ) (k₀ a t b e s : ℝ)
    {p D : ℝ} (hp : 0<p) (h1 : p<1) (Dp : 0<D) (maximum : ∀ c,((members M c).card:ℝ)≤D)
    (tp : 0<t) (bp : 0<b) :
    let z (c : C) := (members M c).card
    let seeded := (initial order (∅ : Finset C)).seen
    let L₂ := M.slow.filter (fun v => M.threshold v=2)
    let L₃ := M.slow.filter (fun v => M.threshold v≠2)
    let N := ((L₂ \ M.seed).card:ℝ)
    let K := (L₂.card:ℝ)
    let ψ (h : ℕ) := k₀+K*p^2*(ρ h)^2/2-h
    let W := Measure.pi (fun _ : PhysicalCell V u (Fintype.card V) => coin p h1.le)
    (∀ h≤u,|(h:ℝ)+expectedMass M seeded p h-ρ h|≤e) →
    |((M.slow∩M.seed).card:ℝ)-k₀|≤s → (∀ h≤u,0≤ρ h ∧ ρ h+(t+e)≤R) →
    ρ u+(t+e)≤cap →
    s+2*b+N*((p*R)^3/3+p^2*R/2)+(K-N)*p^2*(R:ℝ)^2/2+K*p^2*R*(t+e)≤a →
    ((L₃ \ M.seed).card:ℝ)*(R.choose 3:ℝ)*p^3≤b/2 →
    W.real {w | ¬wordRankTest M order u u cap ψ a w}≤
      2*((u:ℝ)+1)*Real.exp (-(t^2)/(2*(p*u*(∑ c : C,(z c:ℝ)^3)+D*t/3)))+
      (2*((R:ℝ)+1)*Real.exp (-(b^2)/(2*(N*(R.choose 2:ℝ)*p^2+b/3)))+2*Real.exp (-(3*b/16))) := by
  let n := Fintype.card V
  let z (c : C) := (members M c).card
  let seeded := (initial order (∅ : Finset C)).seen
  let L₂ := M.slow.filter (fun v => M.threshold v=2)
  let L₃ := M.slow.filter (fun v => M.threshold v≠2)
  let N := ((L₂ \ M.seed).card:ℝ)
  let I := PhysicalCell V u n
  let E := {w : I → Bool | ∃ h≤u,t≤|(ordinaryMass z seeded u (wordColumns M w) h:ℝ)-expectedMass M seeded p h|}
  let B (L : Finset V) (w : I → Bool) (r : ℕ) := ((bornOutside L M.seed M.threshold n (wordMarks w) r).card:ℝ)
  let F := {w : I → Bool | (∃ r≤R,b≤|B L₂ w r-N*twoBirth p r|) ∨ ∃ r≤R,b≤B L₃ w r}
  let W := Measure.pi (fun _ : I => coin p h1.le)
  dsimp only
  intro prof seed ranks capU budget higher
  have ucost := flat_column_tail M seeded u n hp h1 Dp maximum tp
  have three (v) (hv : v∈L₃ \ M.seed) : 3≤M.threshold v := by
    obtain ⟨slow,neq⟩ := mem_filter.mp (mem_sdiff.mp hv).1
    have := outside v slow
    omega
  have jcost := flat_mark_tails (u:=u) L₂ L₃ M.seed M.threshold R (fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2)
    three room hp h1 bp higher
  apply le_trans _ ((measureReal_union_le (μ:=W) E F).trans (add_le_add ucost jcost))
  apply measureReal_mono (μ:=W) (h₂:=measure_ne_top _ _)
  intro w fail
  by_contra no
  apply fail
  apply certify_deadline_word M order u R cap p hp.le h1.le ρ k₀ a t b e s w
  · intro h hu; exact le_of_lt (lt_of_not_ge (fun bad => no (Or.inl ⟨h,hu,bad⟩)))
  · intro r hr; exact le_of_lt (lt_of_not_ge (fun bad => no (Or.inr (Or.inl ⟨r,hr,bad⟩))))
  · intro r hr; exact le_of_lt (lt_of_not_ge (fun bad => no (Or.inr (Or.inr ⟨r,hr,bad⟩))))
  · exact prof
  · exact seed
  · exact ranks
  · exact capU
  · exact budget

end GTAll.Service
