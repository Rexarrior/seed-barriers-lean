import GTAll.QuenchedOriginalQueueSignWalls
namespace GTAll.Service
open Finset Set MeasureTheory GTAll.Quenched GTAll.Path GTAll.Revealment GTAll.Clocks
open Classical
open scoped symmDiff
attribute [local instance 2000] minimumFinEq

/-- Probability error on the original tape. The queue and the reference use
the same seed and edges. The four terms price separation, queue approximation,
within-strip oscillation, and the moving reference small ball. -/
theorem original_queue_sign_probability_error {n k : ℕ} (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
    [DecidableEq H.ConnectedComponent] (S : Finset (Fin n)) (delay : Fin n → ℝ)
    (ord scan : Equiv.Perm (Fin n)) (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n))
    (p T kH F m Δ w X : ℝ) (wn : 0≤w) (Xn : 0≤X) (mp : 0<m) (dn : 0≤Δ) :
    let f := ⌊T⌋₊
    let M := graphModel r H S delay (labelOrder scan) (graphWalk r H walk) n (n+1) none
    let order := graphInitial r H S (labelOrder ord)
    let seen := (initial order (∅ : Finset H.ConnectedComponent)).seen
    let z (i : H.ConnectedComponent) := (members M i).card
    let L := (M.slow.card:ℝ)/n
    let M₂ := ((M.slow.filter (fun v => M.threshold v=2)).card:ℝ)
    let a := M₂*p^2
    let s := 1+p*ordinaryPower H 2
    let γ := ordinaryPower H 2/n
    let t := p^2*ordinaryPower H 3
    let ρ (h : ℝ) := retainedMass s (γ*k) t h
    let u := ⌊F-max Δ 1⌋₊
    let v := min f ⌈F+max Δ 1⌉₊-u
    let D := X*w*(|L-1|+γ*(1/m+a*s*T))+a*γ^2*(X*w)^2/2
    let tape := ↥(randomEdges M.slow) ⊕ PhysicalCell (Fin n) f (Fintype.card (Fin n)) → Bool
    ∀ (P : Measure tape) [IsProbabilityMeasure P] (e o : ℝ),
    RetainedCenter L a s γ t T kH F → a*retainedMass s (γ*kH) t F*(s-t*F)=1 →
    0≤γ → 0≤t → m≤s-t*T → 0≤retainedMass s (γ*kH) t F →
    t*retainedMass s (γ*kH) t F≤m^2/2 → |(k:ℝ)-kH|≤X*w →
    let word (x : tape) := earlyGraphWord r H S delay ord scan walk f x
    let Z (x : tape) (h : ℕ) := (ordinaryMass z seen f (wordColumns M (word x)) h:ℝ)-expectedMass M seen p h
    let Y (x : tape) (h : ℕ) := a*ρ h*Z x h
    let ref (x : tape) := a*ρ F*Z x ⌊F⌋₊
    let Q (x : tape) (h : ℕ) := (hybridQueue M.slow M.seed M.threshold z seen (Fintype.card (Fin n)) f
      (wordColumns M (word x)) (wordMarks (word x)) h : ℝ)
    let residual (x : tape) := earlyGraphSupremum r H S delay ord scan walk f k p x
    let osc (x : tape) := running (fun j => Y x (u+j)-ref x) v
    |P.real {x | ∀ j≤f,0<Q x j}-P.real {x | 0<(k:ℝ)-kH+ref x}|≤
      P.real {x | a*m^2/4*Δ^2<2*max (running (Y x) f) |ref x|}+
      P.real {x | e<residual x}+P.real {x | o<osc x}+
      P.real {x | |(k:ℝ)-kH+ref x|≤e+D+o+a*s^2/2} := by
  intro f M order seen z L M₂ a s γ t ρ u v D tape P _ e o center stat gn tn sl mass curve budget word Z Y ref Q residual osc
  let live := {x : tape | ∀ j≤f,0<Q x j}
  let sign := {x : tape | 0<(k:ℝ)-kH+ref x}
  let B₁ := {x : tape | a*m^2/4*Δ^2<2*max (running (Y x) f) |ref x|}
  let B₂ := {x : tape | e<residual x}
  let B₃ := {x : tape | o<osc x}
  let B₄ := {x : tape | |(k:ℝ)-kH+ref x|≤e+D+o+a*s^2/2}
  have inc : live ∆ sign ⊆ ((B₁∪B₂)∪B₃)∪B₄ := by
    intro x hx
    have diff : ¬((∀ j≤f,0<Q x j) ↔ 0<(k:ℝ)-kH+ref x) := by
      intro eq
      rcases Set.mem_symmDiff.mp hx with ⟨yes,no⟩ | ⟨yes,no⟩
      · exact no (eq.mp yes)
      · exact no (eq.mpr yes)
    rcases original_queue_sign_disagreement (k:=k) r H S delay ord scan walk p T kH F m Δ w X wn Xn mp dn
      center stat gn tn sl mass curve budget x diff with sep | band
    · exact Or.inl (Or.inl (Or.inl sep))
    · by_cases re : e<residual x
      · exact Or.inl (Or.inl (Or.inr re))
      by_cases os : o<osc x
      · exact Or.inl (Or.inr os)
      right
      exact band.trans (add_le_add_right (add_le_add (add_le_add_right (le_of_not_gt re) D) (le_of_not_gt os)) _)
  change |P.real live-P.real sign|≤_
  apply (abs_measureReal_sub_le_measureReal_symmDiff MeasurableSet.of_discrete.nullMeasurableSet
    MeasurableSet.of_discrete.nullMeasurableSet).trans ((measureReal_mono inc).trans ?_)
  linarith only [measureReal_union_le (μ:=P) B₁ B₂,measureReal_union_le (μ:=P) (B₁∪B₂) B₃,
    measureReal_union_le (μ:=P) ((B₁∪B₂)∪B₃) B₄]
end GTAll.Service
