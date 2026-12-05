import GTAll.ReferenceActualWordMinimum
namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Path GTAll.Revealment GTAll.Clocks
open Classical
attribute [local instance 2000] minimumFinEq

/-- A disagreement between strict queue survival on the original early
word and the signed reference height has one of two physical causes:
failure of off-center separation or a reference value inside the full
pathwise error band. Equality is included in the band. -/
theorem original_queue_sign_disagreement {n k : ℕ} (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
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
    RetainedCenter L a s γ t T kH F → a*retainedMass s (γ*kH) t F*(s-t*F)=1 →
    0≤γ → 0≤t → m≤s-t*T → 0≤retainedMass s (γ*kH) t F →
    t*retainedMass s (γ*kH) t F≤m^2/2 → |(k:ℝ)-kH|≤X*w →
    ∀ x : ↥(randomEdges M.slow) ⊕ PhysicalCell (Fin n) f (Fintype.card (Fin n)) → Bool,
    let word := earlyGraphWord r H S delay ord scan walk f x
    let Z (h : ℕ) := (ordinaryMass z seen f (wordColumns M word) h:ℝ)-expectedMass M seen p h
    let Y (h : ℕ) := a*ρ h*Z h
    let ref := a*ρ F*Z ⌊F⌋₊
    let Q (h : ℕ) := (hybridQueue M.slow M.seed M.threshold z seen (Fintype.card (Fin n)) f
      (wordColumns M word) (wordMarks word) h : ℝ)
    let residual := earlyGraphSupremum r H S delay ord scan walk f k p x
    let osc := running (fun j => Y (u+j)-ref) v
    (¬((∀ j≤f,0<Q j) ↔ 0<(k:ℝ)-kH+ref)) →
      a*m^2/4*Δ^2<2*max (running Y f) |ref| ∨ |(k:ℝ)-kH+ref|≤residual+D+osc+a*s^2/2 := by
  intro f M order seen z L M₂ a s γ t ρ u v D center stat gn tn sl mass curve budget x word Z Y ref Q residual osc disagree
  by_cases sep : 2*max (running Y f) |ref|≤a*m^2/4*Δ^2
  · right
    obtain ⟨j,jf,best,cost⟩ := original_word_reference_minimum (k:=k) r H S delay ord scan walk p T kH F m Δ w X wn Xn mp dn
      center stat gn tn sl mass curve budget x sep
    change |Q j-((k:ℝ)-kH+ref)|≤residual+D+osc+a*s^2/2 at cost
    obtain ⟨lo,hi⟩ := abs_le.mp cost
    by_cases pos : 0<(k:ℝ)-kH+ref
    · have no : ¬∀ i≤f,0<Q i := fun yes => disagree ⟨fun _ => pos,fun _ => yes⟩
      have small : Q j≤0 := le_of_not_gt (fun jp => no fun i hf => jp.trans_le (best i hf))
      rw [abs_of_pos pos]
      linarith only [lo,small]
    · have yes : ∀ i≤f,0<Q i := by
        by_contra no
        exact disagree ⟨fun all => (no all).elim,fun hp => (pos hp).elim⟩
      rw [abs_of_nonpos (not_lt.mp pos)]
      linarith only [hi,yes j jf]
  · exact Or.inl (lt_of_not_ge sep)
end GTAll.Service
