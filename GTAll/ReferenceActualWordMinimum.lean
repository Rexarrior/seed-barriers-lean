import GTAll.ReferenceIntegerMinimum
import GTAll.ReferenceUniformDisplacement
import GTAll.QueueGraphFrozenObservable

namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Path GTAll.Revealment GTAll.Clocks
open Classical
local instance (priority := 2000) minimumFinEq {n : ℕ} : DecidableEq (Fin n) :=
  (inferInstance : LinearOrder (Fin n)).toDecidableEq

private theorem strip_ranks {F Δ : ℝ} {j f : ℕ} (jf : j≤f) (strip : |(j:ℝ)-F|≤max Δ 1) :
    ⌊F-max Δ 1⌋₊≤j ∧ j≤min f ⌈F+max Δ 1⌉₊ := by
  obtain ⟨lo,hi⟩ := abs_le.mp strip
  have a : F-max Δ 1≤(j:ℝ) := by linarith only [lo]
  have b : (j:ℝ)≤F+max Δ 1 := by linarith only [hi]
  exact ⟨by simpa only [Nat.floor_natCast] using Nat.floor_mono a,le_min jf
    (by exact_mod_cast b.trans (Nat.le_ceil (F+max Δ 1)))⟩

/-- Deterministic minimum comparison on a realization of the original
edges and the actual early-service word. Both the centered hit field
and the untruncated error are computed from this same realization.
The strip is clipped at both physical rank endpoints. -/
theorem original_word_reference_minimum {n k : ℕ} (r : Fin n → ℕ) (H : SimpleGraph {v // r v=1})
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
    2*max (running Y f) |ref|≤a*m^2/4*Δ^2 →
      ∃ j≤f,(∀ h≤f,Q j≤Q h) ∧ |Q j-((k:ℝ)-kH+ref)|≤residual+D+osc+a*s^2/2 := by
  intro f M order seen z L M₂ a s γ t ρ u v D center stat gn tn sl mass curve budget x word Z Y ref Q residual osc sep
  have an : 0≤a := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg p)
  have Fpos := center.2.1
  have whole := mp.le.trans sl
  have aux (j : ℕ) (hj : j≤f) : (j:ℝ)∈Set.Icc 0 T :=
    ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr hj).trans (Nat.floor_le (Fpos.1.trans Fpos.2))⟩
  refine integer_retained_minimum center stat an tn mp.le sl mass curve dn Q Z residual D osc
    (max (running Y f) |ref|) (running_nonneg _ _) ?_ ?_ ?_ (le_max_right _ _) ?_ sep
  · intro j hj
    let R (h : ℕ) := Q h-((k:ℝ)*M.slow.card/n+a*(ρ h)^2/2-h)-a*ρ h*Z h
    have rj : |R j|≤residual := le_running R hj
    refine Eq.trans_le ?_ rj
    apply congrArg abs
    dsimp only [retainedQueue,R,L,ρ]; ring
  · intro j hj
    have shift := uniform_reference_displacement (L:=L) an gn tn wn mp Xn Fpos (aux j hj) whole
      (sl.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left Fpos.2 tn) s)) stat budget
    simpa only [D,mul_assoc γ a] using shift
  · intro j hj; exact (le_running Y hj).trans (le_max_left _ _)
  · intro j hj close
    obtain ⟨left,right⟩ := strip_ranks hj close
    change u≤j at left
    have idx : j-u≤v := Nat.sub_le_sub_right right u
    simpa only [Nat.add_sub_of_le left] using le_running (fun b => Y (u+b)-ref) idx
end GTAll.Service
