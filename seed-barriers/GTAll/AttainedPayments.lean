import GTAll.AdaptiveVariance

namespace GTAll.Energy
open Finset GTAll.Revealment
open Classical
variable {ι τ C : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq τ] [DecidableEq C]

/-- The stopped rank estimate only needs bounds at records that actually
    occur. Unattained possible records may contain arbitrary source lists. -/
theorem attained_rank_bound {p A S : ℝ} (hp : 0<p) (h1 : p<1) (nonneg : 0≤S) (k : ℕ)
    (R : Fin k → RowRecord ι τ) (live : τ → Finset C) (block : τ → C → Finset ι) (a : τ → C → ℝ) (take : τ → Bool)
    (pad : ∀ j x,take ((R j).tag x)=false → live ((R j).tag x)=∅)
    (free : ∀ j x c,c∈live ((R j).tag x) → Disjoint ((R j).read ((R j).tag x)) (block ((R j).tag x) c))
    (off : ∀ r c,c∈live r → ∀ d∈live r,c≠d → Disjoint (block r c) (block r d))
    (bound : ∀ j x c,c∈live ((R j).tag x) → |a ((R j).tag x) c|≤A*(block ((R j).tag x) c).card)
    (sizes : ∀ r,∑ c∈live r,((block r c).card:ℝ)^3 ≤ S)
    (prior : ∀ i j : Fin k,i<j → ∀ x y,(R j).tag x=(R j).tag y →
      rowValue p (R i) live block a x=rowValue p (R i) live block a y) :
    GTAll.Revealment.expect (fun _ => p) (fun x => (∑ j,rowValue p (R j) live block a x)^2) ≤
      A^2*p*S*GTAll.Revealment.expect (fun _ => p) (fun x => ∑ j : Fin k,if take ((R j).tag x) then 1 else 0) := by
  let L (j : Fin k) (r : τ) := if r∈Set.range (R j).tag then live r else ∅
  have here (j : Fin k) x : L j ((R j).tag x)=live ((R j).tag x) := if_pos ⟨x,rfl⟩
  have same (j : Fin k) x : rowValue p (R j) (L j) block a x=rowValue p (R j) live block a x :=
    congrArg (fun Z => responseRow p Z (block ((R j).tag x)) (a ((R j).tag x)) x) (here j x)
  have padded j r (h : take r=false) : L j r=∅ := by
    by_cases seen : r∈Set.range (R j).tag
    · obtain ⟨x,rfl⟩ := seen
      exact (here j x).trans (pad j x h)
    · exact if_neg seen
  have mem j r c (used : c∈L j r) : ∃ x,(R j).tag x=r ∧ c∈live r := by
    by_cases seen : r∈Set.range (R j).tag
    · obtain ⟨x,rfl⟩ := seen
      exact ⟨x,rfl,here j x ▸ used⟩
    · rw [show L j r=∅ from if_neg seen] at used
      simp at used
  have fr (j : Fin k) (r : τ) (c : C) (hc : c∈L j r) : Disjoint ((R j).read r) (block r c) := by
    obtain ⟨x,rfl,yes⟩ := mem j r c hc
    exact free j x c yes
  have dis (j : Fin k) (r : τ) (c : C) (hc : c∈L j r) (d : C) (hd : d∈L j r) (ne : c≠d) : Disjoint (block r c) (block r d) :=
    off r c (mem j r c hc).choose_spec.2 d (mem j r d hd).choose_spec.2 ne
  have coeff (j : Fin k) (r : τ) (c : C) (hc : c∈L j r) : |a r c|≤A*(block r c).card := by
    obtain ⟨x,rfl,yes⟩ := mem j r c hc
    exact bound j x c yes
  have sz j r : (∑ c∈L j r,((block r c).card:ℝ)^3)≤S := by
    by_cases seen : r∈Set.range (R j).tag
    · simpa only [L,if_pos seen] using sizes r
    · simpa only [L,if_neg seen,sum_empty] using nonneg
  have past (i j : Fin k) (lt : i<j) : ∃ w : τ → ℝ,∀ x,rowValue p (R i) (L i) block a x=w ((R j).tag x) := by
    refine ⟨fun r => rowValue p (R i) live block a ((R j).ref r),fun x => (same i x).trans (prior i j lt x _ ?_)⟩
    exact (((R j).fiber x _).mpr (fun _ _ => rfl)).symm
  have pay := adaptive_rank_bound hp h1 k R L (fun _ => block) (fun _ => a) (fun _ => take)
    padded fr dis coeff sz past
  simpa only [same] using pay

end GTAll.Energy
