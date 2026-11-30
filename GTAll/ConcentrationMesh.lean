import GTAll.ClockContinuity

namespace GTAll.Clocks

open Finset MeasureTheory

/-- A grid of the manuscript's exact cardinality, including the singleton when l=r.
    Every observation is bracketed by two grid values separated by at most e/(4L). -/
theorem concentration_mesh {l r L e : ℝ} (hlr : l≤r) (hL : 0<L) (he : 0<e) :
    ∃ grid : Fin (⌈4*(r-l)*L/e⌉₊+1) → ℝ,
      (∀ k,grid k∈Set.Icc l r) ∧
      ∀ t∈Set.Icc l r,∃ i j,grid i≤t ∧ t≤grid j ∧ grid j-grid i≤e/(4*L) := by
  rcases hlr.eq_or_lt with eq|lt
  · subst r
    refine ⟨fun _ => l,fun _ => ⟨le_rfl,le_rfl⟩,?_⟩
    intro t ht
    exact ⟨0,0,ht.1,ht.2,by simp; positivity⟩
  have width : 0<r-l := sub_pos.mpr lt
  let m := ⌈4*(r-l)*L/e⌉₊
  have hc : 4*(r-l)*L/e≤(m:ℝ) := Nat.le_ceil _
  have mp : 0<(m:ℝ) := lt_of_lt_of_le (by positivity : (0:ℝ)<4*(r-l)*L/e) hc
  let h := (r-l)/(m:ℝ)
  have hp : 0<h := div_pos (sub_pos.mpr lt) mp
  have total : (m:ℝ)*h=r-l := by dsimp [h]; field_simp
  have small : h≤e/(4*L) := by
    apply (le_div_iff₀ (by positivity)).mpr
    apply (le_of_mul_le_mul_left (a:=(m:ℝ)) _ mp)
    have bound := (div_le_iff₀ he).mp hc
    calc (m:ℝ)*(h*(4*L))=((m:ℝ)*h)*(4*L) := by ring
         _ ≤ (m:ℝ)*e := by rw [total]; linarith
  let g := fun i : Fin (m+1) => l+(i.val:ℝ)*h
  have rangeG (i : Fin (m+1)) : g i∈Set.Icc l r := by
    have val : (i.val:ℝ)≤m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    constructor
    · dsimp [g]; linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) hp.le]
    · dsimp [g]; linarith [mul_le_mul_of_nonneg_right val hp.le]
  refine ⟨g,rangeG,?_⟩
  intro t ht
  by_cases last : t=r
  · let k : Fin (m+1) := ⟨m,Nat.lt_succ_self _⟩
    have eg : g k=r := by dsimp [g,k]; linarith
    exact ⟨k,k,by rw [eg,last],by rw [eg,last],by rw [sub_self]; positivity⟩
  have x : 0≤(t-l)/h := div_nonneg (sub_nonneg.mpr ht.1) hp.le
  let k := ⌊(t-l)/h⌋₊
  have low : (k:ℝ)*h≤t-l := (le_div_iff₀ hp).mp (Nat.floor_le x)
  have high : t-l<((k:ℝ)+1)*h := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have km : k<m := by
    have aux : (k:ℝ)*h<(m:ℝ)*h := by linarith [ht.2.lt_of_ne last]
    exact_mod_cast lt_of_mul_lt_mul_right aux hp.le
  refine ⟨⟨k,by omega⟩,⟨k+1,by omega⟩,?_,?_,?_⟩ <;> dsimp [g]
  · linarith
  · push_cast; linarith
  · push_cast; linarith

/-- Uniform deterministic interpolation. Assumes a bound on the two endpoint errors
    and a monotone trajectory, and returns the error at the enclosed time. -/
theorem bracket_deviation {H G : ℝ → ℝ} {l t r c L : ℝ} (hlt : l≤t) (htr : t≤r)
    (hl : |H l-G l|≤c) (hr : |H r-G r|≤c) (anti : Antitone H)
    (left : G l-G t≤L) (right : G t-G r≤L) : |H t-G t|≤c+L := by
  rw [abs_le] at hl hr ⊢
  constructor <;> linarith [anti hlt,anti htr,hl.2,hr.1]

end GTAll.Clocks
