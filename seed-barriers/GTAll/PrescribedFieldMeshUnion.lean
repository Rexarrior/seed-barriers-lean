import GTAll.PrescribedAdjacentMeshCover
import GTAll.PrescribedWindowCenteredOrdinary
namespace GTAll.Path
open MeasureTheory Finset Set
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A single union bound controls all pairs of nearby times, with no
measurability assumption on the uncountable pair-event (outer measure). -/
theorem mesh_pair_probability (F : Ω → ℝ → ℝ) (bound : ∀ ω, BddAbove (Set.range (fun t => |F ω t|)))
    {R u θ : ℝ} {N : ℕ} (Rp : 0<R) (up : 0<u) (Np : 0<N) :
    let δ := R/N
    let l (i : Fin N) := (i.val:ℝ)*δ*u
    let r (i : Fin N) := ((i.val:ℝ)*δ+2*δ)*u
    let A (i : Fin N) := {ω | θ≤⨆ t : Time (l i) (r i), |F ω t.val-F ω (l i)|}
    μ.real {ω | ∃ s∈Icc 0 R,∃ t∈Icc 0 R,|t-s|≤δ ∧ 2*θ≤|F ω (t*u)-F ω (s*u)|}≤
      ∑ i,μ.real (A i) := by
  intro δ l r A
  apply (measureReal_mono (μ:=μ) (s₂:=⋃ i,A i) ?_).trans (measureReal_iUnion_fintype_le A)
  rintro ω ⟨s,hs,t,ht,gap,high⟩
  have ordered (a b : ℝ) (ha : a∈Icc 0 R) (hb : b∈Icc 0 R) (ord : a≤b) (distance : b-a≤δ)
      (large : 2*θ≤|F ω (b*u)-F ω (a*u)|) : ω∈⋃ i,A i := by
    obtain ⟨i,ai,bi⟩ := nearby_times_in_double_cell Rp Np ha hb ord distance
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    let ta : Time (l i) (r i) := ⟨a*u,mul_le_mul_of_nonneg_right ai.1 up.le,mul_le_mul_of_nonneg_right ai.2 up.le⟩
    let tb : Time (l i) (r i) := ⟨b*u,mul_le_mul_of_nonneg_right bi.1 up.le,mul_le_mul_of_nonneg_right bi.2 up.le⟩
    obtain ⟨U,hu⟩ := bound ω
    have bd : BddAbove (range (fun t : Time (l i) (r i) => |F ω t.val-F ω (l i)|)) :=
      ⟨U+|F ω (l i)|,by rintro _ ⟨v,rfl⟩; exact (abs_sub _ _).trans (add_le_add_right (hu ⟨v.val,rfl⟩) _)⟩
    have one := le_ciSup bd ta
    have two := le_ciSup bd tb
    change θ≤⨆ t : Time (l i) (r i), |F ω t.val-F ω (l i)|
    have triangle := abs_sub_le (F ω (b*u)) (F ω (l i)) (F ω (a*u))
    rw [abs_sub_comm (F ω (l i)) (F ω (a*u))] at triangle
    change |F ω (a*u)-F ω (l i)|≤_ at one
    change |F ω (b*u)-F ω (l i)|≤_ at two
    linarith only [large,triangle,one,two]
  rcases le_total s t with st|ts
  · exact ordered s t hs ht st ((le_abs_self _).trans gap) high
  · exact ordered t s ht hs ts ((le_abs_self _).trans ((abs_sub_comm s t).le.trans gap))
      (by simpa only [abs_sub_comm (F ω (t*u)) (F ω (s*u))] using high)
end GTAll.Path
