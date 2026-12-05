import GTAll.ReferenceEnvironmentData

namespace GTAll.Quenched
open MeasureTheory Filter Topology Set

structure ReferenceCoefficients where
  firstCount : ℝ
  secondCount : ℝ
  susceptibility : ℝ
  third : ℝ

noncomputable def empiricalCoefficients (i : EnvironmentPoint) : ReferenceCoefficients :=
  ⟨empiricalAtom 1 i,empiricalAtom 2 i,empiricalPower 2 i,empiricalPower 3 i⟩

noncomputable def projectedCoefficients (c d q : ℝ) (i : EnvironmentPoint) : ReferenceCoefficients :=
  let N := (i.1:ℝ)
  let clip (lo hi x : ℝ) := max lo (min hi x)
  let v := empiricalCoefficients i
  ⟨clip ((1-(c+c/8)/d)/(d/N)) ((1-(c-c/8)/d)/(d/N)) v.firstCount,
   clip (N*q/2) (3*N*q/2) v.secondCount,
   clip (N/(2*c)) (2*N/c) v.susceptibility,
   clip (N*d^2/(2*c^3)) (2*N*d^2/c^3) v.third⟩

/-- Exact no-projection band, written directly in the original four observations. -/
def inCoefficientBand (c N d q : ℝ) (v : ReferenceCoefficients) : Prop :=
  |d*(1-v.firstCount*(d/N))-c|≤c/8 ∧ v.secondCount∈Icc (N*q/2) (3*N*q/2) ∧
  v.susceptibility∈Icc (N/(2*c)) (2*N/c) ∧ v.third∈Icc (N*d^2/(2*c^3)) (2*N*d^2/c^3)

theorem coefficient_projection_fixed {c d q : ℝ} (dp : 0<d) (i : EnvironmentPoint) (np : 0<(i.1:ℝ))
    (band : inCoefficientBand c i.1 d q (empiricalCoefficients i)) :
    projectedCoefficients c d q i=empiricalCoefficients i := by
  have rate := div_pos dp np
  obtain ⟨h,m,s,t⟩ := band
  obtain ⟨low,high⟩ := abs_le.mp h
  let V := empiricalCoefficients i
  have lower : (1-(c+c/8)/d)/(d/i.1)≤V.firstCount := by
    apply (div_le_iff₀ rate).mpr
    have A : 1-V.firstCount*(d/i.1)≤(c+c/8)/d := (le_div_iff₀ dp).mpr (by nlinarith only [high])
    linarith only [A]
  have upper : V.firstCount≤(1-(c-c/8)/d)/(d/i.1) := by
    apply (le_div_iff₀ rate).mpr
    have A : (c-c/8)/d≤1-V.firstCount*(d/i.1) := (div_le_iff₀ dp).mpr (by nlinarith only [low])
    linarith only [A]
  dsimp only [V] at lower upper
  unfold projectedCoefficients
  simp only [min_eq_right upper,min_eq_right m.2,min_eq_right s.2,min_eq_right t.2,
    max_eq_right lower,max_eq_right m.1,max_eq_right s.1,max_eq_right t.1]

theorem actual_coefficients_in_band {d : ℕ → ℝ} {c qmin : ℝ} (cp : 0<c) (qp : 0<qmin)
    (pos : ∀ᶠ n in atTop,0<d n)
    (lower : Tendsto (fun n : ℕ => (n:ℝ)^((9:ℝ)⁻¹)/d n) atTop (𝓝 0))
    (upper : Tendsto (fun n : ℕ => d n/(n:ℝ)^((7:ℝ)⁻¹)) atTop (𝓝 0))
    (ν : ℕ → Measure ℕ) [∀ n,IsProbabilityMeasure (ν n)] (μ : ℕ → Measure Bool) [∀ n,IsProbabilityMeasure (μ n)]
    (label : ∀ᶠ n in atTop,(ν n).real {1}=(1-c/d n)/d n) (edge : ∀ᶠ n in atTop,(μ n).real {true}=d n/n)
    (two : ∀ᶠ n in atTop,qmin≤(ν n).real {2}) :
    ∀ᶠ i : EnvironmentPoint in environmentFilter (referenceEnvironmentLaw ν μ),
        inCoefficientBand c i.1 (d i.1) ((ν i.1).real {2}) (empiricalCoefficients i) ∧
          projectedCoefficients c (d i.1) ((ν i.1).real {2}) i=empiricalCoefficients i := by
  let P := referenceEnvironmentLaw ν μ
  have idx := environment_index_tendsto P
  obtain ⟨s,t,m,o⟩ := original_environment_limits cp qp pos lower upper ν μ label edge two
  have l₁ : 1/(2*c)<1/c := by apply one_div_lt_one_div_of_lt cp; linarith
  have u₁ : 1/c<2/c := by gcongr; norm_num
  have l₃ : 1/(2*c^3)<1/c^3 := by apply one_div_lt_one_div_of_lt (by positivity); linarith [pow_pos cp 3]
  have u₃ : 1/c^3<2/c^3 := by gcongr; norm_num
  have sl := s.eventually (Ioo_mem_nhds l₁ u₁)
  have th := t.eventually (Ioo_mem_nhds l₃ u₃)
  have ml := m.eventually (Ioo_mem_nhds (by norm_num : (1/2:ℝ)<1) (by norm_num : (1:ℝ)<3/2))
  have ct := Metric.tendsto_nhds.mp o (c/8) (by positivity)
  filter_upwards [sl,th,ml,ct,idx.eventually pos,idx.eventually two,idx.eventually_gt_atTop 0] with i hs ht hm hc dp q nz
  have np : 0<(i.1:ℝ) := by exact_mod_cast nz
  have qp' : 0<(ν i.1).real {2} := qp.trans_le q
  have nq := mul_pos np qp'
  have nd := mul_pos np (sq_pos_of_pos dp)
  have h : inCoefficientBand c i.1 (d i.1) ((ν i.1).real {2}) (empiricalCoefficients i) := by
    refine ⟨by simpa only [Real.dist_eq] using hc.le,?_,?_,?_⟩
    · change empiricalAtom 2 i∈Icc _ _
      constructor
      · exact (show (i.1:ℝ)*(ν i.1).real {2}/2=1/2*(i.1*(ν i.1).real {2}) by ring).le.trans ((le_div_iff₀ nq).mp hm.1.le)
      · exact ((div_le_iff₀ nq).mp hm.2.le).trans_eq (by ring)
    · constructor
      · have h := (le_div_iff₀ np).mp hs.1.le
        exact (show (i.1:ℝ)/(2*c)=1/(2*c)*(i.1:ℝ) by ring).le.trans h
      · have h := (div_le_iff₀ np).mp hs.2.le
        exact h.trans_eq (by ring)
    · constructor
      · have h := (le_div_iff₀ nd).mp ht.1.le
        exact (show (i.1:ℝ)*(d i.1)^2/(2*c^3)=1/(2*c^3)*(i.1*(d i.1)^2) by ring).le.trans h
      · exact ((div_le_iff₀ nd).mp ht.2.le).trans_eq (by ring)
  exact ⟨h,coefficient_projection_fixed dp i np h⟩

end GTAll.Quenched
