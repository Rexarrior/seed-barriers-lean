import GTAll.ERCenterTheorem
namespace GTAll.ERCenter
open MeasureTheory Filter Set Real
open Classical

/-- Place the entire remaining mass at one specified higher threshold. -/
noncomputable def residualThresholdLaw (m : ℕ) (p q : ℝ) :=
  ENNReal.ofReal p • Measure.dirac (1:ℕ)+ENNReal.ofReal q • Measure.dirac 2+
    ENNReal.ofReal (1-p-q) • Measure.dirac m

theorem residual_threshold_measure_probability (m : ℕ) {p q : ℝ}
    (pn : 0≤p) (qn : 0≤q) (room : p+q≤1) : IsProbabilityMeasure (residualThresholdLaw m p q) := by
  have rn : 0≤1-p-q := by linarith only [room]
  constructor
  simp only [residualThresholdLaw,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem,
    mem_univ,smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_add pn qn,←ENNReal.ofReal_add (add_nonneg pn qn) rn,
    show p+q+(1-p-q)=1 by ring,ENNReal.ofReal_one]

/-- The two bounded-support laws in the manuscript have identical second
difference but their third differences differ by exactly the omitted mass.
The fourth-difference change is also retained, giving the finite contrast. -/
theorem actual_three_four_center_contrast (c qmin L : ℝ) (cp : 0<c) (qp : 0<qmin)
    (large : 1+16*c/qmin<L) :
    ∃ U V : ℝ,0<U ∧ 0<V ∧ ∀ᶠ d : ℝ in atTop,∀ n : ℕ,d^5≤n → ∀ q : ℝ,qmin≤q →
    let p := (1-c/d)/d
    let w := 1-p-q
    let a := q-p
    let g j := thresholdCDF (residualThresholdLaw j p q)
    let r := third (g 4)
    p+q≤1 → ∃ k₃ k₄ : ℕ,∃ z₃ z₄ : ℝ,
      SeedCenter c qmin L d n (g 3) k₃ z₃ U V ∧ SeedCenter c qmin L d n (g 4) k₄ z₄ U V ∧
      s (g 3)=a ∧ s (g 4)=a ∧ third (g 3)=r+w ∧ fourth (g 3)=fourth (g 4)-4*w ∧
      |height n (d/n) (g 3) k₃-height n (d/n) (g 4) k₄-
        n*(-w*c^3/(6*a^3*d^6)+c^4/d^8*((2*r*w+w^2)/(8*a^5)+4*w/(24*a^4)))|
        ≤2*(n*(V/d^9)+4*L/d+16*d^2/n) := by
  obtain ⟨U,V,up,vp,rows⟩ := center_bounds c qmin L cp qp large
  refine ⟨U,V,up,vp,?_⟩
  filter_upwards [rows,eventually_gt_atTop c] with d gen dc n np q qq p w a g r room
  have dp := cp.trans dc
  have pn : 0≤p := div_nonneg (sub_nonneg.mpr ((div_le_one dp).mpr dc.le)) dp.le
  have qn := (qp.trans_le qq).le
  have rn : 0≤1-p-q := by linarith only [room]
  haveI (j : ℕ) : IsProbabilityMeasure (residualThresholdLaw j p q) := residual_threshold_measure_probability j pn qn room
  have masses (j : ℕ) (hj : j=3 ∨ j=4) :
      (residualThresholdLaw j p q).real {0}=0 ∧ (residualThresholdLaw j p q).real {1}=p ∧
      (residualThresholdLaw j p q).real {2}=q ∧ (residualThresholdLaw j p q).real {3}=(if j=3 then w else 0) ∧
      (residualThresholdLaw j p q).real {4}=(if j=4 then w else 0) := by
    rcases hj with rfl|rfl <;> norm_num [residualThresholdLaw,Measure.real,Measure.add_apply,Measure.smul_apply,
      Measure.dirac_apply,Set.indicator_apply,w,ENNReal.toReal_ofReal pn,ENNReal.toReal_ofReal qn,ENNReal.toReal_ofReal rn]
  have law j hj := threshold_law_of_atoms (c:=c) (q:=qmin) (d:=d) (residualThresholdLaw j p q)
    (masses j hj).1 (masses j hj).2.1 (qq.trans_eq (masses j hj).2.2.1.symm)
  have l := law 3 (Or.inl rfl)
  have h := law 4 (Or.inr rfl)
  obtain ⟨k,z,b⟩ := gen n np (g 3) l.1
  obtain ⟨j,t,f⟩ := gen n np (g 4) h.1
  have m := masses 3 (Or.inl rfl)
  have v := masses 4 (Or.inr rfl)
  norm_num at m v
  have s₃ : s (g 3)=a := by rw [show s (g 3)=_ from l.2.1,m.2.2.1,m.2.1]
  have s₄ : s (g 4)=a := by rw [show s (g 4)=_ from h.2.1,v.2.2.1,v.2.1]
  have r₃ : third (g 3)=r+w := by
    dsimp only [r,g]; rw [l.2.2.1,h.2.2.1,m.2.2.2.1,m.2.2.1,m.2.1,v.2.2.2.1,v.2.2.1,v.2.1]; ring
  have u₃ : fourth (g 3)=fourth (g 4)-4*w := by
    dsimp only [g]; rw [l.2.2.2,h.2.2.2,m.2.2.2.2,m.2.2.2.1,m.2.2.1,m.2.1,v.2.2.2.2,v.2.2.2.1,v.2.2.1,v.2.1]; ring
  refine ⟨k,j,z,t,b,f,s₃,s₄,r₃,u₃,?_⟩
  have pay := (abs_sub _ _).trans (add_le_add b.expansionBound f.expansionBound)
  rw [s₃,s₄,r₃,u₃] at pay
  convert pay using 1
  · congr 1
    dsimp only [expansion,r]
    ring
  · ring
end GTAll.ERCenter
