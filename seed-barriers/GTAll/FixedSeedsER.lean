import GTAll.ThreeIntervals

namespace GTAll.ERFixedMargin

open Filter MeasureTheory GTAll.ERCenter GTAll.Rows GTAll.HitTimes GTAll.Marks GTAll.Endpoints

set_option autoImplicit false

/-- Full fixed-size conclusions conditional on every seed assignment, with
    constants selected before the degree, population and threshold laws. -/
theorem fixed_seed_er (c q γ β : ℝ) (hc : 0<c) (hq : 0<q) (hγ : 0<γ) (bp : 0<β) (bq : β<q) :
    ∃ L C : ℝ,0<L ∧ 0<C ∧ ∀ᶠ d : ℝ in atTop,∀ n : ℕ,d^5≤n →
    ∀ (ν : Measure ℕ) [IsProbabilityMeasure ν],ν.real {0}=0 → ν.real {1}=(1-c/d)/d → q≤ν.real {2} →
    ∀ (μ : Measure Bool) [IsProbabilityMeasure μ],μ.real {true}=d/n → ∀ S : Finset (Fin n),
    let A := c^2/(2*(ν.real {2}-ν.real {1})*d^4)
    let t := ⌊β*n⌋₊
    let P := (Measure.pi (fun _ : Fin n => ν)).prod (innovationLaw n (Fin n) μ)
    let T := fun w : ((Fin n) → ℕ) × Innovations n (Fin n) => ((closure (graph w.2.1) w.1 S).card:ℝ)
    ((S.card:ℝ)≤(1-γ)*n*A → P.real {w | L*n/d^3<T w}≤C*d^5/n) ∧
      ((1+γ)*n*A≤S.card → P.real {w | (n:ℝ)-T w>n*endpointMiss t ν μ+(n:ℝ)^(2/3:ℝ) ∨
        T w<n*endpointTwo t ν μ-(n:ℝ)^(2/3:ℝ)}≤C*d^5/n+2*Real.exp (-2*(n:ℝ)^(1/3:ℝ))) := by
  classical
  let L := 2+16*c/q
  have large : 1+16*c/q<L := by dsimp [L]; linarith
  have lp : 0<L := by dsimp [L]; positivity
  let r := γ*c^2/32
  let ρ := q/32
  have rp : 0<r := by dsimp [r]; positivity
  have pp : 0<ρ := by dsimp [ρ]; positivity
  obtain ⟨ε,f,ep,fp,other⟩ := medium_late_margins c q L β hc hq bq large
  let Ci := 16*(L+L^2/2)/r^2
  let C := Ci+32/ρ^2*((8/7)/L^3+(4/3)/L^2)+32/f^2
  have ic : Ci≤C := by dsimp [C]; exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  refine ⟨L,C,lp,by dsimp [C,Ci]; positivity,?_⟩
  filter_upwards [early_reference_margins c q L γ hc hq hγ large,other,eventually_ge_atTop (1:ℝ)] with d first other d1
  intro n n5 ν _ no one two μ _ rate S
  let g := thresholdCDF ν
  have law := threshold_law_of_atoms ν no one two
  have dp : 0<d := by linarith
  have nn := (pow_pos dp 5).trans_le n5
  haveI : Nonempty (Fin n) := ⟨⟨0,by exact_mod_cast nn⟩⟩
  have mono : Monotone g := fun _ _ le => measureReal_mono (Set.Iic_subset_Iic.mpr le)
  let A := seedFraction c (s g) d
  have heightEq : A=c^2/(2*(ν.real {2}-ν.real {1})*d^4) := by simp [A,seedFraction,g,law.2.1]
  have qEq (k) : erParameter ν μ k=bin (d/n) k g := by
    rw [←rate,←threshold_crossing_real]; exact congrArg ENNReal.toReal (threshold_binomial_parameter k ν μ).symm
  have q0 := law.1.zero
  have q1 : g 1≤1/d := by dsimp only [g]; rw [law.1.first]; exact (div_le_div_of_nonneg_right (sub_le_self _ (div_nonneg hc.le dp.le)) dp.le)
  have reference := first n n5 g law.1
  have zones := other n n5 g law.1 mono
  let P := (Measure.pi (fun _ : Fin n => ν)).prod (innovationLaw n (Fin n) μ)
  have line (k) : meanLine S ν μ k=(S.card:ℝ)+(n-S.card:ℝ)*bin (d/n) k g-k := by simp [meanLine,qEq]
  have lift (k) : (n:ℝ)*(bin (d/n) k g-(k:ℝ)/n)≤meanLine S ν μ k := by
    rw [line]
    have Q := (GTAll.Prescribed.bin_range (div_nonneg dp.le nn.le) (by
      apply (div_le_one nn).mpr; exact (show d≤d^5 by simpa using pow_le_pow_right₀ d1 (show 1≤5 by decide)).trans n5) k 
      (fun i => (law.1.support i).1) (fun i => (law.1.support i).2)).2
    have id : (n:ℝ)*((k:ℝ)/n)=k := by field_simp
    nlinarith only [id,mul_nonneg (Nat.cast_nonneg (α:=ℝ) S.card) (sub_nonneg.mpr Q)]
  dsimp only; rw [←heightEq]
  constructor
  · intro low
    obtain ⟨k,hk,test⟩ := reference.2
    have neg := test S.card low
    have e : 0<r*n/d^4 := by positivity
    have cap := (show (k:ℝ)≤cutoff L n d by exact_mod_cast hk).trans (cutoff_bounds lp dp nn).1
    have sub : {w : ((Fin n) → ℕ) × Innovations n (Fin n) | L*n/d^3<((closure (graph w.2.1) w.1 S).card:ℝ)}⊆
        {w | ∃ k≤cutoff L n d,r*n/d^4< |centeredCount S ν μ k w|} := by
      intro w big
      have late : k<(closure (graph w.2.1) w.1 S).card := by exact_mod_cast cap.trans_lt big
      have live := (full_extinction (n:=n) (by simp) S w.1 w.2).2 k late
      have pos : (0:ℝ)<(S.card:ℝ)+lastingCount S w.1 (fullTape S w.1 w.2) k-k := by exact_mod_cast live
      rw [count_split,line] at pos
      have shrink : γ*c^2*n/(16*d^4)=2*(r*n/d^4) := by dsimp [r]; ring
      rw [shrink] at neg
      exact ⟨k,hk,(by linarith only [neg,pos,e] : r*n/d^4<centeredCount S ν μ k w).trans_le (le_abs_self _)⟩
    apply (measureReal_mono sub).trans
    have b := initial_probability (m:=n) S ν μ d1 lp rp q0 q1 (by simpa using rate)
    simp only [Fintype.card_fin] at b
    exact b.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ic (pow_nonneg dp.le _)) nn.le)
  · intro high
    have early (k : ℕ) (hk : k≤cutoff L n d) : r*n/d^4<meanLine S ν μ k := by
      rw [line]; apply lt_of_lt_of_le _ (reference.1 S.card high k hk)
      dsimp [r]; nlinarith only [div_pos (mul_pos (mul_pos hγ (sq_pos_of_pos hc)) nn) (pow_pos dp 4),
        show γ*c^2*n/(16*d^4)=γ*c^2*n/d^4/16 by ring,show γ*c^2/32*n/d^4=γ*c^2*n/d^4/32 by ring]
    have middle (k : ℕ) (a : L/d^3≤(k:ℝ)/n) (b : (k:ℝ)/n≤ε/d) : ρ*n*d^2*((k:ℝ)/n)^2<meanLine S ν μ k := by
      have y := (div_pos lp (pow_pos dp 3)).trans_le a
      have lo := mul_le_mul_of_nonneg_left (zones.1 k a b) nn.le
      apply lt_of_lt_of_le _ (lo.trans (lift k)); dsimp [ρ]
      nlinarith only [mul_pos (mul_pos hq nn) (mul_pos (sq_pos_of_pos dp) (sq_pos_of_pos y))]
    have late (k : ℕ) (a : ε/d≤(k:ℝ)/n) (b : (k:ℝ)/n≤β) : f*n/2<meanLine S ν μ k := by
      have lo := mul_le_mul_of_nonneg_left (zones.2 k a b) nn.le
      apply lt_of_lt_of_le _ (lo.trans (lift k)); nlinarith only [mul_pos nn fp]
    have h := three_interval_bound (m:=n) S ν μ d1 lp rp pp fp bp.le q0 q1 (by simpa using rate)
      (by simpa using early) (by simpa using middle) (by simpa using late)
    have endB := er_terminal (n:=n) (by simp) S ⌊β*n⌋₊ ν μ
    simp only [Fintype.card_fin] at h endB
    exact endB.trans (add_le_add_right h _)

end GTAll.ERFixedMargin
