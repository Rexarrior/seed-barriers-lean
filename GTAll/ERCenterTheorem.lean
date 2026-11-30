import GTAll.ERThresholdLaw

namespace GTAll.ERCenter

open Set Filter MeasureTheory ProbabilityTheory GTAll.Rows GTAll.Marks

noncomputable def markedSeedVariance (n t a : ℕ) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure μ] [MeasurableSpace (Finset (Fin n))] (θ : Measure (Finset (Fin n))) :=
  let Q := bin (μ.real {true}) t (thresholdCDF ν)
  let P := ((Measure.pi (fun _ : Fin n => ν)).prod (innovationLaw n (Fin n) μ)).prod θ
  variance (fun w : (((Fin n) → ℕ) × Innovations n (Fin n)) × Finset (Fin n) =>
    ((lastingCount w.2 w.1.1 (fullTape w.2 w.1.1 w.1.2) t : ℝ)-(n-a : ℕ)*Q)/(1-Q)) P

theorem graph_variance (n t a : ℕ) [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (θ : Measure (Finset (Fin n))) [IsProbabilityMeasure θ] (ha : ∀ᵐ S ∂θ,S.card=a)
    (ν : Measure ℕ) (μ : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (h : bin (μ.real {true}) t (thresholdCDF ν)≠1) :
    let Q := bin (μ.real {true}) t (thresholdCDF ν)
    markedSeedVariance n t a ν μ θ=(n-a : ℕ)*Q/(1-Q) := by
  simpa only [markedSeedVariance,Fintype.card_fin] using random_seed_variance n t a θ ha ν μ h

/-- Quantities in the finite grid, continuous Poisson maximum and rounded variance.
    The final variance is the value of the random graph variable by graph_variance. -/
structure SeedCenter (c q L d : ℝ) (n : ℕ) (g : ℕ → ℝ) (k : ℕ) (z U V : ℝ) : Prop where
  peak : PhysicalPeak c L d g z U V
  interior : 0<k ∧ k<cutoff L n d
  positive : 0<height n (d/n) g k
  tieInterior : slope n (d/n) g k=0 → k+1<cutoff L n d
  times : ∀ j, Maximizes (height n (d/n) g) (cutoff L n d) j ↔
      j=k ∨ (slope n (d/n) g k=0 ∧ j=k+1)
  location : ∀ j, Maximizes (height n (d/n) g) (cutoff L n d) j →
      |(j:ℝ)/n-c/(s g*d^3)|≤(24*L^2/q)/d^5+2/n
  comparison : |height n (d/n) g k-n*physicalHeight d g z|≤4*L/d+16*d^2/n
  expansionBound : |height n (d/n) g k-n*expansion c (s g) (third g) (fourth g) d|≤
      n*(V/d^9)+4*L/d+16*d^2/n
  admissible : roundedSeeds (height n (d/n) g k)≤n
  variance : let C := height n (d/n) g k
             let a : ℝ := roundedSeeds C
             let Q := bin (d/n) k g
             ((n:ℝ)-a)*Q/(1-Q)=(k-C+(C-a)*Q)/(1-Q) ∧
               |(((n:ℝ)-a)*Q/(1-Q))/(n*(c/(s g*d^3)))-1|≤
               (4/c*(4*L^2+c*L+24*L^2/q+L+2)+6*L+2)*(1/d+d^3/n)

/-- Uniform finite estimates for the entire ER-center theorem. -/
theorem center_bounds (c q L : ℝ) (hc : 0<c) (hq : 0<q) (large : 1+16*c/q<L) :
    ∃ U V : ℝ,0<U ∧ 0<V ∧ ∀ᶠ d : ℝ in atTop, ∀ n : ℕ,d^5≤n →
    ∀ g : ℕ → ℝ,ThresholdLaw c q d g → ∃ k z,SeedCenter c q L d n g k z U V := by
  have Lp : 0<L := by linarith [div_pos (mul_pos (by norm_num : (0:ℝ)<16) hc) hq]
  obtain ⟨U,V,up,vp,contin⟩ := poisson_expansion c q L hc hq large
  refine ⟨U,V,up,vp,?_⟩
  filter_upwards [grid_geometry c q L hc hq large,contin,inverse_small (2*L) 2 (by decide) (1/2) (by norm_num)] with d grid con small
  intro n hn g law
  have geom := grid n hn g law
  obtain ⟨k,ki,km,pos,tie,times,loc⟩ := grid_location law geom hc hq
  obtain ⟨z,peak⟩ := con g law
  let B := height n (d/n) g k
  let Q := bin (d/n) k g
  have maxK := (times k).mpr (Or.inl rfl)
  have comp := optimized_height law geom small.le peak maxK
  have ps := grid_response_bound law geom k km.le
  have den : 0<1-Q := by linarith only [ps.2.1.trans small.le]
  have kn : (k:ℝ)<n := (show (k:ℝ)≤cutoff L n d by exact_mod_cast km.le).trans_lt geom.interior
  have bx : B≤k := by
    change ((k:ℝ)-n*Q)/(1-Q)≤k
    apply (div_le_iff₀ den).mpr; nlinarith only [mul_le_mul_of_nonneg_right kn.le ps.1]
  have kn' : k<n := by exact_mod_cast kn
  refine ⟨k,z,peak,⟨ki,km⟩,pos,tie,times,loc,comp,?_,?_,?_,?_⟩
  · have hd := mul_le_mul_of_nonneg_left peak.height (Nat.cast_nonneg n (α:=ℝ))
    rw [show (n:ℝ)*|physicalHeight d g z-expansion c (s g) (third g) (fourth g) d|=
      |n*physicalHeight d g z-n*expansion c (s g) (third g) (fourth g) d| by
      simp only [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n)]] at hd
    have b := (abs_sub_le B (n*physicalHeight d g z) _).trans (add_le_add comp hd)
    change |B-n*expansion c (s g) (third g) (fourth g) d|≤_
    linarith only [b]
  · have af : ((roundedSeeds B : ℕ):ℝ)≤ B+1/2 := Nat.floor_le (by linarith only [pos] : 0≤B+1/2)
    have kn1 : (k:ℝ)+1≤n := by exact_mod_cast Nat.succ_le_of_lt kn'
    exact_mod_cast (show ((roundedSeeds B : ℕ):ℝ)≤n by linarith only [af,bx,kn1])
  · exact reference_variance _ _ _ _ (by change Q≠1; linarith)
  · exact reference_approximation law hc hq Lp geom small.le k km.le pos.le (loc k maxK)

/-- The ER-center theorem for actual threshold atoms and probability measures on labelled graphs.
    The statement applies to every independent fixed-size seed law, including the uniform law. -/
theorem er_center (c q L : ℝ) (hc : 0<c) (hq : 0<q) (large : 1+16*c/q<L) :
    ∃ U V : ℝ,0<U ∧ 0<V ∧ ∀ᶠ d : ℝ in atTop, ∀ n : ℕ,d^5≤n →
    ∀ (ν : Measure ℕ) [IsProbabilityMeasure ν], ν.real {0}=0 →
      ν.real {1}=(1-c/d)/d → q≤ν.real {2} →
    ∀ (μ : Measure Bool) [IsProbabilityMeasure μ],μ.real {true}=d/n →
    let g := thresholdCDF ν
    ∃ k z, SeedCenter c q L d n g k z U V ∧
      ∀ t≤cutoff L n d,∀ a≤n,
      ∀ [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
        (θ : Measure (Finset (Fin n))) [IsProbabilityMeasure θ],(∀ᵐ S ∂θ,S.card=a) →
        let Q := bin (d/n) t g
        markedSeedVariance n t a ν μ θ=((n:ℝ)-a)*Q/(1-Q) := by
  obtain ⟨U,V,up,vp,bounds⟩ := center_bounds c q L hc hq large
  refine ⟨U,V,up,vp,?_⟩
  filter_upwards [bounds,grid_geometry c q L hc hq large] with d bound gg
  intro n hn ν _ positive one two μ _ rate
  let g := thresholdCDF ν
  have law := (threshold_law_of_atoms ν positive one two).1
  obtain ⟨k,z,all⟩ := bound n hn g law
  have geom := gg n hn g law
  refine ⟨k,z,all,?_⟩
  intro t _ a an _ _ θ _ cardinal
  have ltQ := no_marks (d/n) (div_nonneg (by linarith [geom.dn]) geom.pop.le) geom.rate t g law.zero
    (fun j => (law.support j).2)
  simpa only [rate,Nat.cast_sub an] using graph_variance n t a θ cardinal ν μ (by rw [rate]; exact ltQ.ne)

end GTAll.ERCenter
