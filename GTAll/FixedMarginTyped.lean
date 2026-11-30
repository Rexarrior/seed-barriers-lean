import GTAll.GraphSizeNesting
import GTAll.ClockDriftTests
import GTAll.ClockErrLimit

namespace GTAll.ClockMargins
open Filter Finset MeasureTheory GTAll.TypedMargin GTAll.Clocks GTAll.Prescribed GTAll.ERCenter GTAll.Endpoints GTAll.GraphPorts GTAll.ERFixedMargin
open scoped Topology
set_option autoImplicit false

noncomputable def passageError (A c n d : ℝ) := A*(1+d^2)*(1+Real.log d)*Real.exp (-c*(n/d^5))

noncomputable def terminalMiss {n : ℕ} (deg : Fin n → ℕ) (ν : Fin n → Measure ℕ) (β : ℝ) :=
    (∑ i,((marksLaw (deg i) (clockTime β)).prod (ν i)).real {w | w.1<w.2})/(n:ℝ)

noncomputable def terminalTwo {n : ℕ} (deg : Fin n → ℕ) (ν : Fin n → Measure ℕ) (β : ℝ) :=
    (∑ i,(ν i).real {2}*(marksLaw (deg i) (clockTime β)).real (Set.Ici 2))/(n:ℝ)

def FixedConclusions {n k : ℕ} {deg : Fin n → ℕ} (ν : Fin n → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i)))
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    [Fintype (DegreeGraphs (fun e => (idx e).1))] [Nonempty (DegreeGraphs (fun e => (idx e).1))]
    [MeasurableSpace (DegreeGraphs (fun e => (idx e).1))] [DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx e).1))]
    (d γ β A B C c : ℝ) := ∀ (a : ℕ) (ha : a≤Fintype.card (Fin n)),
    let P := graphLaw deg ν idx a ha
    let T := fun w : (Finset (Fin n) × (Fin n → ℕ)) × DegreeGraphs (fun e => (idx e).1) =>
      ((graphTerminal w.2.val w.1.2 w.1.1).card:ℝ)
    ((a:ℝ)≤(1-γ)*n*A →
      P.real {w | B*n/d^3<T w}≤Real.exp (96*d^2)*(passageError C c n d+Real.exp (-(n/d^3)))) ∧
    ((1+γ)*n*A≤a →
      P.real {w | n*terminalMiss deg ν β+(n:ℝ)^(2/3:ℝ)<(n:ℝ)-T w ∨ T w<n*terminalTwo deg ν β-(n:ℝ)^(2/3:ℝ)}≤
        Real.exp (96*d^2)*(passageError C c n d+2*Real.exp (-2*(n:ℝ)^(1/3:ℝ))))

/-- The conditional law is the uniform labelled simple graph of the exact degree
    list, independently of the threshold rows and of a uniform seed set of
    each fixed size. An arbitrary port indexing implements the physical clocks. -/
theorem typed_fixed_margins (q γ β C C₁ b₀ b₁ k₀ k₁ : ℝ)
    (gp : 0<γ) (g1 : γ≤1) (bp : 0<β) (b1 : β<1) (bq : β<q)
    (lo : 0<b₀) (hi : 0<b₁) (kl : 0<k₀) (kh : 0<k₁)
    (d : ℕ → ℝ) (growth : Tendsto d atTop atTop)
    (sparse : Tendsto (fun n : ℕ => d n^7/(n:ℝ)) atTop (𝓝 0)) :
    ∃ B C₀ c : ℝ,0<B ∧ 0<C₀ ∧ 0<c ∧ ∀ᶠ n : ℕ in atTop,∀ [Nonempty (Fin n)] (k : ℕ) [Nonempty (Fin (endCount k))]
    [MeasurableSpace (Finset (Fin n))] [DiscreteMeasurableSpace (Finset (Fin n))]
    (deg : Fin n → ℕ) (ν : Fin n → Measure ℕ) [∀ i,IsProbabilityMeasure (ν i)]
    (idx : Fin (endCount k) ≃ (Σ i,Fin (deg i)))
    [Fintype (DegreeGraphs (fun e => (idx e).1))] [Nonempty (DegreeGraphs (fun e => (idx e).1))]
    [MeasurableSpace (DegreeGraphs (fun e => (idx e).1))] [DiscreteMeasurableSpace (DegreeGraphs (fun e => (idx e).1))],
    mean (fun i => (deg i:ℝ))=d n → (∀ i,|(deg i:ℝ)-d n|≤C*Real.sqrt (d n)) →
    (∀ i,(ν i).real {0}=0) → (∀ i,(ν i).real {1}≤C₁/d n) → q≤mean (fun i => (ν i).real {2}) →
    let b := typedB deg (d n) (fun i => thresholdCDF (ν i))
    let K := typedK deg (d n) (fun i => thresholdCDF (ν i))
    Bands b₀ b₁ k₀ k₁ (d n) b K →
    FixedConclusions ν idx (d n) γ β (b^2/(2*K)) B C₀ c ∧
      mean (fun i => (ν i).real {2})-2*(1+d n)*Real.exp (-(β/4*d n))≤terminalTwo deg ν β := by
  let Cmax := max C₁ 0
  have Cp : 0≤Cmax := le_max_right _ _
  obtain ⟨L,ε,ρ,Lp,εp,rp,drifts⟩ := physical_drift_tests q β γ C b₀ b₁ k₀ k₁ bp bq b1 gp g1 lo hi kl kh
  let u := b₀^2/(2*k₁)
  let v := b₁^2/(2*k₀)
  let Bₛ := 2*v+1
  have up : 0<u := by dsimp [u]; positivity
  have vp : 0<v := by dsimp [v]; positivity
  have Bs : 0<Bₛ := by dsimp [Bₛ]; positivity
  obtain ⟨C₀,c,cc,cp,passage⟩ := physical_passage L ε β ρ Bₛ Cmax Lp bp b1 rp Bs Cp
  let B := Bₛ+earlyCoefficient Cmax L
  have Bp : 0<B := by
    dsimp [B,earlyCoefficient]
    have e : 0≤Real.exp 1-1 := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
    positivity
  refine ⟨B,C₀,c,Bp,cc,cp,?_⟩
  filter_upwards [growth.eventually drifts,growth.eventually passage,growth.eventually (reference_sizes u v γ up gp g1),
    growth.eventually (original_initial_mass C),growth.eventually (degree_band C),
    growth.eventually (typed_shortfall_eventually C bp b1.le),sparse.eventually (gt_mem_nhds zero_lt_one),
    eventually_ge_atTop (1:ℕ)] with n drift pass ref simple band shortfall sparse' n1
  intro _ k _ _ _ deg ν _ idx _ _ _ _ avg env zero one two
  dsimp only
  let b := typedB deg (d n) (fun i => thresholdCDF (ν i))
  let K := typedK deg (d n) (fun i => thresholdCDF (ν i))
  let A := b^2/(2*K)
  let t := clockTime (b/K)
  let βt := clockTime β
  intro bands
  have d1 : 1≤d n := by linarith only [band.1]
  have dp : 0<d n := by linarith
  have hn : 0<n := by omega
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have pop := (pow_le_pow_right₀ d1 (by decide : 5≤7)).trans ((div_lt_one np).mp sparse').le
  have degpos (i) : 0<deg i := by exact_mod_cast (show (0:ℝ)<deg i by linarith only [(band.2 _ (env i)).1,dp])
  have caps (i) := (band.2 _ (env i)).2
  have total := Fintype.card_congr idx
  simp only [Fintype.card_fin,Fintype.card_sigma] at total
  have mass : (endCount k:ℝ)=n*d n := by
    have sum : (∑ i,(deg i:ℝ))=(n:ℝ)*d n := by
      unfold mean at avg; rw [Fintype.card_fin] at avg
      calc
        _ = (n:ℝ)*((n:ℝ)⁻¹*(∑ i,(deg i:ℝ))) := by field_simp
        _ = n*d n := by rw [avg]
    rw [total,Nat.cast_sum,sum]
  have positive (i) : ∀ᵐ j ∂ν i,0<j := by
    rw [ae_iff]; change ν i {j | ¬0<j}=0
    rw [show {j : ℕ | ¬0<j}={0} by ext j; simp]
    exact ((ENNReal.toReal_eq_zero_iff _).mp (zero i)).resolve_right (measure_ne_top _ _)
  have ones (i) := (one i).trans (div_le_div_of_nonneg_right (le_max_left C₁ 0) dp.le)
  have lower := simple _ n k (endCount_eq k) mass ((pow_le_pow_right₀ d1 (by decide : 2≤5)).trans pop) deg idx env
  rw [neg_mul] at lower
  have bounds := seed_scale bands dp lo kl
  let aLo := lowerReference (n*A) γ
  let aHi := upperReference (n*A) γ
  obtain ⟨am,ap,amN,apN,small,large,smB,lgB,targetsL,targetsH⟩ := ref n A pop bounds.1 bounds.2.1
  have hm : aLo≤Fintype.card (Fin n) := by simpa using amN
  have hp : aHi≤Fintype.card (Fin n) := by simpa using apN
  obtain ⟨time,param,exposure,sign⟩ := drift.2.2 n k deg ν avg mass env zero two bands
  have first := (pass n k deg ν idx aLo hm pop mass degpos caps ones positive am smB drift.1 drift.2.1).1 _ time ((sign aLo).1 small)
  obtain ⟨e,m,l⟩ := (sign aHi).2 large
  have last := (pass n k deg ν idx aHi hp pop mass degpos caps ones positive ap lgB drift.1 drift.2.1).2 e m l
  have near := lower_graph_tail deg ν idx aLo hm am degpos d1 time.1 Cp exposure caps zero ones first
  have far := upper_graph_tail deg ν idx aHi hp ap degpos (Real.rpow_pos_of_pos np (2/3)) last
  rw [endpoint_exponent np] at far
  have rate := clock_beta_parameter bp.le b1
  haveI : IsProbabilityMeasure (lifetime.map (expired βt)) := isProbabilityMeasure_map (expired_measurable _).aemeasurable
  have theta := shortfall n hn deg env ν (lifetime.map (expired βt)) rate.2
  have meansMiss : n*terminalMiss deg ν β=(∑ i,((marksLaw (deg i) βt).prod (ν i)).real {w | w.1<w.2}) := by dsimp [terminalMiss,βt]; field_simp
  have meansTwo : n*terminalTwo deg ν β=(∑ i,(ν i).real {2}*(marksLaw (deg i) βt).real (Set.Ici 2)) := by dsimp [terminalTwo,βt]; field_simp
  refine ⟨?_,?_⟩
  · intro a ha
    have shift : (aLo:ℝ)+earlyCoefficient Cmax L*(n/(d n)^3)≤B*n/(d n)^3 := by
      have den := div_le_div_of_nonneg_left (mul_nonneg Bs.le np.le) (pow_pos dp 3) (pow_le_pow_right₀ d1 (by decide : 3≤4))
      dsimp [B]; linarith only [smB,den,show (Bₛ+earlyCoefficient Cmax L)*n/(d n)^3=Bₛ*n/(d n)^3+earlyCoefficient Cmax L*(n/(d n)^3) by ring]
    constructor
    · intro low
      apply ((graph_size_nesting ν idx (targetsL a low) ha hm (B*n/(d n)^3) 0 0).1).trans
      apply (measureReal_mono (fun w h => shift.trans_lt h)).trans
      exact decondition_tail lower measureReal_nonneg near
    · intro high
      rw [meansMiss,meansTwo]
      apply ((graph_size_nesting ν idx (targetsH a high) hp ha 0 _ _).2).trans
      exact decondition_tail lower measureReal_nonneg far
  · simpa only [GTAll.Prescribed.mean,Fintype.card_fin,terminalTwo,marksLaw,βt,div_eq_inv_mul] using theta
end GTAll.ClockMargins
