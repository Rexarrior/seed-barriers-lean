import GTAll.EnumerationInput

namespace GTAll.Enumeration
open Filter Set Finset GTAll.GraphPorts

/-- Under the external enumeration expansion the concrete pairing simplicity
    probability has the lower bound needed for conditioning. Here D can be
    chosen as the maximum degree or a larger controlled envelope. -/
theorem lower_from_expansion (L Δ m₂ m₃ P ε C : ℝ) (Lp : 0<L) (Dp : 1≤Δ) (small : Δ^2≤L)
    (m2 : m₂∈Icc 0 (L*Δ)) (m3 : m₃∈Icc 0 (L*Δ^2)) (C0 : 0≤C)
    (eps : |ε|≤C*(Δ^3/L)) (eq : P=Real.exp (mwExponent L m₂ m₃+ε)) :
    Real.exp (-(C+5/3)*Δ^2)≤P := by
  have error := (abs_le.mp (expanded_log_error Lp Dp m2 m3 C0 eps eq)).1
  have ν0 := div_nonneg m2.1 Lp.le
  have ν : m₂/L≤Δ := (div_le_iff₀ Lp).mpr (m2.2.trans_eq (mul_comm _ _))
  have νsq := pow_le_pow_left₀ ν0 ν 2
  have ds : Δ≤Δ^2 := by nlinarith [mul_nonneg (by linarith : 0≤Δ) (sub_nonneg.mpr Dp)]
  have rem : Δ^4/L≤Δ^2 := (div_le_iff₀ Lp).mpr (by nlinarith [mul_le_mul_of_nonneg_left small (sq_nonneg Δ)])
  have bound := mul_le_mul_of_nonneg_left rem (show 0≤C+11/12 by linarith)
  have pos : 0<P := eq ▸ Real.exp_pos _
  rw [←Real.exp_log pos]
  exact Real.exp_le_exp.mpr (by linarith)

theorem asymptotic_lower (D : ℕ → PairingInstance)
    (positive : ∀ᶠ i in atTop,0<(D i).total ∧ 1≤(D i).maximum ∧ ((D i).maximum:ℝ)^2≤(D i).total)
    (external : Expanded D) : ∃ C : ℝ,0<C ∧ ∀ᶠ i in atTop,Real.exp (-C*((D i).maximum:ℝ)^2)≤(D i).simpleMass := by
  obtain ⟨C,hC,exp⟩ := external
  refine ⟨C+5/3,by linarith,?_⟩
  filter_upwards [positive,exp] with i hp hi
  obtain ⟨ε,err,id⟩ := hi
  exact lower_from_expansion _ _ _ _ _ _ _ hp.1 (by exact_mod_cast hp.2.1) hp.2.2
    (by simpa only [pow_one] using factorial_sum_range (D i) 1) (factorial_sum_range (D i) 2)
    hC (by simpa only [mul_div_assoc] using err) id

theorem degree_total (d : PairingInstance) : (∑ i,d.degree i)=2*d.pairs := by
  simpa [PairingInstance.degree] using Fintype.card_congr (Equiv.sigmaFiberEquiv d.owner)

theorem enumeration_regime (D : ℕ → PairingInstance) (mx : ∀ᶠ i in atTop,1≤(D i).maximum)
    (growth : Tendsto (fun i => ((D i).maximum:ℝ)^3/(D i).total) atTop (nhds 0)) :
    ∀ᶠ i in atTop,0<(D i).total ∧ 1≤(D i).maximum ∧ ((D i).maximum:ℝ)^2≤(D i).total := by
  have small := growth.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [mx,small] with i hi lim
  let d := D i
  have maxsum : d.maximum≤2*d.pairs := by
    rw [←degree_total]
    exact Finset.sup_le (fun j hj => Finset.single_le_sum (fun k _ => Nat.zero_le (d.degree k)) hj)
  have p : 0<(2*d.pairs:ℕ) := lt_of_lt_of_le Nat.zero_lt_one (hi.trans maxsum)
  have total : 0<d.total := by dsimp [PairingInstance.total]; exact_mod_cast p
  have x : (1:ℝ)≤d.maximum := by exact_mod_cast hi
  have cube : (d.maximum:ℝ)^3<d.total := by
    have := (div_lt_iff₀ total).mp lim; linarith
  refine ⟨total,hi,?_⟩
  nlinarith [mul_le_mul_of_nonneg_left x (sq_nonneg (d.maximum:ℝ))]

/-- Both probability conclusions on actual graph spaces reduce to the single
    external source lemma under exactly the required sparsity regime. -/
theorem simplicity_from_mw51 (external : McKayWormald51) (D : ℕ → PairingInstance)
    (mx : ∀ᶠ i in atTop,1≤(D i).maximum)
    (growth : Tendsto (fun i => ((D i).maximum:ℝ)^3/(D i).total) atTop (nhds 0)) :
    (∃ C : ℝ,0≤C ∧ ∀ᶠ i in atTop,
      let d := D i
      let ν := d.factorialSum 2/d.total
      |Real.log d.simpleMass+ν/2+ν^2/4|≤C*(d.maximum:ℝ)^4/d.total) ∧
    (∃ C : ℝ,0<C ∧ ∀ᶠ i in atTop,Real.exp (-C*((D i).maximum:ℝ)^2)≤(D i).simpleMass) := by
  have hl := enumeration_regime D mx growth
  have src := external D mx growth
  exact ⟨simplicity_from_expansion D (hl.mono (fun _ h => ⟨h.1,h.2.1⟩)) src,asymptotic_lower D hl src⟩

theorem initial_simple_from_mw51 (external : McKayWormald51) (D : ℕ → PairingInstance)
    (mx : ∀ᶠ i in atTop,1≤(D i).maximum)
    (growth : Tendsto (fun i => ((D i).maximum:ℝ)^3/(D i).total) atTop (nhds 0))
    (d : ℕ → ℝ) {A : ℝ} (Apos : 0<A) (env : ∀ᶠ i in atTop,((D i).maximum:ℝ)≤A*d i) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ i in atTop,Real.exp (-C*(d i)^2)≤(D i).simpleMass := by
  obtain ⟨C,cpos,lower⟩ := (simplicity_from_mw51 external D mx growth).2
  refine ⟨C*A^2,by positivity,?_⟩
  filter_upwards [env,lower] with i cap bound
  apply le_trans (Real.exp_le_exp.mpr ?_) bound
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg _) cap 2
  rw [mul_pow] at sq
  linarith [mul_le_mul_of_nonneg_left sq cpos.le]

end GTAll.Enumeration
