import GTAll.CubicERTiles
import GTAll.ThreeIntervals

namespace GTAll.CubicPassage

open GTAll.ERFixedMargin Finset MeasureTheory GTAll.Marks GTAll.HitTimes GTAll.ERCenter GTAll.Rows Set

variable {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
set_option autoImplicit false

private theorem cubic_total {N d L r ρ f : ℝ} (np : 0<N) (d1 : 1≤d) (fp : 0<f) :
    16*(L+L^2/2)/r^2*d^4/N+32/ρ^2*((32/31)*d^4/(N*L^5)+(16/15)*d^4/(N*L^4))+32/f^2/N≤
      (16*(L+L^2/2)/r^2+32/ρ^2*((32/31)/L^5+(16/15)/L^4)+32/f^2)*d^4/N := by
  have b := one_le_pow₀ (n:=4) d1
  linear_combination (32/f^2/N)*b

/-- Deterministic cover at integer test ranks. All suprema use the same
    physical tape, and floor/ceiling boundaries can belong to either tile. -/
theorem cubic_three_intervals (S : Finset V) (ν : Measure ℕ) (μ : Measure Bool)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {d L r ρ f ε β : ℝ}
    (d1 : 1≤d) (lp : 0<L) (rp : 0<r) (pp : 0<ρ) (fp : 0<f) (bp : 0≤β)
    (zero : thresholdCDF ν 0=0) (one : thresholdCDF ν 1≤1/d) (rate : μ.real {true}=d/(Fintype.card V:ℝ))
    (early : ∀ k≤⌊(Fintype.card V:ℝ)*(L/d^2)⌋₊,r*Fintype.card V/d^3<meanLine S ν μ k)
    (mid : ∀ k : ℕ,L/d^2≤(k:ℝ)/Fintype.card V → (k:ℝ)/Fintype.card V≤ε/d →
      ρ*Fintype.card V*d^3*((k:ℝ)/Fintype.card V)^3<meanLine S ν μ k)
    (late : ∀ k : ℕ,ε/d≤(k:ℝ)/Fintype.card V → (k:ℝ)/Fintype.card V≤β →
      f*Fintype.card V/2<meanLine S ν μ k) :
    let N := (Fintype.card V:ℝ)
    ((Measure.pi (fun _ : V => ν)).prod (innovationLaw m V μ)).real
       {w | ∃ k≤⌊β*N⌋₊,S.card+lastingCount S w.1 (fullTape S w.1 w.2) k≤k}≤
      (16*(L+L^2/2)/r^2+32/ρ^2*((32/31)/L^5+(16/15)/L^4)+32/f^2)*d^4/N := by
  classical
  let N := (Fintype.card V:ℝ)
  let P := (Measure.pi (fun _ : V => ν)).prod (innovationLaw m V μ)
  have Np : 0<N := by dsimp [N]; positivity
  have dp : 0<d := by linarith
  let step := fun j : ℕ => L/d^2*2^j
  obtain ⟨J,tiles⟩ := finite_doubling (β:=β) (div_pos lp (pow_pos dp 2))
  let A := {w : (V → ℕ) × Innovations m V | ∃ k≤⌊N*(L/d^2)⌋₊,r*N/d^3< |centeredCount S ν μ k w|}
  let B := fun j : Fin J => {w : (V → ℕ) × Innovations m V | ∃ k≤⌊N*(2*step j)⌋₊,ρ*N*d^3*(step j)^3< |centeredCount S ν μ k w|}
  let C := {w : (V → ℕ) × Innovations m V | ∃ k,f*N/2< |centeredCount S ν μ k w|}
  have inc : {w : (V → ℕ) × Innovations m V | ∃ k≤⌊β*N⌋₊,S.card+lastingCount S w.1 (fullTape S w.1 w.2) k≤k}⊆
      (A ∪ (⋃ j,B j)) ∪ C := by
    rintro w ⟨k,hk,z⟩
    let y := (k:ℝ)/N
    have y0 : 0≤y := div_nonneg (Nat.cast_nonneg _) Np.le
    have yβ : y≤β := (div_le_iff₀ Np).mpr ((show (k:ℝ)≤(⌊β*N⌋₊:ℕ) by exact_mod_cast hk).trans (Nat.floor_le (mul_nonneg bp Np.le)))
    have low := sub_nonpos.mpr (show (S.card:ℝ)+(lastingCount S w.1 (fullTape S w.1 w.2) k:ℝ)≤k by exact_mod_cast z)
    rw [count_split] at low
    have detect {x : ℝ} (drift : x<meanLine S ν μ k) : x< |centeredCount S ν μ k w| :=
      (by linarith only [low,drift] : x< -centeredCount S ν μ k w).trans_le (neg_le_abs _)
    by_cases initial : y≤L/d^2
    · have h : k≤⌊N*(L/d^2)⌋₊ := by
        apply Nat.le_floor
        convert (div_le_iff₀ Np).mp initial using 1; ring
      exact Or.inl (Or.inl ⟨k,h,detect (early k h)⟩)
    by_cases endrange : ε/d≤y
    · exact Or.inr ⟨k,detect (late k endrange yβ)⟩
    obtain ⟨j,lt,lo,hi⟩ := tiles y ⟨(lt_of_not_ge initial).le,yβ⟩
    have hpos : 0≤step j := by dsimp [step]; positivity
    have time : k≤⌊N*(2*step j)⌋₊ := by
      apply Nat.le_floor
      apply ((div_lt_iff₀ Np).mp (show y<2*step j by dsimp [step]; rw [pow_succ (2:ℝ) j] at hi; nlinarith only [hi])).le.trans_eq
      ring
    have power := pow_le_pow_left₀ hpos lo 3
    have drift := mid k (lt_of_not_ge initial).le (lt_of_not_ge endrange).le
    exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨j,lt⟩,k,time,
      detect ((mul_le_mul_of_nonneg_left power (by positivity : 0≤ρ*N*d^3)).trans_lt drift)⟩))
  have sum := (measureReal_union_le (μ:=P) (A ∪ ⋃ j,B j) C).trans (add_le_add_right (measureReal_union_le A (⋃ j,B j)) _)
  exact (measureReal_mono inc).trans (sum.trans ((add_le_add (add_le_add
    (cubic_er_early S ν μ dp lp rp zero one rate)
    (cubic_er_tiles S ν μ dp lp pp zero one rate J)) (late_probability S ν μ fp)).trans (cubic_total (r:=r) Np d1 fp)))

end GTAll.CubicPassage
