import GTAll.PrescribedLateGridCover
namespace GTAll.ClockMargins
open MeasureTheory Real Set Finset GTAll.Clocks
local instance curvedLateSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance curvedLateSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- Price the whole first late interval up to the local curvature endpoint
with the same Ψ=nK²h₀³, even if the Gaussian comparison starts later than h₀.
The margin and tolerance here refer to the original physical drift. -/
theorem original_late_curved_interval {n k : ℕ} [Nonempty (Fin n)] [Nonempty (Fin (endCount k))]
    (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (zero : ν.real {0}=0) (a : ℕ) (ha : a≤Fintype.card (Fin n)) (apos : 0<a) (jp : ∀ i,0<j i)
    {s h₀ u U d K ρ lo : ℝ} (d1 : 1≤d) (loP : 0<lo) (kp : 0<K)
    (h0 : 0<h₀) (starts : h₀≤s) (small : d^2*h₀≤1) (up : u≤U)
    (enough : 1≤(n:ℝ)*s) (top : u≤s*n) (seed : (a:ℝ)≤n*s)
    (lower : lo*d^2≤K) (upper : K≤4*d^2) (rp : 0<ρ) (r1 : ρ≤1)
    (cap : ∀ i,(j i:ℝ)≤2*d) (thin : ν.real {1}*d≤1)
    (tolerance : 1≤ρ*n*d*K*s^2)
    (margin : ∀ t∈Icc s u,5*ρ*n*d*K*t^2<testDrift (k:=k) j (fun _ => ν) a t) :
    let P := inputLaw j (fun _ => ν) a ha
    let c := min (ρ^2/(288*exp (4*U))) (min (ρ^2/232) (ρ^2/16))
    let Ψ := n*K^2*h₀^3
    0<c ∧ P.real {w | stopped idx w∈Icc s u}≤(2+4*(2+16/(ρ*lo)))*(n:ℝ)^2*exp (-c*Ψ) := by
  classical
  intro P c Ψ
  have n1 : (1:ℝ)≤n := by exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_lt_of_lt (Classical.choice (inferInstance : Nonempty (Fin n))).isLt))
  have np := zero_lt_one.trans_le n1
  have dp := zero_lt_one.trans_le d1
  have ap : 0<(a:ℝ) := by exact_mod_cast apos
  have cp : 0<c := by dsimp only [c]; positivity
  have sp := h0.trans_le starts
  have Ψp : 0<Ψ := by dsimp only [Ψ]; positivity
  let grid := 2+16/(ρ*lo)
  let cost := exp (-c*Ψ)
  have costN : 0≤cost := (exp_pos _).le
  refine ⟨cp,?_⟩
  apply (uniform_doubling_interval_price P (stopped idx) n sp top (by positivity : 0≤(2+4*grid)*n*cost) ?_).trans_eq
  · dsimp only [grid,cost]; ring
  intro h band
  let r := min (2*h) u
  have hp := sp.trans_le band.1
  have hr : h≤r := le_min (by linarith only [hp]) band.2
  have lr : r≤2*h := min_le_left _ _
  have ru : r≤U := (min_le_right _ _).trans up
  have gridCount := late_dyadic_grid_card n1 d1 loP hp rp hr lr lower
    (enough.trans (mul_le_mul_of_nonneg_left band.1 np.le))
  let N : ℝ := ((⌈4*(r-h)*(n*(2*d)^2)/(ρ*n*d*K*h^2)⌉₊+1:ℕ):ℝ)
  change N≤grid*n at gridCount
  have Nn : 0≤N := Nat.cast_nonneg _
  let V := n*K^2*h^3/(1+d^2*h)
  let A := (n:ℝ)^2*K^2*h^4/a
  let W := n*d*K^2*h^3/(1+K*h)
  obtain ⟨v,aPay,w⟩ := late_three_exponents np dp kp ap h0 (starts.trans band.1) small
    (seed.trans (mul_le_mul_of_nonneg_left band.1 np.le)) (by norm_num : (1:ℝ)≤4) upper
  change Ψ/2≤V at v
  change V≤A at aPay
  change d/4*V≤W at w
  have vn : 0≤V := (half_pos Ψp).le.trans v
  have w8 : Ψ/8≤W := by nlinarith only [v,w,mul_le_mul_of_nonneg_right d1 vn]
  have eU := exp_pos (4*U)
  have er := exp_pos (4*r)
  have re := exp_le_exp.mpr (mul_le_mul_of_nonneg_left ru (by norm_num : (0:ℝ)≤4))
  have wc : c*Ψ≤ρ^2/(36*exp (4*r))*W := by
    calc c*Ψ ≤ ρ^2/(288*exp (4*U))*Ψ := mul_le_mul_of_nonneg_right (min_le_left _ _) Ψp.le
         _ = ρ^2/(36*exp (4*U))*(Ψ/8) := by ring
         _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
           (mul_le_mul_of_nonneg_left re (by norm_num : (0:ℝ)≤36))) w8 (by positivity) (by positivity)
  have vc : c*Ψ≤ρ^2/(100+4*(4:ℝ))*V := by
    calc c*Ψ ≤ ρ^2/232*Ψ := mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) Ψp.le
         _ = (ρ^2/(100+4*(4:ℝ)))*(Ψ/2) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left v (by positivity)
  have ac : c*Ψ≤ρ^2/8*A := by
    calc c*Ψ ≤ ρ^2/16*Ψ := mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) Ψp.le
         _ = ρ^2/8*(Ψ/2) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (v.trans aPay) (by positivity)
  have scale : 0≤ρ*n*d*K := by positivity
  have te := tolerance.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sp.le band.1 2) scale)
  have raw := late_original_interval_at_bridge j idx ν zero a ha apos jp d1 hp hr lr kp rp r1
    (by norm_num : (1:ℝ)≤4) upper cap thin te (by
      intro t ht
      have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ht.1 2) scale
      have drift := margin t ⟨band.1.trans ht.1,ht.2.trans (min_le_right _ _)⟩
      linarith only [te,q,drift])
  have summed := add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg wc)) (by norm_num : (0:ℝ)≤2))
    (mul_le_mul_of_nonneg_left (add_le_add (exp_le_exp.mpr (neg_le_neg vc)) (exp_le_exp.mpr (neg_le_neg ac))) (by positivity : 0≤2*N))
  apply raw.trans (summed.trans ?_)
  rw [←neg_mul] 
  change 2*cost+2*N*(cost+cost)≤(2+4*grid)*n*cost
  nlinarith only [mul_le_mul_of_nonneg_right gridCount costN,mul_le_mul_of_nonneg_right n1 costN]
end GTAll.ClockMargins
