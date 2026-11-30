import GTAll.PrescribedWindowLateStopPrice
namespace GTAll.ClockMargins
open MeasureTheory Finset Real Set GTAll.Clocks
local instance farLateSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance farLateSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- The fixed positive-margin interval up to the accessible endpoint.
The grid has O(d) points, and all three original row/seed/free-end
exponents are at least a fixed constant times n. -/
theorem original_late_far_interval {n k : ℕ} [Nonempty (Fin n)] [Nonempty (Fin (endCount k))]
    (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (zero : ν.real {0}=0) (a : ℕ) (ha : a≤Fintype.card (Fin n)) (ap : 0<a) (jp : ∀ i,0<j i)
    {u U d ρ : ℝ} (d1 : 1≤d) (un : 0≤u) (uu : u≤U) (rp : 0<ρ) (r1 : ρ≤1)
    (mass : (endCount k:ℝ)=n*d) (cap : ∀ i,(j i:ℝ)≤2*d) (thin : ν.real {1}*d≤1)
    (tolerance : 1≤ρ*n*d) (margin : ∀ t∈Icc u U,5*ρ*n*d<testDrift (k:=k) j (fun _ => ν) a t) :
    let P := inputLaw j (fun _ => ν) a ha
    let c := min (ρ^2/(8*exp (4*U)*U+2*exp (2*U))) (ρ^2/10)
    0<c ∧ P.real {w | stopped idx w∈Icc u U} ≤
      (2+4*(2+16*U/ρ))*d*exp (-c*n) := by
  intro P c
  have np : 0<(n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt (Classical.choice (inferInstance : Nonempty (Fin n))).isLt)
  have dp := zero_lt_one.trans_le d1
  have Un := un.trans uu
  have an : 0<(a:ℝ) := by exact_mod_cast ap
  have pop : (a:ℝ)≤n := by exact_mod_cast (show a≤n by simpa only [Fintype.card_fin] using ha)
  let e := ρ*n*d
  let M := (endCount k:ℝ)
  let N : ℝ := ((⌈4*(U-u)*(n*(2*d)^2)/e⌉₊+1:ℕ):ℝ)
  let V := min (n*(2*d)^2) (n*(10*d^2*hitProb U+8*d^4*(hitProb U)^2))
  let K := 8*exp (4*U)*U+2*exp (2*U)
  have ep : 0<e := by dsimp only [e]; positivity
  have kk : 0<K := by dsimp only [K]; positivity
  have cp : 0<c := lt_min (div_pos (sq_pos_of_pos rp) kk) (div_pos (sq_pos_of_pos rp) (by norm_num))
  have ev := mul_le_mul_of_nonneg_right r1 (mul_nonneg np.le dp.le)
  have small : e≤n*d := by dsimp only [e]; linarith only [ev]
  have raw := original_late_interval_exponential_price j idx ν zero a ha ap jp d1 un uu tolerance cap thin
    (fun t ht => by linarith only [margin t ht,tolerance])
  have zn := (clock_time_hit Un).1.1
  have vn : 0≤V := by dsimp only [V]; positivity
  have vv : 2*(V+2*d*e/3)≤10*n*d^2 := by
    nlinarith only [show V≤n*(2*d)^2 from min_le_left _ _,mul_le_mul_of_nonneg_left small dp.le,np,dp,
      show 0≤(n:ℝ)*d^2 by positivity]
  have vp : c*n≤e^2/(2*(V+2*d*e/3)) := by
    calc c*n ≤ ρ^2/10*n := mul_le_mul_of_nonneg_right (min_le_right _ _) np.le
         _ = e^2/(10*n*d^2) := by dsimp only [e]; field_simp; ring
         _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg e) (by positivity) vv
  have sd : c*n≤e^2/(2*a*(2*d)^2) := by
    calc c*n ≤ ρ^2/10*n := mul_le_mul_of_nonneg_right (min_le_right _ _) np.le
         _ = e^2/(10*n*d^2) := by dsimp only [e]; field_simp; ring
         _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg e) (by positivity)
           (by nlinarith only [mul_le_mul_of_nonneg_right pop (sq_nonneg d),show 0≤(n:ℝ)*d^2 by positivity])
  have fd : 2*(4*exp (4*U)*M*U+2*exp (2*U)*e/3)≤K*n*d := by
    dsimp only [M,K]; rw [mass]
    nlinarith only [mul_le_mul_of_nonneg_left small (exp_pos (2*U)).le,show 0≤exp (2*U)*n*d by positivity]
  have fp : c*n≤e^2/(2*(4*exp (4*U)*M*U+2*exp (2*U)*e/3)) := by
    calc c*n ≤ (ρ^2/K)*n := mul_le_mul_of_nonneg_right (min_le_left _ _) np.le
         _ ≤ (ρ^2/K)*n*d := le_mul_of_one_le_right (by positivity) d1
         _ = e^2/(K*n*d) := by dsimp only [e]; field_simp; ring
         _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg e) (by dsimp only [M]; positivity) fd
  have grid : N≤(2+16*U/ρ)*d := by
    have size := Nat.ceil_lt_add_one (show 0≤4*(U-u)*(n*(2*d)^2)/e from
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr uu)) (by positivity)) ep.le)
    have g : 4*(U-u)*(n*(2*d)^2)/e≤(16*U/ρ)*d := by
      calc _ ≤ 4*U*(n*(2*d)^2)/e := by gcongr; linarith only [un]
           _ = _ := by dsimp only [e]; field_simp; ring
    dsimp only [N]; push_cast; linarith only [size,g,d1]
  let b := exp (-c*n)
  have bound (s : ℝ) (le : c*n≤s) : exp (-s)≤b := by
    dsimp only [b]; apply exp_le_exp.mpr; linarith only [le]
  have vprice := bound _ vp
  have fprice := bound _ fp
  have aprice : (if a=n then 0 else exp (-(e^2)/(2*a*(2*d)^2)))≤b := by
    split_ifs
    · exact (exp_pos _).le
    · simpa only [neg_div] using bound _ sd
  have s := add_le_add (mul_le_mul_of_nonneg_left fprice (by norm_num : (0:ℝ)≤2))
    (mul_le_mul_of_nonneg_left (add_le_add vprice aprice) (by positivity : 0≤2*N))
  simp only [neg_div] at raw s
  refine ⟨cp,raw.trans (s.trans ?_)⟩
  change 2*b+2*N*(b+b)≤(2+4*(2+16*U/ρ))*d*b
  have bn : 0≤b := (exp_pos _).le
  nlinarith only [mul_le_mul_of_nonneg_right grid bn,mul_le_mul_of_nonneg_right d1 bn]
end GTAll.ClockMargins
