import GTAll.PrescribedLatePhysicalExponents

namespace GTAll.ClockMargins
open MeasureTheory Real Set Finset GTAll.Clocks GTAll.ClockQueue
open scoped Classical
local instance comparisonSeedSpace (n : ℕ) : MeasurableSpace (Finset (Fin n)) := ⊤
local instance comparisonSeedDiscrete (n : ℕ) : DiscreteMeasurableSpace (Finset (Fin n)) := ⟨fun _ => trivial⟩

/-- The original joint input law of stopped physical clocks on a truncated
dyadic interval. Margins are measured on that interval; the three
denominators and the number of grid points are those of the clock proof. -/
theorem late_original_interval_at_bridge {n k : ℕ} [Nonempty (Fin n)] [Nonempty (Fin (endCount k))]
    (j : Fin n → ℕ) (idx : Fin (endCount k) ≃ (Σ i,Fin (j i))) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (zero : ν.real {0}=0) (a : ℕ) (ha : a≤Fintype.card (Fin n)) (apos : 0<a) (jp : ∀ i,0<j i)
    {h r d K ρ C : ℝ} (d1 : 1≤d) (hp : 0<h) (hr : h≤r) (right : r≤2*h)
    (kp : 0<K) (rp : 0<ρ) (small : ρ≤1) (c1 : 1≤C) (degree : K≤C*d^2)
    (cap : ∀ i,(j i:ℝ)≤2*d) (thin : ν.real {1}*d≤1) :
    let e := ρ*n*d*K*h^2
    let P := inputLaw j (fun _ => ν) a ha
    let N := ⌈4*(r-h)*(n*(2*d)^2)/e⌉₊+1
    let V := n*K^2*h^3/(1+d^2*h)
    let A := (n:ℝ)^2*K^2*h^4/a
    let W := n*d*K^2*h^3/(1+K*h)
    1≤e → (∀ u∈Icc h r,4*e+1<testDrift (k:=k) j (fun _ => ν) a u) →
      P.real {w | stopped idx w∈Icc h r}≤
        2*exp (-(ρ^2/(36*exp (4*r))*W))+
        2*N*(exp (-(ρ^2/(100+4*C)*V))+exp (-(ρ^2/8*A))) := by
  intro e P N V A W ep margin
  have np : 0<(n:ℝ) := by
    have positive : 0<n := by simpa only [Fintype.card_fin] using (Fintype.card_pos : 0<Fintype.card (Fin n))
    exact_mod_cast positive
  have total : (endCount k:ℝ)≤2*(n:ℝ)*d := by
    have count : endCount k=∑ i,j i := by simpa only [Fintype.card_fin,Fintype.card_sigma] using Fintype.card_congr idx
    rw [count,Nat.cast_sum]
    exact (sum_le_sum fun i _ => cap i).trans_eq (by simp; ring)
  have priced := late_physical_exponents np (zero_lt_one.trans_le d1) kp hp (hp.le.trans hr) right
    (Nat.cast_nonneg _) total (by exact_mod_cast apos : 0<(a:ℝ)) rp small c1 degree
  obtain ⟨v,se,w⟩ := priced
  have old := original_late_interval_exponential_price j idx ν zero a ha apos jp d1 hp.le hr ep cap thin margin
  apply old.trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    rw [neg_div]; exact neg_le_neg w
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add
    · apply exp_le_exp.mpr; rw [neg_div]; exact neg_le_neg v
    · split_ifs
      · exact exp_nonneg _
      · apply exp_le_exp.mpr; rw [neg_div]; exact (congrArg Neg.neg se).symm.le

end GTAll.ClockMargins
