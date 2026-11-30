import GTAll.EnumerationLeadingDefectCost
namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.GraphPorts GTAll.Pairing
open scoped Classical

/-- The actual total expected number of loops and pairs of parallel edges
has the printed leading terms with an explicit finite error, uniformly
for all ownership maps, including unbounded maximum and isolated vertices. -/
theorem physical_defect_intensity_error {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (owner : E → V) (Δ : ℕ) (one : 1≤Δ) (many : 6≤Fintype.card E)
    (maximum : ∀ v,Fintype.card (Port owner v)≤Δ) :
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    let L : ℝ := Fintype.card E
    let T : ℝ := ∑ i : V,((Fintype.card (Port owner i)).descFactorial 2:ℝ)
    |(∫ f,loopCount owner f+parallelPairCount owner f ∂P)-(T/L)/2-(T/L)^2/4|≤6*(Δ:ℝ)^3/L := by
  intro P L T
  let A (i : V) : ℝ := (Fintype.card (Port owner i)).descFactorial 2
  let z (i : V) := Fintype.card (Port owner i)
  have t0 : 0≤T := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have zm (i : V) : (z i:ℝ)≤Δ := by exact_mod_cast maximum i
  have ap (i : V) : 0≤A i := Nat.cast_nonneg _
  have cap (i : V) : A i≤(z i:ℝ)^2 := by
    change (((z i).descFactorial 2:ℕ):ℝ)≤(z i:ℝ)^2
    exact_mod_cast Nat.descFactorial_le_pow (z i) 2
  have total : (∑ i : V,z i)=Fintype.card E := by simpa [z] using Fintype.card_congr (Equiv.sigmaFiberEquiv owner)
  have tmax : T≤L*Δ := by
    rw [show L=(∑ i : V,(z i:ℝ)) by dsimp only [L]; norm_cast; exact total.symm,sum_mul]
    apply sum_le_sum
    intro i _
    exact (cap i).trans (by rw [sq]; exact mul_le_mul_of_nonneg_left (zm i) (Nat.cast_nonneg _))
  have sqc (i : V) : A i≤(Δ:ℝ)^2 := (cap i).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (zm i) 2)
  have qmax : (∑ i,(A i)^2)≤L*(Δ:ℝ)^3 := by
    calc _ ≤ ∑ i,A i*(Δ:ℝ)^2 := sum_le_sum (fun i _ => by rw [sq (A i)]; exact mul_le_mul_of_nonneg_left (sqc i) (ap i))
         _ = T*(Δ:ℝ)^2 := (sum_mul ..).symm
         _ ≤ _ := (mul_le_mul_of_nonneg_right tmax (sq_nonneg _)).trans_eq (by ring)
  have e₁ := expected_loop_count owner
  have e₂ := expected_parallel_pairs owner
  change (∫ f,loopCount owner f ∂P)=T/(2*((Fintype.card E-1:ℕ):ℝ)) at e₁
  change (∫ f,parallelPairCount owner f ∂P)=(∑ x : OrderedDistinct V,A x.1*A x.2.val)/
    (4*((Fintype.card E-3:ℕ):ℝ)*((Fintype.card E-1:ℕ):ℝ)) at e₂
  rw [ordered_distinct_mass_eq] at e₂
  rw [integral_add Integrable.of_finite Integrable.of_finite,e₁,e₂]
  simp only [Nat.cast_sub (show 1≤Fintype.card E by omega),Nat.cast_sub (show 3≤Fintype.card E by omega),
    Nat.cast_one,Nat.cast_ofNat]
  exact leading_intensity_error (L:=L) (by dsimp only [L]; exact_mod_cast many) (by exact_mod_cast one) t0 tmax
    (sum_nonneg (fun _ _ => sq_nonneg _)) qmax
end GTAll.Enumeration
