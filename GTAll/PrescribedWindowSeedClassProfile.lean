import GTAll.PrescribedWindowSeedClassVariance
import GTAll.SeedProfile

namespace GTAll.Clocks
open MeasureTheory Finset GTAll.Quenched Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
local instance classProfileSeedSpace : MeasurableSpace (Finset V) := ⊤
local instance classProfileSeedDiscrete : DiscreteMeasurableSpace (Finset V) := ⟨fun _ => trivial⟩

/-- Regroup the actual conditional mean by the occupied degree classes. The class weights are the real original-clock inactive means. -/
theorem physical_seed_class_center (j : V → ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (a : ℕ) (S : Finset V) (u : ℝ) :
    let K := univ.image j
    let O k := univ.filter (fun i => j i=k)
    let μ (k : ℕ) := ∫ w,inactiveEnds k u w ∂clockRowLaw k ν
    let θ := a/(Fintype.card V:ℝ)
    inactiveProfile j (fun _ => ν) S u-meanProfile j (fun _ => ν) a u =
      -(∑ k∈K,(((S∩O k).card:ℝ)-θ*(O k).card)*μ k) := by
  intro K O μ θ
  have group (T : Finset V) : (∑ i∈T,μ (j i))=∑ k∈K,((T∩O k).card:ℝ)*μ k := by
    have mapsto (i : V) (_ : i∈T) : j i∈K := mem_image_of_mem _ (mem_univ i)
    rw [←sum_fiberwise_of_maps_to' mapsto μ]
    apply sum_congr rfl
    intro k _
    have eq : T.filter (fun i => j i=k)=T∩O k := by ext i; simp [O]
    simp [eq,nsmul_eq_mul]
  rw [complement_profile]
  change ((∑ i,μ (j i))-(∑ i∈S,μ (j i)))-(1-θ)*(∑ i,μ (j i))=_
  rw [group univ,group S]
  simp only [univ_inter,sub_mul,sum_sub_distrib,mul_assoc,←mul_sum]
  ring

/-- First seed estimate of eq:pw-seed, under sampling without replacement,
simultaneously over the closed clock horizon, including zero and full seed budgets. -/
theorem physical_seed_class_maximum (j : V → ℕ) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (a : ℕ) (ha : a≤Fintype.card V) {Δ r : ℝ} (cap : ∀ i,(j i:ℝ)≤Δ) (rn : 0≤r) :
    (∫ S : Finset V,⨆ t : Set.Icc (0:ℝ) r,
       |inactiveProfile j (fun _ => ν) S t.val-meanProfile j (fun _ => ν) a t.val|^2 ∂seeds a ha)
       ≤ Δ^2*(univ.image j).card*a := by
  classical
  letI : Nonempty (Set.Icc (0:ℝ) r) := ⟨⟨0,le_rfl,rn⟩⟩
  let K := univ.image j
  let O (k : ℕ) := univ.filter (fun i => j i=k)
  let θ := a/(Fintype.card V:ℝ)
  let C (S : Finset V) (k : ℕ) := ((S∩O k).card:ℝ)-θ*(O k).card
  let A := Δ^2*(K.card:ℝ)
  have posA : 0≤A := by dsimp [A]; positivity
  have price (k : ℕ) : (∫ S : Finset V,(C S k)^2 ∂seeds a ha)≤θ*(O k).card :=
    seed_class_quadratic_price a ha (O k)
  have total : (∑ k∈K,((O k).card:ℝ))=Fintype.card V := by
    exact_mod_cast (card_eq_sum_card_image j univ).symm.trans (card_univ)
  have bound (S : Finset V) (t : Set.Icc (0:ℝ) r) :
      |inactiveProfile j (fun _ => ν) S t.val-meanProfile j (fun _ => ν) a t.val|^2≤
        A*(∑ k∈K,(C S k)^2) := by
    let Y (k : ℕ) := ∫ w,inactiveEnds k t.val w ∂clockRowLaw k ν
    have sq (k : ℕ) (h : k∈K) : (Y k)^2≤Δ^2 := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      have y := row_mean_range j (fun _ => ν) t.val i
      exact pow_le_pow_left₀ y.1 (y.2.trans (cap i)) 2
    rw [physical_seed_class_center j ν a S t.val,abs_neg,sq_abs]
    change (∑ k∈K,C S k*Y k)^2≤_
    apply (sum_mul_sq_le_sq_mul_sq K (C S) Y).trans
    have weight := mul_le_mul_of_nonneg_left (sum_le_sum sq)
      (sum_nonneg (s:=K) (fun k _ => sq_nonneg (C S k)))
    simpa only [sum_const,nsmul_eq_mul,A] using weight.trans_eq (by simp [A,nsmul_eq_mul]; ring)
  have boundSup S := ciSup_le (bound S)
  apply (integral_mono Integrable.of_finite Integrable.of_finite boundSup).trans
  rw [integral_const_mul,integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  have q := mul_le_mul_of_nonneg_left (sum_le_sum (fun k (_ : k∈K) => price k)) posA
  rw [←mul_sum,total] at q
  change _ ≤ A*(a:ℝ)
  apply q.trans_eq
  congr 1
  by_cases e : Fintype.card V=0
  · have az : a=0 := by omega
    simp [θ,e,az]
  · exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr e)

end GTAll.Clocks
