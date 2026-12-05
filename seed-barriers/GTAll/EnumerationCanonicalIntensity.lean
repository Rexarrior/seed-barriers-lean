import GTAll.EnumerationCanonicalSiteEquiv
import GTAll.EnumerationPhysicalDefectIntensity
namespace GTAll.Enumeration
open Finset MeasureTheory GTAll.Pairing GTAll.GraphPorts
open scoped Classical
set_option maxHeartbeats 1500000

/-- The canonical local-avoidance mass is the exact expected number of
physical loops and unordered pairs of parallel edges. -/
theorem canonical_price_is_defect_intensity {E V : Type*} [Fintype E] [LinearOrder E]
    [Fintype V] [LinearOrder V] [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)]
    [DiscreteMeasurableSpace (Perfect E)] (owner : E → V) (many : 6≤Fintype.card E) :
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    (∑ i∈canonicalWitnesses owner,exactWitnessPrice owner i) =
      ∫ f,loopCount owner f+parallelPairCount owner f ∂P := by
  classical
  intro P
  let L := (Fintype.card E:ℝ)
  let A (v : V) : ℝ := (Fintype.card (Port owner v)).descFactorial 2
  let l : ℝ := 1/(L-1)
  let b : ℝ := 1/((L-3)*(L-1))
  have one (v : V) : 2*(Fintype.card (AscendingPair (Port owner v)):ℝ)=A v := by
    dsimp only [A]; exact_mod_cast double_card_ascending (Port owner v)
  have both (v : V) : (Fintype.card (OrderedDistinct (Port owner v)):ℝ)=A v := by
    have eq := Fintype.card_congr (orientedPairEquiv (Port owner v))
    rw [Fintype.card_prod,Fintype.card_bool,double_card_ascending] at eq
    dsimp only [A]; exact_mod_cast eq
  have loops : 2*(Fintype.card (PairingLoopSites owner):ℝ)=∑ v,A v := by
    rw [Fintype.card_sigma,Nat.cast_sum,mul_sum]
    exact sum_congr rfl (fun v _ => one v)
  have doubles : 4*(Fintype.card (PairingDoubleSites owner):ℝ)=∑ v : OrderedDistinct V,A v.1*A v.2.val := by
    rw [Fintype.card_sigma,Nat.cast_sum,mul_sum,←double_weight_ascending A,mul_sum]
    apply sum_congr rfl
    intro z _
    rw [Fintype.card_prod,Nat.cast_mul,both,←one z.1]
    ring
  let price (z : ↥(canonicalWitnesses owner)) := exactWitnessPrice owner z.val
  have distrib := (canonicalSiteEquiv owner).sum_comp price
  rw [Finset.sum_coe_sort] at distrib
  have monoL (i : PairingLoopSites owner) : price (canonicalSiteEquiv owner (.inl i))=l := by
    have admiss := (mem_filter.mp ((canonicalSiteEquiv owner (.inl i)).property)).2.1
    obtain ⟨v,x,y⟩ := i
    change admissible owner (.inl (x.val,y.val.val)) at admiss
    change exactWitnessPrice owner (.inl (x.val,y.val.val))=l
    unfold exactWitnessPrice; rw [if_pos admiss]
  have monoB (i : PairingDoubleSites owner) : price (canonicalSiteEquiv owner (.inr i))=b := by
    have admiss := (mem_filter.mp ((canonicalSiteEquiv owner (.inr i)).property)).2.1
    obtain ⟨v,x,y⟩ := i
    change admissible owner (.inr ((x.1.val,x.2.val.val),(y.1.val,y.2.val.val))) at admiss
    change exactWitnessPrice owner (.inr ((x.1.val,x.2.val.val),(y.1.val,y.2.val.val)))=b
    unfold exactWitnessPrice; rw [if_pos admiss]
  rw [←distrib,Fintype.sum_sum_type]
  simp only [monoL,monoB,sum_const,card_univ,nsmul_eq_mul]
  rw [integral_add Integrable.of_finite Integrable.of_finite,expected_loop_count,expected_parallel_pairs]
  change _=(∑ v,A v)/(2*((Fintype.card E-1:ℕ):ℝ))+
    (∑ z : OrderedDistinct V,A z.1*A z.2.val)/(4*((Fintype.card E-3:ℕ):ℝ)*((Fintype.card E-1:ℕ):ℝ))
  rw [←loops,←doubles]
  simp only [Nat.cast_sub (show 1≤Fintype.card E by omega),Nat.cast_sub (show 3≤Fintype.card E by omega),Nat.cast_one,Nat.cast_ofNat]
  dsimp only [l,b,L]
  have big : 6≤(Fintype.card E:ℝ) := by exact_mod_cast many
  field_simp [show (Fintype.card E:ℝ)-1≠0 by linarith,show (Fintype.card E:ℝ)-3≠0 by linarith]
  ring
end GTAll.Enumeration
