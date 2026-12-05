import GTAll.AvoidanceBound
namespace GTAll.Enumeration
open Finset MeasureTheory Real
variable {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]

/-- Shrinking total neighboring mass retains the leading coefficient one
in the conditional cost of excluding a new witness. -/
theorem sharp_avoidance_conditional (μ : Measure Ω) [IsProbabilityMeasure μ] (E : I → Set Ω)
    (near : I → Finset I) (p : I → ℝ) (pos : ∀ i,0≤p i) {δ : ℝ} (dn : 0≤δ) (du : δ≤1/8)
    (small : ∀ i,∑ j∈near i,p j≤δ)
    (disjoint_bound : ∀ i T,i∉T → Disjoint T (near i) →
      μ.real (E i ∩ avoids E T)≤p i*μ.real (avoids E T))
    (T : Finset I) (i : I) (hi : i∉T) :
    μ.real (E i ∩ avoids E T)≤(1+4*δ)*p i*μ.real (avoids E T) := by
  classical
  let S := T \ near i
  let N := T ∩ near i
  have sub : S⊆T := sdiff_subset
  have clean : Disjoint S (near i) := Finset.disjoint_left.mpr fun _ ha => (mem_sdiff.mp ha).2
  have est := disjoint_bound i S (fun h => hi (sub h)) clean
  have cover : avoids E S ⊆ avoids E T ∪ (⋃ j∈N,E j ∩ avoids E S) := by
    intro w h
    by_cases good : w∈avoids E T
    · exact Or.inl good
    · right
      change ¬∀ j∈T,w∉E j at good
      push_neg at good
      obtain ⟨j,hj,hE⟩ := good
      have nj : j∈near i := by by_contra no; exact h j (mem_sdiff.mpr ⟨hj,no⟩) hE
      exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨mem_inter.mpr ⟨hj,nj⟩,hE,h⟩⟩
  have prob := (measureReal_mono (μ:=μ) cover).trans ((measureReal_union_le _ _).trans
    (add_le_add_left (measureReal_biUnion_finset_le N (fun j => E j ∩ avoids E S)) _))
  have cost (j) (hj : j∈N) := avoidance_conditional μ E near p pos (fun q => (small q).trans (by linarith only [du])) disjoint_bound S j (fun h => (mem_sdiff.mp h).2 (mem_inter.mp hj).2)
  have sum := sum_le_sum cost
  have exact_cost : (∑ j∈N,2*p j*μ.real (avoids E S))=
      2*(∑ j∈N,p j)*μ.real (avoids E S) := by rw [←sum_mul,←mul_sum]
  rw [exact_cost] at sum
  have subcost := (sum_le_sum_of_subset_of_nonneg (show N⊆near i from inter_subset_right) (fun j _ _ => pos j)).trans (small i)
  have m := measureReal_nonneg (μ:=μ) (s:=avoids E S)
  have keep : (1-2*δ)*μ.real (avoids E S)≤μ.real (avoids E T) := by
    linarith only [prob,sum,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left subcost (by norm_num : (0:ℝ)≤2)) m]
  have mul : 1≤(1+4*δ)*(1-2*δ) := by nlinarith only [mul_nonneg dn (sub_nonneg.mpr du)]
  have up : μ.real (avoids E S)≤(1+4*δ)*μ.real (avoids E T) := by
    calc _ = 1*μ.real (avoids E S) := (one_mul _).symm
         _ ≤ _ := (mul_le_mul_of_nonneg_right mul m).trans (by
           rw [mul_assoc]; exact mul_le_mul_of_nonneg_left keep (by positivity))
  have incl : E i ∩ avoids E T⊆E i ∩ avoids E S := fun _ h => ⟨h.1,fun j hj => h.2 j (sub hj)⟩
  exact ((measureReal_mono incl).trans est).trans ((mul_le_mul_of_nonneg_left up (pos i)).trans_eq (by ring))

/-- Lower bound with an additive logarithmic error of (4δ+8η) times
the total exact witness mass for local mass δ and maximum atom η. -/
theorem sharp_avoidance_exponential (μ : Measure Ω) [IsProbabilityMeasure μ] (E : I → Set Ω)
    (near : I → Finset I) (p : I → ℝ) (pos : ∀ i,0≤p i) {δ η : ℝ} (dn : 0≤δ) (du : δ≤1/8)
    (cap : ∀ i,p i≤η) (hu : η≤1/8) (small : ∀ i,∑ j∈near i,p j≤δ)
    (disjoint_bound : ∀ i T,i∉T → Disjoint T (near i) →
      μ.real (E i ∩ avoids E T)≤p i*μ.real (avoids E T)) (T : Finset I) :
    exp (-(1+4*δ+8*η)*∑ j∈T,p j)≤μ.real (avoids E T) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [avoids]
  | @insert i T outside ih =>
    let z := (1+4*δ)*p i
    have zn : 0≤z := mul_nonneg (by positivity) (pos i)
    have zcap : z≤2*p i := mul_le_mul_of_nonneg_right (by linarith only [du]) (pos i)
    have low : 0<1-z := by linarith only [zcap,cap i,hu]
    have zsq : z^2≤4*η*p i := by
      have sq := pow_le_pow_left₀ zn zcap 2
      nlinarith only [sq,mul_le_mul_of_nonneg_right (cap i) (pos i)]
    have lb : -(z+2*z^2)≤log (1-z) := by
      have inv : (1-z)⁻¹≤1+z+2*z^2 := by
        rw [inv_eq_one_div,div_le_iff₀ low]
        nlinarith only [mul_nonneg (sq_nonneg z) (by linarith only [zcap,cap i,hu] : 0≤1-2*z)]
      linarith only [one_sub_inv_le_log_of_pos low,inv]
    have ex : exp (-(1+4*δ+8*η)*p i)≤1-z := by
      rw [←le_log_iff_exp_le low]
      apply le_trans _ lb
      dsimp only [z] at *
      nlinarith only [zsq]
    have cover : avoids E T⊆avoids E (insert i T) ∪ E i ∩ avoids E T := by
      intro x hx
      by_cases he : x∈E i
      · exact Or.inr ⟨he,hx⟩
      · exact Or.inl (fun j hj => (mem_insert.mp hj).elim (fun e => e ▸ he) (hx j))
    have prob := (measureReal_mono (μ:=μ) cover).trans (measureReal_union_le _ _)
    have bad := sharp_avoidance_conditional μ E near p pos dn du small disjoint_bound T i outside
    have step : (1-z)*μ.real (avoids E T)≤μ.real (avoids E (insert i T)) := by
      dsimp only [z]; linarith only [prob,bad]
    rw [sum_insert outside,mul_add,exp_add]
    exact (mul_le_mul ex ih (exp_pos _).le low.le).trans step
end GTAll.Enumeration
