import GTAll.PrescribedDegree

namespace GTAll.Prescribed
open Set GTAll.Rows

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem scaled_hit {degree : ι → ℕ} {d c C q t : ℝ} {g : ℕ → ℝ}
    (m : ListData c C q d degree g) (hq : 0 ≤ q) (hd : 16 ≤ d) (reg : C*Real.sqrt d ≤ d/2)
    (ht : 0 ≤ t) (htd : t ≤ d) :
    q*(t/(8+t))^2 ≤ response degree d g (t/d) := by
  have dp : 0 < d := by linarith
  have hp := div_nonneg ht dp.le
  have hp1 := (div_le_one dp).mpr htd
  have ws := weight_sum dp m.exact_mean
  have two (j : ℕ) (hj : 2 ≤ j) : q ≤ g j := by
    linarith [m.second_mass,(m.bounded 1).1,m.monotone hj]
  have row (i : ι) : q*(t/(8+t))^2 ≤ bin (t/d) (degree i-1) g := by
    let a := (degree i-1)/2
    have dg : d/2 ≤ (degree i : ℝ) := by linarith [(abs_le.mp (m.envelope i)).1]
    have aux : degree i ≤ 2*a+2 := by dsimp [a]; omega
    have ar : d/8 ≤ (a:ℝ) := by
      have en : (degree i : ℝ) ≤ 2*(a:ℝ)+2 := by exact_mod_cast aux
      linarith
    have mu : t ≤ 8*((a:ℝ)*(t/d)) := by
      have hh := mul_le_mul_of_nonneg_right ar ht
      rw [show 8*((a:ℝ)*(t/d)) = (8*a*t)/d by ring,le_div_iff₀ dp]
      linear_combination 8*hh
    have left := two_hit_lower hp hp1 hq (g := g) (show 2*a ≤ degree i-1 by dsimp [a]; omega)
      (fun j => (m.bounded j).1) two
    apply le_trans _ left
    apply mul_le_mul_of_nonneg_left _ hq
    apply pow_le_pow_left₀ (div_nonneg ht (by linarith))
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith only [mu]
  unfold response
  calc q*(t/(8+t))^2 = ∑ i,weight degree d i*(q*(t/(8+t))^2) := by rw [← Finset.sum_mul,ws,one_mul]
       _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row i) (by unfold weight; positivity)

omit [Fintype ι] [Nonempty ι] in
theorem tail_gap {c C q β ε : ℝ} (hq : 0 < q) (hβ : β < q) (hβ1 : β ≤ 1) (hε : 0 < ε) :
    ∃ m d₀ : ℝ, 0 < m ∧ ∀ {κ : Type} [Fintype κ] [Nonempty κ] (degree : κ → ℕ) (d : ℝ) (g : ℕ → ℝ),
      d₀ ≤ d → ListData c C q d degree g → C*Real.sqrt d ≤ d/2 →
      ∀ z ∈ Icc (ε/d) β, m ≤ response degree d g z-z := by
  let a := q*(ε/(8+ε))^2
  let U := ε+32*q/(q-β)
  let m := min (a/2) ((q-β)/2)
  have ap : 0 < a := by dsimp [a]; positivity
  have gap := sub_pos.mpr hβ
  have Upos : ε < U := by dsimp [U]; linarith [div_pos (by positivity : 0 < 32*q) gap]
  refine ⟨m,max 16 (max U (2*U/a)),lt_min (by positivity) (by positivity),?_⟩
  intro κ _ _ degree d g large model reg z hz
  obtain ⟨hd,hU,ha⟩ := max_le_iff.mp large |>.imp_right max_le_iff.mp
  have dp : 0 < d := by linarith
  have mono := (probability_properties dp model.exact_mean model.positive model.zero model.bounded model.monotone).2.1
  have zm : z ∈ Icc 0 1 := ⟨(div_nonneg hε.le dp.le).trans hz.1,hz.2.trans hβ1⟩
  have u0 : 0 < U := hε.trans Upos
  rcases le_total z (U/d) with h | h
  · have hA := scaled_hit model hq.le hd reg hε.le (Upos.le.trans hU)
    have hs := mono (show ε/d ∈ Icc 0 1 from ⟨div_nonneg hε.le dp.le,(div_le_one dp).mpr (Upos.le.trans hU)⟩) zm hz.1
    have small : U/d ≤ a/2 := (div_le_iff₀ dp).mpr (by linear_combination ((div_le_iff₀ ap).mp ha)/2)
    apply (min_le_left _ _).trans
    change a ≤ _ at hA
    linarith
  · have hA := scaled_hit model hq.le hd reg u0.le hU
    have hs := mono (show U/d ∈ Icc 0 1 from ⟨div_nonneg u0.le dp.le,(div_le_one dp).mpr hU⟩) zm h
    have bound : (q+β)/2 ≤ q*(U/(8+U))^2 := by
      have a1 : 32*q ≤ (8+U)*(q-β) := by
        have uu : U*(q-β)=ε*(q-β)+32*q := by dsimp [U]; field_simp
        linarith [mul_nonneg hε.le gap.le]
      have a2 : (q-β)/2 ≥ 16*q/(8+U) :=
        (div_le_iff₀ (by linarith)).mpr (by linear_combination a1/2)
      have ab : (1-16/(8+U)) ≤ (U/(8+U))^2 := by
        have e : U/(8+U)=1-8/(8+U) := by field_simp [show 8+U ≠ 0 by linarith]
        rw [e]; linear_combination sq_nonneg (8/(8+U))
      have aq := mul_le_mul_of_nonneg_left ab hq.le
      linear_combination a2+aq
    apply (min_le_right _ _).trans
    linarith [hz.2]

end GTAll.Prescribed
