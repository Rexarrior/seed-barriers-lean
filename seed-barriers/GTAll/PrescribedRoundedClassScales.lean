import GTAll.PrescribedEvenPopulationRounding
namespace GTAll.Prescribed
open Filter Topology Real

noncomputable def roundedClassCenter (t s : ℝ) : ℕ := ⌊(s/2)*t⌋₊
noncomputable def roundedClassSpread (m : ℕ) (z : ℝ) : ℕ := ⌊(z/2)*sqrt ((2*m:ℕ):ℝ)⌋₊

/-- At every sufficiently large population the rounded degree classes
fit into their two labelled blocks. The differences and the common center
retain the intended first- and square-root-order constants. -/
theorem rounded_class_scales (t : ℕ → ℝ) {s z : ℝ} (sp : 0<s) (zn : 0≤z)
    (tg : Tendsto t atTop atTop) (small : Tendsto (fun n : ℕ => t n/n) atTop (𝓝 0)) :
    let m n := roundedClassCenter (t n) s
    let h n := roundedClassSpread (m n) z
    let S (n : ℕ) : ℝ := (2*m n:ℕ)
    let D (n : ℕ) : ℝ := (2*h n:ℕ)
    Tendsto S atTop atTop ∧ Tendsto (fun n => S n/t n) atTop (𝓝 s) ∧
    Tendsto (fun n => D n/sqrt (S n)) atTop (𝓝 z) ∧ Tendsto (fun n => D n/S n) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop,h n<m n ∧ 2*(m n-h n)<n/2 ∧ 2*(m n+h n)<n-n/2 := by
  intro m h S D
  have center : Tendsto (fun n => S n/t n) atTop (𝓝 s) := even_degree_rounding_limit tg sp.le
  have sg : Tendsto S atTop atTop := (center.pos_mul_atTop sp tg).congr'
    ((tg.eventually_gt_atTop 0).mono fun n hp => div_mul_cancel₀ (S n) hp.ne')
  have root : Tendsto (fun n => sqrt (S n)) atTop atTop := by
    simpa only [sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp sg
  have gap : Tendsto (fun n => D n/sqrt (S n)) atTop (𝓝 z) := even_degree_rounding_limit root zn
  have rel : Tendsto (fun n => D n/S n) atTop (𝓝 0) := (gap.div_atTop root).congr' <|
    (sg.eventually_gt_atTop 0).mono fun n hp => by
      change D n/sqrt (S n)/sqrt (S n)=D n/S n
      rw [div_div,←sq,sq_sqrt hp.le]
  refine ⟨sg,center,gap,rel,?_⟩
  have pop : Tendsto (fun n : ℕ => S n/n) atTop (𝓝 0) := by
    have lim := center.mul small
    rw [mul_zero] at lim
    refine lim.congr' ((tg.eventually_gt_atTop 0).mono fun n hp => ?_)
    change S n/t n*(t n/n)=S n/n
    field_simp [hp.ne']
  have total : Tendsto (fun n : ℕ => (S n+D n)/n) atTop (𝓝 0) := by
    have lim := pop.mul ((tendsto_const_nhds (x:=(1:ℝ))).add rel)
    rw [zero_mul] at lim
    refine lim.congr' ((sg.eventually_gt_atTop 0).mono fun n hp => ?_)
    change S n/n*(1+D n/S n)=(S n+D n)/n
    calc S n/n*(1+D n/S n)=(S n+(D n/S n)*S n)/n := by ring
         _ = _ := by rw [div_mul_cancel₀ _ hp.ne']
  obtain ⟨left,right⟩ := halves_of_population
  filter_upwards [sg.eventually_gt_atTop 0,rel.eventually (gt_mem_nhds zero_lt_one),
    total.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    left.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/4<1/2)),
    right.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/4<1/2)),eventually_gt_atTop (0:ℕ)]
    with n pl near less fl fr np
  have spn := (div_lt_iff₀ pl).mp near
  simp only [one_mul] at spn
  dsimp only [D,S] at spn
  have sm : (2*h n:ℕ)<2*m n := by exact_mod_cast spn
  have npos : 0<(n:ℝ) := by exact_mod_cast np
  have lo := (div_lt_div_iff_of_pos_right npos).mp (less.trans fl)
  have hi := (div_lt_div_iff_of_pos_right npos).mp (less.trans fr)
  dsimp only [S,D] at lo hi
  have l : 2*m n+2*h n<n/2 := by exact_mod_cast lo
  have r : 2*m n+2*h n<n-n/2 := by exact_mod_cast hi
  omega
end GTAll.Prescribed
