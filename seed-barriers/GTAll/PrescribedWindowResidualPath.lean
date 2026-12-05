import GTAll.PrescribedWindowClockPath

namespace GTAll.Clocks
open MeasureTheory Finset Filter Topology Set GTAll.Path

noncomputable def residualAt (j R x : ℕ) : ℝ :=
  if 2≤R then if R≤x then j else x else 0

noncomputable def residualLoss (j : ℕ) (u : ℝ) (w : (Fin j → ℝ) × ℕ) :=
  residualAt j w.2 (ringCount u w.1)

theorem loss_decomposition (j : ℕ) (u : ℝ) (w : (Fin j → ℝ) × ℕ) (pos : 0<w.2) :
    (j:ℝ)-inactiveEnds j u w=ordinaryLoss j u w+residualLoss j u w := by
  by_cases one : w.2=1
  · by_cases empty : ringCount u w.1=0
    · simp [inactiveEnds,ordinaryLoss,firstOrdinaryHit,residualLoss,residualAt,one,empty]
    · have hit : 0<ringCount u w.1 := Nat.pos_of_ne_zero empty
      simp [inactiveEnds,ordinaryLoss,firstOrdinaryHit,residualLoss,residualAt,one,hit,empty]
  · have two : 2≤w.2 := by omega
    by_cases hit : w.2≤ringCount u w.1
    · simp [inactiveEnds,ordinaryLoss,firstOrdinaryHit,residualLoss,residualAt,one,two,hit,not_lt.mpr hit]
    · simp [inactiveEnds,ordinaryLoss,firstOrdinaryHit,residualLoss,residualAt,one,two,hit,lt_of_not_ge hit]

theorem residual_range (j R x : ℕ) (cap : x≤j) : residualAt j R x∈Icc 0 (j:ℝ) := by
  unfold residualAt
  split_ifs <;> constructor <;> first | positivity | exact_mod_cast cap | rfl

theorem residual_mono (j R x y : ℕ) (xy : x≤y) (yj : y≤j) :
    residualAt j R x≤residualAt j R y := by
  unfold residualAt
  split_ifs <;> first | rfl | exact_mod_cast xy | exact_mod_cast (xy.trans yj) | omega

theorem residual_loss_measurable (j : ℕ) (u : ℝ) : Measurable (residualLoss j u) :=
  (measurable_of_countable (fun p : ℕ × ℕ => residualAt j p.2 p.1)).comp
    (((measurable_ring j u).comp measurable_fst).prodMk measurable_snd)

theorem residual_loss_path (j : ℕ) {l r : ℝ} (w : (Fin j → ℝ) × ℕ) :
    Monotone (fun u => residualLoss j u w) ∧
    ∀ t : Time l r,ContinuousWithinAt (fun s : Time l r => residualLoss j s.val w) (Ici t) t := by
  refine ⟨fun a b ab => residual_mono j w.2 _ _ (ring_mono w.1 ab) (count_le_degree b w.1),?_⟩
  intro t
  apply tendsto_const_nhds.congr'
  filter_upwards [ring_count_right_stable w.1 t] with s hs
  simp [residualLoss,hs]

/-- A jump to the full degree needs both an interval hit and a second distinct hit by the right endpoint. -/
theorem residual_crossing_bound (j R x y k : ℕ) (eq : x+k=y) (cap : y≤j) :
    (residualAt j R y-residualAt j R x)^2 ≤
      2*(k:ℝ)^2+2*(j:ℝ)^2*((k:ℝ)*((y:ℝ)-1)) := by
  have keq : (x:ℝ)+(k:ℝ)=y := by exact_mod_cast eq
  have cross0 : 0≤(k:ℝ)*((y:ℝ)-1) := by
    by_cases hy : y=0
    · have hk : k=0 := by omega
      simp [hk]
    · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast (show 1≤y by omega)))
  have error0 := mul_nonneg (show 0≤2*(j:ℝ)^2 by positivity) cross0
  by_cases hR : 2≤R
  · by_cases hx : R≤x
    · have hy : R≤y := by omega
      simp only [residualAt,hR,hx,hy,if_true,sub_self,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
      linarith [sq_nonneg (k:ℝ)]
    · by_cases hy : R≤y
      · have hk : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
        have hy' : (1:ℝ)≤(y:ℝ)-1 := by
          have : (2:ℝ)≤y := by exact_mod_cast (hR.trans hy)
          linarith
        have hc : (1:ℝ)≤(k:ℝ)*((y:ℝ)-1) := one_le_mul_of_one_le_of_one_le hk hy'
        have small : (j:ℝ)-(x:ℝ)≤j := by linarith [Nat.cast_nonneg (α:=ℝ) x]
        have xj : (x:ℝ)≤j := by exact_mod_cast (show x≤j by omega)
        have square := pow_le_pow_left₀ (sub_nonneg.mpr xj) small 2
        have times := mul_le_mul_of_nonneg_left hc (sq_nonneg (j:ℝ))
        simp only [residualAt,hR,hx,hy,if_true,if_false]
        nlinarith [sq_nonneg (k:ℝ),sq_nonneg (j:ℝ)]
      · simp only [residualAt,hR,hx,hy,if_true,if_false]
        rw [show (y:ℝ)-(x:ℝ)=k by linarith]
        linarith [sq_nonneg (k:ℝ)]
  · simp only [residualAt,hR,if_false,sub_self,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
    linarith [sq_nonneg (k:ℝ)]

end GTAll.Clocks
