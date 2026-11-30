import GTAll.FirstHitQuadraticPartition
namespace GTAll.Clocks
open MeasureTheory Set Finset Filter Topology Real
open Classical

theorem one_jump_compensated_square {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Filtration NNReal m) (I A : NNReal → Ω → ℝ)
    (iad : Adapted f I) (ii : ∀ t,Integrable (I t) P)
    (bin : ∀ w t,I t w=0 ∨ I t w=1) (mon : ∀ w,Monotone fun t => I t w)
    (L : ℝ) (ln : 0≤L) (lip : ∀ w s t,s≤t → 0≤A t w-A s w ∧ A t w-A s w≤L*((t:ℝ)-(s:ℝ)))
    (mart : Martingale (fun t w => I t w-A t w) f P)
    (sqInt : ∀ t u,Integrable (fun w => (I t w-A t w)*(I u w-A u w)) P) :
    Martingale (fun t w => (I t w-A t w)^2-A t w) f P := by
  let X := fun t w => I t w-A t w
  have xx (t) : Integrable (fun w => (X t w)^2) P := by simpa only [sq] using sqInt t t
  have ad : Adapted f (fun t w => (X t w)^2-I t w) := fun t => ((mart.adapted t).pow 2).sub (iad t)
  suffices mi : Martingale (fun t w => (X t w)^2-I t w) f P by
    convert mi.add mart using 1
    funext t w;dsimp [X];ring
  refine ⟨ad,?_⟩
  intro s t st
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (f.le s) ((xx t).sub (ii t))
    (fun _ _ _ => ((xx s).sub (ii s)).integrableOn) _ (ad s).aestronglyMeasurable
  intro E past _
  let z := ((∫ w in E,(X t w)^2 ∂P)-(∫ w in E,(X s w)^2 ∂P))-
    ((∫ w in E,I t w ∂P)-(∫ w in E,I s w ∂P))
  let h := (t:ℝ)-(s:ℝ)
  have hn : 0≤h := sub_nonneg.mpr (show (s:ℝ)≤t from st)
  let C := L*h*(L*h+2)
  have cmp (N : ℕ) (np : 0<N) : |z|≤C/N := by
    have nd : 0<(N:ℝ) := by exact_mod_cast np
    let mesh (i : ℕ) : NNReal := ⟨(s:ℝ)+i*(h/N),add_nonneg s.coe_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hn nd.le))⟩
    have mn : Monotone mesh := fun i k ik => show (s:ℝ)+i*(h/N)≤s+k*(h/N) from
      add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast ik) (div_nonneg hn nd.le)) _
    have start : mesh 0=s := by ext;dsimp [mesh];ring
    have finish : mesh N=t := by ext;dsimp [mesh,h];field_simp
    let V := fun w => ∑ i∈range N,(X (mesh (i+1)) w-X (mesh i) w)^2
    have test := martingale_partition_quadratic_mean P f X mart sqInt N mesh mn E (start.symm ▸ past)
    change (∫ w in E,V w ∂P)=_ at test
    rw [finish,start] at test
    have vi : Integrable V P := by
      apply integrable_finset_sum
      intro i _
      let a := mesh i
      let b := mesh (i+1)
      have id : (fun w => (X b w-X a w)^2)=fun w => (X b w*X b w)-2*(X a w*X b w)+(X a w*X a w) := by funext w;ring
      change Integrable (fun w => (X b w-X a w)^2) P
      rw [id]
      exact ((sqInt b b).sub ((sqInt a b).const_mul 2)).add (sqInt a a)
    have intI : Integrable (fun w => I t w-I s w) P := (ii t).sub (ii s)
    have repr : z=∫ w in E,V w-(I t w-I s w) ∂P := by rw [integral_sub vi.integrableOn intI.integrableOn,
      integral_sub (ii t).integrableOn (ii s).integrableOn,test]
    have point (w) : |V w-(I t w-I s w)|≤C/N := by
      have dI (i : ℕ) (_ : i<N) : I (mesh (i+1)) w-I (mesh i) w=0 ∨ I (mesh (i+1)) w-I (mesh i) w=1 := by
        have ord : I (mesh i) w≤I (mesh (i+1)) w := mon w (mn (Nat.le_succ i))
        rcases bin w (mesh (i+1)) with a|a <;> rcases bin w (mesh i) with b|b <;> rw [a,b] at ord ⊢ <;> norm_num at ord ⊢
      have dA (i : ℕ) (_ : i<N) : 0≤A (mesh (i+1)) w-A (mesh i) w ∧ A (mesh (i+1)) w-A (mesh i) w≤L*(h/N) := by
        have b := lip w _ _ (mn (Nat.le_succ i))
        have step : ((mesh (i+1):NNReal):ℝ)-mesh i=h/N := by dsimp [mesh];push_cast;ring
        rwa [step] at b
      have step := one_jump_quadratic_partition N (fun i => I (mesh i) w) (fun i => A (mesh i) w)
        (mul_nonneg ln (div_nonneg hn nd.le)) dI dA
      dsimp only at step
      rw [start,finish] at step
      have ib : I t w-I s w≤1 := by rcases bin w t with e|e <;> rcases bin w s with g|g <;> rw [e,g] <;> norm_num
      apply step.trans
      calc _ ≤ L*(h/N)*(L*h+2) := mul_le_mul_of_nonneg_left (by dsimp only [h];linarith only [(lip w s t st).2,ib]) (mul_nonneg ln (div_nonneg hn nd.le))
           _ = _ := by dsimp [C];ring
    rw [repr]
    have nb := norm_setIntegral_le_of_norm_le_const_ae (f:=fun w => V w-(I t w-I s w)) (C:=C/N) (measure_lt_top P E) (.of_forall point)
    apply nb.trans
    exact mul_le_of_le_one_right (by dsimp [C];positivity) measureReal_le_one
  have zero : z=0 := by
    have lim : Tendsto (fun N : ℕ => C/(N:ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
    exact abs_nonpos_iff.mp (ge_of_tendsto lim ((eventually_gt_atTop (0:ℕ)).mono fun N hn => cmp N hn))
  dsimp only [z] at zero
  simp only [Pi.sub_apply]
  rw [integral_sub (xx s).integrableOn (ii s).integrableOn,integral_sub (xx t).integrableOn (ii t).integrableOn]
  linarith only [zero]
end GTAll.Clocks
