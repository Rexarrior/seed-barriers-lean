import GTAll.BernsteinAbsolute
import GTAll.ExactColumnMean

namespace GTAll.Quenched
open Finset MeasureTheory ProbabilityTheory GTAll.Revealment GTAll.Path
open Classical

/-- Bernstein over all early ranks, for the exact component columns
    after fixing the ordinary graph and the passing seed set. The
    deterministic upper bound uses the actual third power sum. -/
theorem column_deadline_bernstein {C : Type*} [Fintype C] [DecidableEq C]
    (H : ℕ) (z : C → ℕ) (seeded : Finset C) {p D e : ℝ} (hp : 0<p) (h1 : p<1)
    (Dp : 0<D) (maximum : ∀ c,(z c:ℝ)≤D) (ep : 0<e) :
    let ν c := cube (fun _ : Fin H × Fin (z c) => p) (fun _ => ⟨hp,h1⟩)
    let P := Measure.pi ν
    let F (x : ∀ c,Bits (Fin H × Fin (z c))) h := ∑ c,if c∈seeded ∨ columnTime H (z c) (x c)≤h then (z c:ℝ) else 0
    P.real {x | e≤running (fun h => F x h-∫ y,F y h ∂P) H} ≤
      2*((H:ℝ)+1)*Real.exp (-(e^2)/(2*(p*H*(∑ c : C,(z c:ℝ)^3)+D*e/3))) := by
  let ν c := cube (fun _ : Fin H × Fin (z c) => p) (fun _ => ⟨hp,h1⟩)
  let P := Measure.pi ν
  let V := p*H*(∑ c : C,(z c:ℝ)^3)
  let Y (h : ℕ) (c : C) (b : Bits (Fin H × Fin (z c))) : ℝ := if c∈seeded ∨ columnTime H (z c) b≤h then z c else 0
  let F (x : ∀ c,Bits (Fin H × Fin (z c))) (h : ℕ) := ∑ c,Y h c (x c)
  let E (h : ℕ) := {x | e≤|F x h-∫ y,F y h ∂P|}
  let cap := 2*Real.exp (-(e^2)/(2*(V+D*e/3)))
  have varianceBound (h) (room : h≤H) (c : C) : variance (Y h c) (ν c)≤p*H*(z c:ℝ)^3 := by
    by_cases seed : c∈seeded
    · have same : Y h c=fun _ => (z c:ℝ) := by funext x; simp [Y,seed]
      rw [same,variance_eq_integral measurable_const.aemeasurable]
      simp only [integral_const,measureReal_univ_eq_one,one_smul,sub_self,zero_pow (by decide : 2≠0),integral_zero]
      positivity
    · let A := {x : Bits (Fin H × Fin (z c)) | columnTime H (z c) x≤h}
      have evt : A={x | 0<columnTime H (z c) x ∧ columnTime H (z c) x≤0+h} := by
        ext x; simp only [A,Set.mem_setOf_eq,zero_add]
        refine ⟨fun hx => ⟨?_,hx⟩,And.right⟩
        obtain ⟨i,_,_,eq⟩ := time_has_cell H (z c) x (hx.trans room)
        omega
      have cost := interval_hit_probability H (z c) 0 h (by omega) hp h1
      have prob : (ν c).real A≤p*H*z c := by
        rw [evt]; exact cost.trans (by gcongr)
      have repr : (fun x => (Y h c x)^2)=A.indicator (fun _ => (z c:ℝ)^2) := by
        funext x; by_cases inside : x∈A <;> simp [Y,A,seed,Set.indicator_apply] at inside ⊢
      have lp : MemLp (Y h c) 2 (ν c) := (memLp_two_iff_integrable_sq
        (measurable_of_countable _).aestronglyMeasurable).mpr Integrable.of_finite
      rw [variance_def' lp]
      apply (sub_le_self _ (sq_nonneg _)).trans
      change (∫ x,(Y h c x)^2 ∂ν c)≤_
      rw [repr,integral_indicator MeasurableSet.of_discrete,setIntegral_const,smul_eq_mul]
      exact (mul_le_mul_of_nonneg_right prob (sq_nonneg _)).trans_eq (by ring)
  have each (h : Fin (H+1)) : P.real (E h.val)≤cap := by
    have budget := sum_le_sum (s:=(univ : Finset C)) (fun c _ => varianceBound h.val (by omega) c)
    have bound := GTAll.Concentration.centered_product_bernstein ν (Y h.val) (fun _ => measurable_of_countable _)
      (V:=V) Dp (by dsimp [V]; positivity) ep (fun c x => by
        dsimp only [Y]; split
        · exact ⟨Nat.cast_nonneg _,maximum c⟩
        · exact ⟨le_rfl,Dp.le⟩) (by simpa only [V,mul_sum] using budget)
    have coord (c : C) : (∫ x,Y h.val c (x c) ∂P)=∫ b,Y h.val c b ∂ν c := by
      have m := GTAll.Clocks.coordinate_law ν c
      have eq : P.map (Function.eval c)=ν c := m.map_eq
      rw [←eq,integral_map m.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    have mean : (∫ x,F x h.val ∂P)=∑ c,∫ b,Y h.val c b ∂ν c := by
      dsimp only [F]; rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]; simp only [coord]
    simpa only [E,mean,F,cap] using bound
  have sub : {x | e≤running (fun h => F x h-∫ y,F y h ∂P) H}⊆⋃ h : Fin (H+1),E h.val := by
    intro x hx; obtain ⟨h,hh,eq⟩ := running_attained (fun h => F x h-∫ y,F y h ∂P) H
    exact Set.mem_iUnion.mpr ⟨⟨h,by omega⟩,by simpa only [E,Set.mem_setOf_eq,←eq] using hx⟩
  exact (measureReal_mono (μ:=P) sub).trans ((measureReal_iUnion_fintype_le (μ:=P) _).trans
    ((sum_le_sum (fun h _ => each h)).trans_eq (by simp [cap,V,nsmul_eq_mul]; ring)))

end GTAll.Quenched
