import GTAll.ExactColumnMean
import GTAll.NormalizedEntry
namespace GTAll.Quenched
open MeasureTheory Set GTAll.Energy GTAll.Revealment

/-- The normalized entry of one completed component has the exact
terminal conditional mean on every prefix fiber, including a fiber of
zero mass. The prefix records the hit time, or the still-alive flag. -/
theorem normalized_column_prefix_mean (f z u v : ℕ) (uv : u≤v) (vf : v≤f)
    {p : ℝ} (hp : 0<p) (p1 : p<1) (k : ℕ) :
    let P := cube (fun _ : Fin f × Fin z => p) (fun _ => ⟨hp,p1⟩)
    let T := columnTime f z
    let E := {x | min (T x) (u+1)=k}
    let X h x := normalizedEntry p z h (if T x≤h then 1 else 0)
    (∫ x in E,X v x ∂P)=(∫ x in E,X u x ∂P) := by
  intro P T E X
  let s h := survivalFactor p z h
  let alive h := {x | h<T x}
  have sp (h) : 0<s h := pow_pos (sub_pos.mpr p1) _
  have mass (h) (ha : h≤f) : P.real (alive h)=s h := by
    simpa only [alive,P,T,s,survivalFactor,Nat.mul_comm] using column_no_hit_probability f z h ha hp p1
  have form (h) (x) : X h x=1-(alive h).indicator (fun _ => 1/s h) x := by
    by_cases yes : T x≤h
    · simp only [X,if_pos yes,entry_one p1,indicator_of_not_mem (show x∉alive h from not_lt_of_ge yes),sub_zero]
    · rw [indicator_of_mem (show x∈alive h from lt_of_not_ge yes)]
      change normalizedEntry p z h (if T x≤h then 1 else 0)=_
      rw [if_neg yes,normalizedEntry]
      change (0-(1-s h))/s h=1-1/s h
      field_simp [(sp h).ne']
  by_cases late : u+1=k
  · have fiber : E=alive u := by
      ext x
      change min (T x) (u+1)=k ↔ u<T x
      omega
    have test (h : ℕ) (uh : u≤h) (hf : h≤f) : (∫ x in E,X h x ∂P)=P.real E-1 := by
      simp_rw [form]
      rw [integral_sub (integrable_const _) (Integrable.of_finite),setIntegral_indicator MeasurableSet.of_discrete,
        setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one]
      have small : E∩alive h=alive h := inter_eq_right.mpr (by rw [fiber]; exact fun x hx => lt_of_le_of_lt uh hx)
      rw [small,mass h hf]; field_simp [(sp h).ne']
    rw [test v uv vf,test u le_rfl (uv.trans vf)]
  · apply setIntegral_congr_fun MeasurableSet.of_discrete
    intro x mem
    have id : min (T x) (u+1)=k := mem
    have hu : T x≤u := by omega
    simp only [X,if_pos (hu.trans uv),if_pos hu,entry_one p1]
end GTAll.Quenched
