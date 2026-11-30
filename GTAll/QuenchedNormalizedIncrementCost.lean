import GTAll.QuenchedSurvivalFieldMoment
import GTAll.QuenchedProductPrefixMean
import GTAll.QuenchedPrefixGainTransfer
namespace GTAll.Quenched
open MeasureTheory Finset GTAll.Energy GTAll.Path GTAll.Revealment
open Classical

/-- The increment variance is the difference of the two normalized
endpoint variances on the same columns. The cubic bound pays each
component once and is proportional to the number of added ranks. -/
theorem normalized_column_increment_cost {C : Type*} [Fintype C] (z : C → ℕ) (a : C → ℝ)
    (az : ∀ c,|a c|≤z c) (f u v : ℕ) (room : u+v≤f) {p : ℝ} (hp : 0<p) (p1 : p<1)
    (surv : ∀ c,(survivalFactor p (z c) (u+v))⁻¹≤2) :
    let Q c := cube (fun _ : Fin f × Fin (z c) => p) (fun _ => ⟨hp,p1⟩)
    let T (x : ∀ c,Bits (Fin f × Fin (z c))) (c : C) := columnTime f (z c) (x c)
    let field (t : ℕ) (k : C → ℕ) := ∑ c,a c*normalizedEntry p (z c) t (if k c≤t then 1 else 0)
    let X t x := field t (T x)
    (∫ x,(X (u+v) x-X u x)^2 ∂Measure.pi Q)≤2*p*v*(∑ c,(z c:ℝ)^3) := by
  intro Q T field X
  let P := Measure.pi Q
  let A := ∀ c,Bits (Fin f × Fin (z c))
  let tag (x : A) (c : C) := min (T x c) (u+1)
  have current (x : A) : field u (tag x)=X u x := by
    apply sum_congr rfl
    intro c _
    have e : tag x c≤u ↔ T x c≤u := by dsimp only [tag]; omega
    simp only [e]
  have same k : (∫ x in {x | tag x=k},X u x ∂P)=∫ x in {x | tag x=k},X (u+v) x ∂P := by
    let E c := {y : Bits (Fin f × Fin (z c)) | min (columnTime f (z c) y) (u+1)=k c}
    have eq : {x : A | tag x=k}=Set.univ.pi E := by
      ext x
      change tag x=k ↔ ∀ c∈(Set.univ : Set C),x c∈E c
      exact ⟨fun e c _ => congrFun e c,fun e => funext (fun c => e c trivial)⟩
    rw [eq]; exact (normalized_columns_prefix_mean z a f u (u+v) (by omega) room hp p1 k).symm
  have cov := finite_prefix_test_transfer P tag (X u) (X (u+v)) same (field u)
  simp only [current,←pow_two] at cov
  have second (t : ℕ) (ht : t≤f) : (∫ x,(X t x)^2 ∂P)=∑ c,(a c)^2*((survivalFactor p (z c) t)⁻¹-1) :=
    normalized_column_field_moment z a f t ht hp p1
  have expand (x : A) : (X (u+v) x-X u x)^2=(X (u+v) x)^2+(X u x)^2-2*(X u x*X (u+v) x) := by ring
  simp_rw [expand]
  rw [integral_sub Integrable.of_finite Integrable.of_finite,integral_add Integrable.of_finite Integrable.of_finite,
    integral_const_mul,←cov,second _ room,second u (by omega)]
  rw [show ∀ b c : ℝ,b+c-2*c=b-c by intros; ring,←sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro c _
  let s h := survivalFactor p (z c) h
  have sp (h) : 0<s h := pow_pos (sub_pos.mpr p1) _
  have add : s (u+v)=s u*s v := factor_add p (z c) u v
  have eq : (s (u+v))⁻¹-(s u)⁻¹=(1-s v)*(s (u+v))⁻¹ := by
    rw [add]; field_simp [(sp u).ne',(sp v).ne']; ring
  have q := one_row_hit_cost hp.le p1.le (z c*v)
  have cost : (s (u+v))⁻¹-(s u)⁻¹≤2*p*(v:ℝ)*(z c) := by
    rw [eq]
    apply (mul_le_mul q.2 (surv c) (inv_nonneg.mpr (sp _).le) (by positivity)).trans_eq
    push_cast; ring
  have a2 : (a c)^2≤(z c:ℝ)^2 := (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (az c) 2)
  change (a c)^2*((s (u+v))⁻¹-1)-(a c)^2*((s u)⁻¹-1)≤_
  calc _ = ((s (u+v))⁻¹-(s u)⁻¹)*(a c)^2 := by ring
       _ ≤ _ := (mul_le_mul cost a2 (sq_nonneg _) (by positivity)).trans_eq (by ring)
end GTAll.Quenched
