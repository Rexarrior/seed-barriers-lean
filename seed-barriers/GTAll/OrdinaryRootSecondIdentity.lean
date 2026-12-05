import GTAll.OrdinarySecondBalance

namespace GTAll.Quenched
open Finset MeasureTheory GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- Exact second root moment identity on original graph inputs, retaining both
finite-population corrections. A counts actual collision opportunities. -/
theorem original_root_second_identity (u : V) (room : Fintype.card V≤n) (μ : Measure Bool)
    [IsProbabilityMeasure μ] :
    let p := μ.real {true}
    let m : ℝ := Fintype.card V
    let δ := 1-m*p
    let P := Measure.pi (fun _ : Address n V => μ)
    let T (b : Address n V → Bool) : ℝ := ordinaryRootSize (graph b) u
    let A (b : Address n V → Bool) := ∑ a,rootOpportunity u (latent {u} (fun _ => 1) b) a
    (∀ b,0≤A b ∧ A b≤(T b)^2) ∧
      δ^2*(∫ b,(T b)^2 ∂P)+2*δ*p*(∫ b,T b*A b ∂P)+p^2*(∫ b,(A b)^2 ∂P)=
        1+p*(1-p)*(m*(∫ b,T b ∂P)-(∫ b,A b ∂P)) := by
  let p := μ.real {true}
  let m : ℝ := Fintype.card V
  let δ := 1-m*p
  let P := Measure.pi (fun _ : Address n V => μ)
  let Q := Measure.pi (fun _ : Cell n V => μ)
  let x := latent (n:=n) {u} (fun _ => 1)
  let T (b : Address n V → Bool) : ℝ := ordinaryRootSize (graph b) u
  let A (b : Address n V → Bool) := ∑ a,rootOpportunity u (x b) a
  let Z (y : Cell n V → Bool) := ∑ a,freshInnovation u p a y
  let pay (y : Cell n V → Bool) := ∑ a,freshTargetGate u a y
  have data (b) := fresh_root_balance u room b p
  have push (F : (Cell n V → Bool) → ℝ) : (∫ b,F (x b) ∂P)=∫ y,F y ∂Q := by
    rw [←show P.map x=Q from latent_product {u} (fun _ => 1) μ,
      integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable F).aestronglyMeasurable]
  have moment := fresh_tape_moments (n:=n) u μ
  have zero : (∫ b,Z (x b) ∂P)=0 := (push Z).trans moment.1
  have cost : (∫ y,pay y ∂Q)=m*(∫ b,T b ∂P)-(∫ b,A b ∂P) := by
    rw [←push pay]
    have eq (b) : pay (x b)=m*T b-A b := (data b).2.1
    simp_rw [eq]; rw [integral_sub Integrable.of_finite Integrable.of_finite,integral_const_mul]
  have sqr : (∫ b,(Z (x b))^2 ∂P)=(m*(∫ b,T b ∂P)-(∫ b,A b ∂P))*(p*(1-p)) :=
    (push (fun y => (Z y)^2)).trans (moment.2.trans (congrArg (fun t => t*(p*(1-p))) cost))
  have algebra (b) : δ^2*(T b)^2+2*δ*p*(T b*A b)+p^2*(A b)^2=1+2*Z (x b)+(Z (x b))^2 := by
    have eq : δ*T b+p*A b=1+Z (x b) := (data b).1
    nlinarith only [congrArg (fun z : ℝ => z^2) eq]
  have eq := integral_congr_ae (μ:=P) (Filter.Eventually.of_forall algebra)
  simp only [integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul,
    integral_const,measureReal_univ_eq_one,one_smul,zero,sqr,mul_zero,add_zero] at eq
  exact ⟨fun b => (data b).2.2,eq.trans (congrArg (fun z : ℝ => 1+z) (mul_comm _ _))⟩

end GTAll.Quenched
