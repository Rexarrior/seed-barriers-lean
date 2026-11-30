import GTAll.ERPoissonMarkCoupling
import Mathlib.MeasureTheory.Constructions.Pi
namespace GTAll.ERCenter
open MeasureTheory ProbabilityTheory Set Finset Real
open Classical

/-- Coordinatewise independent coupling on both marginal arrays. Every
event on the mark vector has discrepancy at most the product mismatch price. -/
theorem independent_bernoulli_poisson_marks (p : NNReal) (p1 : (p:ℝ)≤1) (t : ℕ) :
    ∃ B : Measure ℕ, IsProbabilityMeasure B ∧
      (∀ S : Set ℕ,B.real S=(if 0∈S then 1-(p:ℝ) else 0)+(if 1∈S then (p:ℝ) else 0)) ∧
      ∃ L : Measure (Fin t → ℕ × ℕ),IsProbabilityMeasure L ∧
      L.map (fun w i => (w i).1)=Measure.pi (fun _ : Fin t => B) ∧
      L.map (fun w i => (w i).2)=Measure.pi (fun _ : Fin t => poissonMeasure p) ∧
      L.real {w | ∃ i,(w i).1≠(w i).2}=1-(1-(p:ℝ)*(1-exp (-(p:ℝ))))^t ∧
      ∀ A : Set (Fin t → ℕ),|(Measure.pi fun _ : Fin t => B).real A-
        (Measure.pi fun _ : Fin t => poissonMeasure p).real A|≤t*(p:ℝ)^2 := by
  obtain ⟨Q,hQ,first,second,miss,cost⟩ := bernoulli_poisson_mark_coupling p p1
  letI : IsProbabilityMeasure Q := hQ
  let B := Q.map Prod.fst
  letI : IsProbabilityMeasure B := isProbabilityMeasure_map measurable_fst.aemeasurable
  let L := Measure.pi (fun _ : Fin t => Q)
  let X (w : Fin t → ℕ × ℕ) (i : Fin t) := (w i).1
  let Y (w : Fin t → ℕ × ℕ) (i : Fin t) := (w i).2
  have lx : MeasurePreserving X L (Measure.pi (fun _ : Fin t => B)) :=
    measurePreserving_pi _ _ (fun _ => (show MeasurePreserving Prod.fst Q B from ⟨measurable_fst,rfl⟩))
  have ly : MeasurePreserving Y L (Measure.pi (fun _ : Fin t => poissonMeasure p)) :=
    measurePreserving_pi _ _ (fun _ => (show MeasurePreserving Prod.snd Q (poissonMeasure p) from ⟨measurable_snd,second⟩))
  let D := {z : ℕ × ℕ | z.1≠z.2}
  let E := {w : Fin t → ℕ × ℕ | ∃ i,(w i).1≠(w i).2}
  let a := (p:ℝ)*(1-exp (-(p:ℝ)))
  have agree : Eᶜ=Set.univ.pi (fun _ : Fin t => Dᶜ) := by ext w;simp [E,D,mem_univ_pi]
  have dis : L.real E=1-(1-a)^t := by
    have total := measureReal_add_measureReal_compl (μ:=L) E.to_countable.measurableSet
    rw [measureReal_univ_eq_one,agree] at total
    have prod : L.real (Set.univ.pi (fun _ : Fin t => Dᶜ))=(1-a)^t := by
      change ((Measure.pi (fun _ : Fin t => Q)) _).toReal=_
      rw [Measure.pi_pi,ENNReal.toReal_prod]
      simp only [prod_const,card_univ,Fintype.card_fin]
      congr 1
      exact (measureReal_compl (μ:=Q) D.to_countable.measurableSet).trans (by rw [measureReal_univ_eq_one];rw [miss])
    linarith
  have bd : L.real E≤t*(p:ℝ)^2 := by
    have h := measureReal_mono (μ:=Q) (subset_univ D)
    rw [measureReal_univ_eq_one] at h
    change Q.real D=a at miss
    change a≤_ at cost
    have a1 : a≤1 := miss.ge.trans h
    have z := one_add_mul_le_pow (a:=-a) (by linarith only [a1]) t
    rw [dis];rw [←sub_eq_add_neg] at z
    linarith only [z,mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg t : (0:ℝ)≤t)]
  refine ⟨B,inferInstance,fun S => (map_measureReal_apply measurable_fst S.to_countable.measurableSet).trans (first S),
    L,inferInstance,lx.map_eq,ly.map_eq,dis,?_⟩
  intro A
  have same (w) (h : w∉E) : X w=Y w := by
    funext i;exact Classical.byContradiction (fun bad => h ⟨i,bad⟩)
  have cover (U V : (Fin t → ℕ × ℕ) → (Fin t → ℕ)) (eq : ∀ w,w∉E → U w=V w) :
      L.real (U ⁻¹' A)≤L.real (V ⁻¹' A)+L.real E := by
    apply (measureReal_mono (μ:=L) (s₂:=V ⁻¹' A ∪ E) ?_).trans (measureReal_union_le ..)
    intro w hw;by_cases bad : w∈E
    · exact Or.inr bad
    · left;change V w∈A;rw [←eq w bad];exact hw
  rw [←lx.map_eq,←ly.map_eq,map_measureReal_apply lx.measurable A.to_countable.measurableSet,
    map_measureReal_apply ly.measurable A.to_countable.measurableSet]
  exact abs_le.mpr ⟨by linarith only [cover Y X (fun w h => (same w h).symm),bd],
    by linarith only [cover X Y same,bd]⟩
end GTAll.ERCenter
