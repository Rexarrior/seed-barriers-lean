import GTAll.PhysicalCompensation

namespace GTAll.Clocks

open MeasureTheory GTAll.ClockQueue

/-- Exact exponent algebra for positive bracket. At zero bracket the chosen
    tilt hits the excluded endpoint of the open MGF parameter interval. -/
theorem optimized_tilt {v B e : ℝ} (hv : 0<v) (hB : 0<B) (he : 0<e) :
    let t := e/(v+B*e/3)
    0<t ∧ t*B<3 ∧ -t*e+t^2*v/(2*(1-t*B/3))= -(e^2)/(2*(v+B*e/3)) := by
  let t := e/(v+B*e/3)
  have den : 0<v+B*e/3 := by positivity
  have small : t*B<3 := by
    dsimp [t]; rw [div_mul_eq_mul_div,div_lt_iff₀ den]; linarith
  refine ⟨div_pos he den,small,?_⟩
  have large : 0<2*(1-t*B/3) := by linarith
  change -t*e+t^2*v/(2*(1-t*B/3))=_
  have id : t*(v+B*e/3)=e := div_mul_cancel₀ _ den.ne'
  have rel : (1-t*B/3)*e=t*v := by linarith
  have eq : t^2*v/(2*(1-t*B/3))=t*e/2 := by
    apply (div_eq_iff large.ne').mpr
    have mul := congrArg (fun x : ℝ => t*x) rel
    dsimp only at mul; nlinarith
  rw [eq]; dsimp [t]; field_simp; ring

theorem zero_bracket_endpoint {B e : ℝ} (hB : 0<B) (he : 0<e) :
    e/(0+B*e/3)*B=3 := by field_simp; ring

/-- For the actual construction r=0 requires no positive-bracket optimization.
    The only observation is t=0 with error exactly one. -/
theorem zero_time_error {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} [Nonempty (Fin n)]
    (owner : Fin n → V) (R : V → ℕ) (seed : Finset V) (k : ℕ) (even : n=2*k) (incident : ∃ e,owner e∈seed) :
    ∀ᵐ time ∂clockProduct n,
      let p := activePrefix owner R seed k ∅ (priorityList (Tuple.sort time))
      |((n:ℝ)-1-2*ringsBy time p 0)-n*Real.exp (-2*0)|=1 := by
  filter_upwards [physical_queue owner R seed k even incident] with time path
  have initial := path.1
  let p := activePrefix owner R seed k ∅ (priorityList (Tuple.sort time))
  change (n:ℤ)-1-2*(ringsBy time p 0:ℤ)=n-1 at initial
  have z : ringsBy time p 0=0 := by omega
  change |((n:ℝ)-1-2*ringsBy time p 0)-n*Real.exp (-2*0)|=1
  rw [z]; norm_num

end GTAll.Clocks
