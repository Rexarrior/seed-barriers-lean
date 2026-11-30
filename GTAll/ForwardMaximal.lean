import GTAll.FirstMaximal

set_option autoImplicit false

namespace GTAll.HitTimes
open scoped Classical
open Finset Fintype

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

theorem forward_maximal (p : X → ℝ) (non : ∀ x,0≤p x) (one : ∑ x,p x=1)
    (s : ℕ → Finset X) (mono : Monotone s) (H : ℕ) (small : mass p (s H)<1) {e : ℝ} (ep : 0<e) :
    e^2*(∑ w : I → X,if ∃ t≤H,e≤|aggregate p (s t) w| then weight p w else 0)≤
      Fintype.card I*mass p (s H)/(1-mass p (s H)) := by
  classical
  let q := fun t => mass p (s t)
  let z := fun t => (1-q t)⁻¹
  let g := fun t (w : I → X) => aggregate p (s t) w
  let U := fun w : I → X => z H*g H w
  have q0 (t) : 0≤q t := sum_nonneg (fun x _ => non x)
  have localQ (t) (ht : t≤H) : q t≤q H := sum_le_sum_of_subset_of_nonneg (mono ht) (fun x _ _ => non x)
  have den (t) (ht : t≤H) : 0<1-q t := sub_pos.mpr ((localQ t ht).trans_lt small)
  have cond (t) (ht : t≤H) (w : I → X) :
      (∑ y∈piFinset (hitCell (s t) w),weight p y*U y)=
      (z t*aggregate p (s t) w)*∑ y∈piFinset (hitCell (s t) w),weight p y := by
    let C := hitCell (s t) w
    have law := aggregate_hazard p (s t) (s H) (1-q t) (1-q H) C (fun i =>
      forward_hazard p (mono ht) one (by
        by_cases yes : w i∈s t
        · left; simp [C,hitCell,yes]
        · right; simp [C,hitCell,yes]))
    have eq : (∑ y∈piFinset C,weight p y*g t y)=g t w*∑ y∈piFinset C,weight p y := by
      rw [mul_sum]; apply Finset.sum_congr rfl; intro y hy
      rw [show g t y=g t w from (aggregate_same (s:=s t) (u:=s t) (by rfl) p ((same_cell (s t) w y).mp hy)).symm,mul_comm]
    have id : (∑ y∈piFinset C,weight p y*U y)=z H*∑ y∈piFinset C,weight p y*g H y := by
      rw [mul_sum]; apply Finset.sum_congr rfl; intro y _; dsimp [U]; ring
    change (∑ y∈piFinset C,weight p y*U y)=(z t*g t w)*_
    rw [id]
    change (1-q t)*(∑ y∈piFinset C,weight p y*g H y)=(1-q H)*(∑ y∈piFinset C,weight p y*g t y) at law
    rw [eq] at law
    dsimp [z]; field_simp [(den H le_rfl).ne',(den t ht).ne']; linarith
  have stop := normalized_maximal p non s mono z H U ep.le cond
  have term : (∑ w : I → X,weight p w*(U w)^2)=Fintype.card I*q H/(1-q H) := by
    have eq (w) : weight p w*(U w)^2=(z H)^2*(weight p w*(aggregate p (s H) w)^2) := by dsimp [U,g]; ring
    simp_rw [eq]; rw [←mul_sum,aggregate_variance p (s H) one]
    change ((1-q H)⁻¹)^2*((Fintype.card I:ℝ)*q H*(1-q H))=_
    field_simp [(den H le_rfl).ne']; ring
  apply le_trans _ (stop.trans_eq term)
  apply mul_le_mul_of_nonneg_left (sum_le_sum (fun w _ => ?_)) (sq_nonneg _)
  by_cases event : ∃ t≤H,e≤|aggregate p (s t) w|
  · obtain ⟨t,ht,large⟩ := event
    have oneZ : 1≤z t := (one_le_inv₀ (den t ht)).mpr (sub_le_self _ (q0 t))
    have larger : e≤|z t*aggregate p (s t) w| := by
      rw [abs_mul,abs_of_nonneg (zero_le_one.trans oneZ)]
      exact large.trans (le_mul_of_one_le_left (abs_nonneg _) oneZ)
    simp [show ∃ t≤H,e≤|aggregate p (s t) w| from ⟨t,ht,large⟩,show ∃ t≤H,e≤|z t*aggregate p (s t) w| from ⟨t,ht,larger⟩]
  · simp only [event,if_false]; split <;> first | exact prod_nonneg (fun _ _ => non _) | exact le_rfl

end GTAll.HitTimes
