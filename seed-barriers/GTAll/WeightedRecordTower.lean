import GTAll.FibreAverage
import GTAll.AdaptiveVariance

namespace GTAll.Energy
open Finset GTAll.Revealment
open Classical

noncomputable def weightedFiber {α τ : Type*} [Fintype α] [DecidableEq τ]
    (tag : α → τ) (w f : α → ℝ) (t : τ) :=
  let H := univ.filter (fun x => tag x=t)
  (∑ x∈H,w x*f x)/(∑ x∈H,w x)

/-- Tower property on the finite, nonuniform product cube, with an arbitrary
    multiplier known on the conditioning record. -/
theorem weighted_tower {α τ : Type*} [Fintype α] [DecidableEq τ]
    (tag : α → τ) (w f : α → ℝ) (pos : ∀ x,0<w x) (a : τ → ℝ) :
    (∑ x,w x*(a (tag x)*weightedFiber tag w f (tag x))) =
      ∑ x,w x*(a (tag x)*f x) := by
  let T := univ.image tag
  let H (t : τ) := univ.filter (fun x => tag x=t)
  have includes : ∀ x∈(univ : Finset α),tag x∈T := fun x hx => mem_image_of_mem tag hx
  have partition (F : α → ℝ) : (∑ t∈T,∑ x∈H t,F x)=∑ x,F x := sum_fiberwise_of_maps_to includes _
  rw [←partition (fun x => w x*(a (tag x)*weightedFiber tag w f (tag x))),
      ←partition (fun x => w x*(a (tag x)*f x))]
  apply sum_congr rfl
  intro t ht
  obtain ⟨x,hx,eq⟩ := mem_image.mp ht
  have mass : 0<∑ x∈H t,w x := sum_pos (fun x _ => pos x) ⟨x,mem_filter.mpr ⟨hx,eq⟩⟩
  have inside y (hy : y∈H t) : tag y=t := (mem_filter.mp hy).2
  calc
    _ = ∑ x∈H t,w x*(a t*weightedFiber tag w f t) :=
      sum_congr rfl (fun x h => by rw [inside x h])
    _ = a t*(∑ x∈H t,w x*f x) := by
      rw [←sum_mul]
      change (∑ x∈H t,w x)*(a t*((∑ x∈H t,w x*f x)/(∑ x∈H t,w x)))=_
      field_simp [mass.ne']
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl; intro x h
      rw [inside x h]; ring

theorem cube_gated_tower {ι τ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq τ] {p : ℝ}
    (hp : 0<p) (h1 : p<1) (tag : Bits ι → τ) (f : Bits ι → ℝ) (gate : τ → Bool) :
    GTAll.Revealment.expect (fun _ => p) (fun x => if gate (tag x) then
      weightedFiber tag (mass (fun _ => p)) f (tag x) else 0) =
      GTAll.Revealment.expect (fun _ => p) (fun x => if gate (tag x) then f x else 0) := by
  have positive (x : Bits ι) : 0<mass (fun _ => p) x := by
    apply prod_pos; intro i _; cases h : x i <;> simp [weight,hp,sub_pos.mpr h1]
  have gate_mul (i) (r : ℝ) : (if gate i then (1:ℝ) else 0)*r=(if gate i then r else 0) := by
    cases gate i <;> simp
  simpa only [GTAll.Revealment.expect,gate_mul] using
    weighted_tower tag (mass (fun _ => p)) f positive (fun i => if gate i then 1 else 0)

end GTAll.Energy
