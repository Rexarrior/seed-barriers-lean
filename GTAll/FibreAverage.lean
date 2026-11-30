import GTAll.SwitchKernel

namespace GTAll.Enumeration
open Finset
open scoped Classical
set_option autoImplicit false

noncomputable def conditionalAverage {α : Type*} (S : Finset α) (F : α → ℝ) :=
    (∑ f∈S,F f)/(S.card:ℝ)

theorem average_subtype {α : Type*} (S : Finset α) (F : α → ℝ) :
    average (fun f : ↥S => F f.val)=conditionalAverage S F := by
  simp only [average,conditionalAverage,Fintype.card_coe,Finset.sum_coe_sort]

theorem local_average_disintegration {α Y : Type*} [DecidableEq Y] (H : Finset α) (obs : α → Y) (F : α → ℝ) :
    conditionalAverage H F=conditionalAverage H (fun f => conditionalAverage (H.filter (fun g => obs g=obs f)) F) := by
  classical
  let s := H.image obs
  let A := fun y => H.filter (fun f => obs f=y)
  have cover : ∀ f∈H,obs f∈s := fun _ h => mem_image_of_mem obs h
  have split (W : α → ℝ) : (∑ y∈s,∑ f∈A y,W f)=∑ f∈H,W f := sum_fiberwise_of_maps_to cover _
  unfold conditionalAverage
  congr 1
  rw [←split F,←split (fun f => (∑ x∈H.filter (fun g => obs g=obs f),F x)/((H.filter (fun g => obs g=obs f)).card:ℝ))]
  apply sum_congr rfl
  intro y hy
  have positive : (A y).Nonempty := by obtain ⟨f,hf,eq⟩ := mem_image.mp hy; exact ⟨f,mem_filter.mpr ⟨hf,eq⟩⟩
  have ap : 0<((A y).card:ℝ) := by exact_mod_cast card_pos.mpr positive
  calc
    _ = ∑ _∈A y,(∑ g∈A y,F g)/((A y).card:ℝ) := by simp only [sum_const,nsmul_eq_mul]; field_simp
    _ = _ := by apply sum_congr rfl; intro f hf; rw [(mem_filter.mp hf).2]

theorem conditional_range {α : Type*} (H : Finset α) (F : α → ℝ) (range : ∀ x∈H,F x∈Set.Icc 0 1) :
    conditionalAverage H F∈Set.Icc 0 1 := by
  by_cases positive : H.Nonempty
  · have hp : 0<(H.card:ℝ) := by exact_mod_cast card_pos.mpr positive
    refine ⟨div_nonneg (sum_nonneg (fun f hf => (range f hf).1)) hp.le,(div_le_one hp).mpr ?_⟩
    simpa using (sum_le_sum (s:=H) (g:=fun _ => (1:ℝ)) (fun f hf => (range f hf).2))
  · simp [not_nonempty_iff_eq_empty.mp positive,conditionalAverage]

theorem conditional_distance {α : Type*} (H : Finset α) (F G : α → ℝ) {b : ℝ} (bp : 0≤b)
    (bound : ∀ f∈H,|F f-G f|≤b) : |conditionalAverage H F-conditionalAverage H G|≤b := by
  by_cases pos : H.Nonempty
  · have hp : 0<(H.card:ℝ) := by exact_mod_cast card_pos.mpr pos
    unfold conditionalAverage; rw [←sub_div,←sum_sub_distrib,abs_div,abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    apply (abs_sum_le_sum_abs _ H).trans
    simpa [mul_comm] using (sum_le_sum (s:=H) (g:=fun _ => b) (fun f hf => bound f hf))
  · simpa [not_nonempty_iff_eq_empty.mp pos,conditionalAverage] using bp

end GTAll.Enumeration
