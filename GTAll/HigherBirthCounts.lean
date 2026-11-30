import GTAll.EnergyIncident
import GTAll.ServiceMoments

namespace GTAll.Quenched
open Finset GTAll.Energy GTAll.Revealment
open Classical

/-- An r-subset witness bounds the probability of r or more marks in any
    specified subset of a completed Bernoulli row. -/
theorem mark_subset_tail {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset ι) (r : ℕ)
    {p : ℝ} (pos : 0<p) (top : p<1) :
    GTAll.Revealment.expect (fun _ => p)
      (fun x => if r≤(I.filter (fun i => x i=true)).card then (1:ℝ) else 0) ≤
      (I.card.choose r:ℝ)*p^r := by
  let S := I.powersetCard r
  have nn (a : Finset ι) (x : Bits ι) : 0≤allPresent a x := by
    unfold allPresent; split <;> norm_num
  have point (x : Bits ι) :
      (if r≤(I.filter (fun i => x i=true)).card then (1:ℝ) else 0)≤∑ a∈S,allPresent a x := by
    split
    · rename_i le
      obtain ⟨a,sub,size⟩ := exists_subset_card_eq le
      have ha : a∈S := mem_powersetCard.mpr ⟨sub.trans (filter_subset _ _),size⟩
      have one : allPresent a x=1 := if_pos (fun i hi => (mem_filter.mp (sub hi)).2)
      rw [←one]; exact single_le_sum (fun t _ => nn t x) ha
    · exact sum_nonneg (fun a _ => nn a x)
  apply (expect_mono (fun _ => p) (fun _ => ⟨pos,top⟩) point).trans_eq
  rw [GTAll.Service.finite_expect_sum]
  calc
    _ = ∑ _a∈S,p^r := sum_congr rfl (fun a ha => by rw [integral_allPresent,(mem_powersetCard.mp ha).2])
    _ = _ := by simp [S,card_powersetCard,nsmul_eq_mul]

variable {V : Type*} [Fintype V] [DecidableEq V]

def higherBirths (T : Finset V) (q : V → ℕ) (n : ℕ) (x : Bits (V × Fin n)) (r : ℕ) :=
  T.filter fun u => q u≤((univ.filter (fun i : Fin n => i.val<r)).filter (fun i => x (u,i)=true)).card

/-- The rank may be data-dependent and need only be bounded by R.
    This estimate uses the full original completed J array in one
    expectation and allows arbitrary thresholds at least three. -/
theorem higher_birth_count_bound (T : Finset V) (q : V → ℕ) (three : ∀ u∈T,3≤q u)
    (n R : ℕ) (room : R≤n) (time : Bits (V × Fin n) → ℕ) (cap : ∀ x,time x≤R)
    {p : ℝ} (pos : 0<p) (top : p<1) :
    GTAll.Revealment.expect (fun _ => p) (fun x => ((higherBirths T q n x (time x)).card:ℝ)) ≤
      (T.card:ℝ)*(R.choose 3:ℝ)*p^3 := by
  let row (u : V) : Fin R ↪ V × Fin n := ⟨fun i => (u,i.castLE room),fun i j h =>
    Fin.ext (congrArg (fun a : V × Fin n => a.2.val) h)⟩
  let B (u : V) := univ.map (row u)
  let witness (u : V) (x : Bits (V × Fin n)) := if 3≤((B u).filter (fun i => x i=true)).card then (1:ℝ) else 0
  have localBound (u : V) : GTAll.Revealment.expect (fun _ => p) (witness u)≤(R.choose 3:ℝ)*p^3 := by
    simpa [witness,B] using mark_subset_tail (B u) 3 pos top
  have paid (u : V) (x : Bits (V × Fin n)) (hu : u∈higherBirths T q n x (time x)) : witness u x=1 := by
    obtain ⟨member,count⟩ := mem_filter.mp hu
    let rows := (univ.filter (fun i : Fin n => i.val<time x)).filter (fun i => x (u,i)=true)
    let address : Fin n ↪ V × Fin n := ⟨fun i => (u,i),fun _ _ h => congrArg Prod.snd h⟩
    have sub : rows.map address ⊆ (B u).filter (fun i => x i=true) := by
      intro v hv; obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
      have h := mem_filter.mp hi
      have early : i.val<R := lt_of_lt_of_le (mem_filter.mp h.1).2 (cap x)
      exact mem_filter.mpr ⟨mem_map.mpr ⟨⟨i.val,early⟩,mem_univ _,rfl⟩,h.2⟩
    have le := card_le_card sub
    rw [card_map] at le
    exact if_pos (((three u member).trans count).trans le)
  have point (x : Bits (V × Fin n)) : ((higherBirths T q n x (time x)).card:ℝ)≤∑ u∈T,witness u x := by
    calc
      _ = ∑ u∈higherBirths T q n x (time x),witness u x := by
        rw [sum_congr rfl (fun u h => paid u x h)]; simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun u _ _ => by unfold witness; split <;> norm_num)
  apply (expect_mono (fun _ => p) (fun _ => ⟨pos,top⟩) point).trans
  rw [GTAll.Service.finite_expect_sum]
  exact (sum_le_sum (fun u _ => localBound u)).trans_eq (by simp [nsmul_eq_mul,mul_assoc])

end GTAll.Quenched
