import GTAll.StoppedTapeMoments
import GTAll.CompensatedTrace

namespace GTAll.Quenched
open Finset GTAll.Marks
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

private theorem paid_prefix {r : ℕ} (room : r≤n) (f : Fin n → ℝ) :
    (∑ i : Fin n,if i.val<r then f i else 0)=∑ i : Fin r,f (i.castLE room) := by
  let emb : Fin r ↪ Fin n := ⟨Fin.castLE room,fun _ _ e => Fin.ext (congrArg (fun a : Fin n => a.val) e)⟩
  have eq : (univ.filter (fun i : Fin n => i.val<r))=univ.map emb := by
    ext i; constructor
    · intro h; exact mem_map.mpr ⟨⟨i.val,(mem_filter.mp h).2⟩,mem_univ _,Fin.ext rfl⟩
    · intro h; obtain ⟨j,_,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨mem_univ _,j.isLt⟩
  rw [←sum_filter,eq,sum_map]; rfl

noncomputable def rootCollision (u : V) (x : Cell n V → Bool) (a : Cell n V) : ℝ :=
  if rootLive u x a.1.val ∧ a.2∈rootActive u x a.1.val ∧ x a=true then 1 else 0

noncomputable def rootOpportunity (u : V) (x : Cell n V → Bool) (a : Cell n V) : ℝ :=
  if rootLive u x a.1.val ∧ a.2∈rootActive u x a.1.val then 1 else 0

/-- On each original graph, the number of revealed target cells is mT,
    and the total predictable opportunities to waste a mark on an already
    active target are bounded by T squared. -/
theorem physical_root_budget (u : V) (room : Fintype.card V≤n) (b : Address n V → Bool) :
    let x := latent {u} (fun _ => 1) b
    let T := (closure (graph b) (fun _ => 1) {u}).card
    (∑ a : Cell n V,rootGate u a x)=(Fintype.card V:ℝ)*T ∧
      (∑ a : Cell n V,rootOpportunity u x a)≤(T:ℝ)^2 := by
  let x := latent {u} (fun _ => 1) b
  let T := (closure (graph b) (fun _ => 1) {u}).card
  have facts := physical_root_live u room b
  have endRank : T≤n := (graph_extinction room {u} (fun _ => 1) b).1
  have live (h) : rootLive u x h ↔ h<T := facts.1 h
  have row (i : Fin n) : (∑ v : V,rootOpportunity u x (i,v))=
      if i.val<T then ((rootActive u x i.val).card:ℝ) else 0 := by
    by_cases h : i.val<T
    · simp [rootOpportunity,live,h,←sum_filter]
    · simp [rootOpportunity,live,h]
  constructor
  · change (∑ a : Fin n × V,rootGate u a x)=(Fintype.card V:ℝ)*T
    rw [Fintype.sum_prod_type]; simp only [rootGate,live]
    have r (i : Fin n) : (∑ _ : V,if i.val<T then (1:ℝ) else 0)=if i.val<T then (Fintype.card V:ℝ) else 0 := by
      by_cases h : i.val<T <;> simp [h]
    simp_rw [r]
    rw [paid_prefix endRank]; simp [nsmul_eq_mul,mul_comm]
  · change (∑ a : Fin n × V,rootOpportunity u x a)≤(T:ℝ)^2
    rw [Fintype.sum_prod_type]; simp_rw [row]
    rw [paid_prefix endRank]
    calc
      _ ≤ ∑ _ : Fin T,(T:ℝ) := sum_le_sum (fun i _ => by exact_mod_cast facts.2.2 i.val i.isLt.le)
      _ = _ := by simp [nsmul_eq_mul,pow_two]

/-- Pointwise first-passage balance. Every mark through T is either one
    new vertex or one collision. No graph average or branching-process
    approximation enters this equality. -/
theorem physical_root_collision_identity (u : V) (room : Fintype.card V≤n) (b : Address n V → Bool) (p : ℝ) :
    let x := latent {u} (fun _ => 1) b
    let T := (closure (graph b) (fun _ => 1) {u}).card
    (1-Fintype.card V*p)*T=1+(∑ a : Cell n V,rootInnovation u p a x)-(∑ a : Cell n V,rootCollision u x a) := by
  let x := latent {u} (fun _ => 1) b
  let T := (closure (graph b) (fun _ => 1) {u}).card
  let A (h : ℕ) := rootActive u x h
  let D (h : ℕ) : ℝ := ((A (h+1)).card:ℝ)-(A h).card
  have facts := physical_root_live u room b
  have endRank : T≤n := (graph_extinction room {u} (fun _ => 1) b).1
  have live (h) : rootLive u x h ↔ h<T := facts.1 h
  have base : A 0={u} := by ext v; simp [A,rootActive,active,count]
  have telesc := GTAll.Service.physical_telescope T (fun h => ((A h).card:ℝ)-1) D
    (by change ((A 0).card:ℝ)-1=0; rw [base,card_singleton]; norm_num) (fun j _ => by dsimp [D]; ring)
  have row (i : Fin n) : (∑ v : V,(rootInnovation u p (i,v) x-rootCollision u x (i,v)+p*rootGate u (i,v) x))=
      if i.val<T then D i.val else 0 := by
    by_cases on : i.val<T
    · let N := univ.filter (fun v => v∉A i.val ∧ x (i,v)=true)
      have growth : (A (i.val+1)).card=(A i.val).card+N.card := root_row_growth u x i
      have gain : D i.val=(N.card:ℝ) := by dsimp [D]; rw [growth]; push_cast; ring
      rw [if_pos on,gain]
      calc
        _ = ∑ v : V,if v∈N then (1:ℝ) else 0 := by
          apply sum_congr rfl; intro v _
          by_cases yes : v∈A i.val <;> cases bit : x (i,v) <;>
            simp [rootInnovation,rootGate,rootCollision,centeredMark,live,on,N,A] at yes ⊢ <;> simp_all
        _ = _ := by simp
    · simp [rootInnovation,rootGate,rootCollision,live,on]
  have payment := (physical_root_budget u room b).1
  have total : (∑ a : Cell n V,(rootInnovation u p a x-rootCollision u x a+p*rootGate u a x))=(T:ℝ)-1 := by
    rw [Fintype.sum_prod_type]; simp_rw [row]
    rw [paid_prefix endRank]; change (∑ i : Fin T,D i.val)=(T:ℝ)-1
    rw [telesc]; change ((A T).card:ℝ)-1=_
    rw [show (A T).card=T from facts.2.1]
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum] at total
  change (∑ a : Cell n V,rootGate u a x)=(Fintype.card V:ℝ)*T at payment
  change (1-Fintype.card V*p)*T=1+(∑ a,rootInnovation u p a x)-(∑ a,rootCollision u x a)
  rw [payment] at total; linarith only [total]

end GTAll.Quenched
