import GTAll.ResidualPartnerSwitchCount
import GTAll.SimpleGraphLaw
namespace GTAll.Enumeration
open Finset GTAll.GraphPorts GTAll.Clocks MeasureTheory
open Classical
variable {E V : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]

private theorem sum_card_event {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ i,if p i then (1:ℕ) else 0)=Nat.card {i // p i} := by
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole]

/-- Count the uv edge in the actual labelled simple-graph class with its
constant number of port assignments. Each oriented candidate has at most
rᵤrᵥ inverse choices over all pairs of ports at u,v. -/
theorem residual_simple_edge_count (owner : E → V) (D : ℕ) (cap : ∀ v,(ownerRow owner v).card≤D) (u v : V) :
    Nat.card {g : DegreeGraphs owner // g.val.Adj u v}*(Fintype.card E-2*((D+1)*D))≤
      Nat.card (DegreeGraphs owner)*(Fintype.card (Port owner u)*Fintype.card (Port owner v)) := by
  let H := SimpleFunctions owner
  let G := DegreeGraphs owner
  letI : Fintype H := Fintype.ofFinite _
  letI : Fintype G := Fintype.ofFinite _
  letI (g : G) : Fintype (Fiber owner g.val) := by unfold Fiber;infer_instance
  let L := Fintype.card E-2*((D+1)*D)
  let A := ∏ i,(Fintype.card (Port owner i)).factorial
  have ap : 0<A := prod_pos fun i _ => Nat.factorial_pos _
  let edge (g : G) := if g.val.Adj u v then (1:ℕ) else 0
  let inc (f : H) (x : Port owner u) (y : Port owner v) := if f.val x.val=y.val then (1:ℕ) else 0
  have fibre (g : G) : Fintype.card (Fiber owner g.val)=A := by
    rw [←Nat.card_eq_fintype_card];apply fiber_card
    intro i;rw [←SimpleGraph.card_neighborSet_eq_degree,←Nat.card_eq_fintype_card];exact g.property i
  have graphs : (∑ f : H,edge ((splitGraph owner f).1)) = Nat.card {g : G // g.val.Adj u v}*A := by
    rw [(splitGraph owner).sum_comp (fun z => edge z.1),Fintype.sum_sigma]
    have one (g : G) : (∑ _f : Fiber owner g.val,edge g)=edge g*A := by simp [fibre,mul_comm]
    simp_rw [one]
    rw [←sum_mul];exact congrArg (fun n => n*A) (sum_card_event (fun g : G => g.val.Adj u v))
  have indicator (f : H) : edge ((splitGraph owner f).1) ≤ ∑ x,∑ y,inc f x y := by
    by_cases h : ((splitGraph owner f).1).val.Adj u v
    · simp only [edge,if_pos h]
      have he := (((splitGraph owner f).2.property.2.2) u v).mp h
      obtain ⟨e,eu,ev⟩ := he
      let x : Port owner u := ⟨e,eu⟩
      let y : Port owner v := ⟨f.val e,ev⟩
      exact (show 1=inc f x y by simp [inc,x,y]).le.trans
        ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ y)).trans
          (single_le_sum (f:=fun a => ∑ b,inc f a b) (fun _ _ => Nat.zero_le _) (mem_univ x)))
    · simp [edge,h]
  have pair (x : Port owner u) (y : Port owner v) : (∑ f : H,inc f x y)*L≤Nat.card H := by
    dsimp only [inc];rw [sum_card_event]
    exact residual_partner_switch_count owner D cap x.val y.val
  have bound : (∑ f : H,edge ((splitGraph owner f).1))*L≤ (Fintype.card (Port owner u)*Fintype.card (Port owner v))*Nat.card H := by
    apply (Nat.mul_le_mul_right L (sum_le_sum (fun i _ => indicator i))).trans
    rw [sum_comm (s:=univ (α:=H)) (t:=univ (α:=Port owner u))]
    simp_rw [sum_comm (s:=univ (α:=H)) (t:=univ (α:=Port owner v))]
    simp_rw [sum_mul]
    apply (sum_le_sum (fun x _ => sum_le_sum (fun y _ => (by simpa only [sum_mul] using pair x y)))).trans_eq
    simp [mul_assoc]
  rw [graphs,show Nat.card H=Nat.card G*A from simple_card owner] at bound
  apply le_of_mul_le_mul_right _ ap
  convert bound using 1 <;> ring

/-- Uniform residual simple graph edge price in the units printed in §5. -/
theorem uniform_residual_simple_edge_price (owner : E → V) (D : ℕ) (cap : ∀ v,(ownerRow owner v).card≤D)
    (dp : 1≤D) (room : 8*D^2<Fintype.card E) (u v : V)
    [Fintype (DegreeGraphs owner)] [Nonempty (DegreeGraphs owner)]
    [MeasurableSpace (DegreeGraphs owner)] [DiscreteMeasurableSpace (DegreeGraphs owner)] :
    (PMF.uniformOfFintype (DegreeGraphs owner)).toMeasure.real {g | g.val.Adj u v}≤
      ((Fintype.card (Port owner u):ℝ)*Fintype.card (Port owner v))/((Fintype.card E:ℝ)-8*(D:ℝ)^2) := by
  let G := DegreeGraphs owner
  let A := {g : G | g.val.Adj u v}
  have b := residual_simple_edge_count owner D cap u v
  have small : 2*((D+1)*D)≤8*D^2 := by nlinarith only [Nat.mul_le_mul_right D dp,sq_nonneg (D:ℤ)]
  have k : Nat.card A*(Fintype.card E-8*D^2)≤Nat.card G*(Fintype.card (Port owner u)*Fintype.card (Port owner v)) :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left small _)).trans b
  have np : 0<(Nat.card G:ℝ) := by exact_mod_cast (Nat.card_pos (α:=G))
  have rp : 0<(Fintype.card E:ℝ)-8*(D:ℝ)^2 := sub_pos.mpr (by exact_mod_cast room)
  change (PMF.uniformOfFintype G).toMeasure.real A≤_
  rw [measureReal_def,PMF.toMeasure_uniformOfFintype_apply A MeasurableSet.of_discrete,ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast]
  rw [←Nat.card_eq_fintype_card (α:=A),←Nat.card_eq_fintype_card (α:=G)]
  apply (div_le_div_iff₀ np rp).mpr
  have z := (show (Nat.card A:ℝ)*(Fintype.card E-8*D^2:ℕ)≤(Nat.card G:ℝ)*(Fintype.card (Port owner u)*Fintype.card (Port owner v)) by exact_mod_cast k)
  push_cast [Nat.cast_sub room.le] at z
  linarith only [z]
end GTAll.Enumeration
