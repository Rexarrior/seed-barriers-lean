import GTAll.CapOverflow

namespace GTAll.ClockQueue
open Finset MeasureTheory GTAll.Clocks
set_option autoImplicit false

/-- Each physical partner revealed by h contributes a distinct previously
    unreserved end in the original supply of expired clocks. -/
theorem rings_le_expired {E : Type*} [Fintype E] [DecidableEq E] (w : E → ℝ) (p : List (E × E))
    (order : p.Pairwise (fun a b => w a.2<w b.2)) (h : ℝ) :
    ringsBy w p h≤(expiredSet w h).card := by
  let l := p.filter (fun e => decide (w e.2≤h))
  have sub : l.Sublist p := List.filter_sublist
  have pair := order.sublist sub
  have nod : (l.map Prod.snd).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact pair.imp (fun {a b} lt eq => (ne_of_lt lt) (congrArg w eq))
  change l.length≤_
  rw [←List.length_map (as:=l) Prod.snd,←List.toFinset_card_of_nodup nod]
  apply card_le_card
  intro e he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  exact mem_filter.mpr ⟨mem_univ _,of_decide_eq_true (List.mem_filter.mp hv).2⟩

theorem physical_cap {n k : ℕ} [Nonempty (Fin n)] {V : Type*} [Fintype V] [DecidableEq V] (owner : Fin n → V)
    (R : V → ℕ) (S : Finset V) (even : n=2*k) (incident : ∃ e,owner e∈S) {h : ℝ} {m : ℕ} (hp : 0≤h) (cap : 4*n*h≤(m:ℝ)) :
    (Measure.pi (fun _ : Fin n => lifetime)).real {w | m≤ringsBy w (activePrefix owner R S k ∅ (priorityList (Tuple.sort w))) h}
      ≤Real.exp (-(m:ℝ)/2) := by
  apply le_trans _ (expired_supply hp cap)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [physical_path owner R S k even incident,clocks_positive n,clocks_injective n] with w path positive inj hit
  obtain ⟨_,_,_,_,_,s,b,history,_⟩ := path
  exact hit.trans (rings_le_expired w _ (strictly_ordered_rings owner R S w positive inj history ClockTrace.start) h)
end GTAll.ClockQueue
