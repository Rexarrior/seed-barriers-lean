import GTAll.PairingMultiplicityClosure
import GTAll.ClockClosureTest
namespace GTAll.ClockQueue
open Finset GTAll.Pairing GTAll.Clocks GTAll.Endpoints MeasureTheory
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The original clock trajectory stops at the least multiplicity-counting
closure of every full matching extending its active prefix. No conditioning,
no incident seed and no simplicity assumption are needed. -/
theorem multigraph_extinction_actual {n : ℕ} [Nonempty (Fin n)] (owner : Fin n → V) (R : V → ℕ)
    (S : Finset V) (k : ℕ) (even : n=2*k) :
    ∀ᵐ time ∂Measure.pi (fun _ : Fin n => lifetime),
      let p := activePrefix owner R S k ∅ (priorityList (Tuple.sort time))
      let τ := haltTime owner R S k time
      ∃ s b,Journey owner R S time 0 univ ∅ τ s b p ∧
        (∀ f : Fin n → Fin n,Mate univ f → (∀ e∈p,f e.1=e.2) →
          active owner R S b=pairingClosure owner f R S) ∧
        active owner R S b=pairingClosure owner (pairMate (allPairs owner R S k time)) R S ∧
        (∀ u : ℝ,(τ≤u → active owner R S b⊆active owner R S (expiredSet time u)) ∧
          (u≤τ → active owner R S (expiredSet time u)⊆active owner R S b)) := by
  filter_upwards [stopped_exploration owner R S k even,clocks_positive n,clocks_injective n] with time run pos inj
  obtain ⟨τ,s,b,p,path,pre,eq,_,_,_,_⟩ := run
  have ht : haltTime owner R S k time=τ := by unfold haltTime;rw [←eq];exact journey_finish path
  dsimp only;rw [←eq,ht]
  have stop := (journey_times owner R S time pos inj path ClockTrace.start).2.2.2
  have all (f : Fin n → Fin n) (mf : Mate univ f) (agrees : ∀ e∈p,f e.1=e.2) :=
    terminal_multiplicity_closure owner R S f mf (journey_reach owner R S time f path Reach.start agrees) stop
  have law := output_is_pairing owner R S k even time
  exact ⟨s,b,path,all,all _ law.1 (fun e he => law.2.1 e (pre.subset he)),
    fun _ => ⟨clock_early_hits owner R S time pos inj path,clock_passage_hits owner R S time pos inj path⟩⟩
end GTAll.ClockQueue
