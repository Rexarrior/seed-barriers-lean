import GTAll.ClockEndpoints
import GTAll.UniformCompletedPairing

namespace GTAll.Endpoints
open MeasureTheory Finset GTAll.ClockQueue GTAll.Clocks GTAll.Pairing
set_option autoImplicit false
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- After an early halt the latent activation test at any later time contains
    all vertices active at the end of this same physical exploration. -/
theorem clock_early_hits (owner : E → V) (R : V → ℕ) (S : Finset V) (time : E → ℝ)
    (pos : ∀ e,0<time e) (inj : Function.Injective time) {τ u : ℝ} {s c p}
    (path : Journey owner R S time 0 univ ∅ τ s c p) (after : τ≤u) :
    active owner R S c⊆active owner R S (expiredSet time u) := by
  have final := (journey_times owner R S time pos inj path ClockTrace.start).2.2.1
  have state := mark_state owner R S time pos inj final
  have eq := (latent_agreement owner R S time state le_rfl (fun e he _ => state.ahead e he)).1
  rw [←eq]
  exact active_mono owner R S (fun e he => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp he).2).trans after⟩)

/-- Both terminal closure inclusions for the actual matching, with either
    location of the common deterministic test time relative to extinction. -/
theorem simple_closure_at_test {n : ℕ} [Nonempty (Fin n)] (owner : Fin n → V) (R : V → ℕ) (S : Finset V)
    (k : ℕ) (even : n=2*k) (incident : ∃ e,owner e∈S) :
    ∀ᵐ w ∂Measure.pi (fun _ : Fin n => lifetime),∀ u : ℝ,
      let f := pairMate (allPairs owner R S k w)
      let τ := haltTime owner R S k w
      ∀ (simple : SimpleEnds owner f) [DecidableRel (matchGraph owner f (output_is_pairing owner R S k even w).1 simple).Adj],
      let T := GTAll.closure (matchGraph owner f (output_is_pairing owner R S k even w).1 simple) R S
      (τ≤u → T⊆active owner R S (expiredSet w u)) ∧
        (u≤τ → active owner R S (expiredSet w u)⊆T) := by
  filter_upwards [physical_path owner R S k even incident,clocks_positive n,clocks_injective n] with w info pos inj
  intro u
  obtain ⟨_,_,_,_,_,s,c,path,cl⟩ := info
  dsimp only; intro simple dec
  rw [←cl simple]
  exact ⟨clock_early_hits owner R S w pos inj path,clock_passage_hits owner R S w pos inj path⟩

/-- A signed queue initially nonnegative and equal to minus one at extinction
    turns uniform error bounds into strict stopping and passage events. -/
theorem signed_test {τ t : ℝ} (Q D : ℝ → ℝ) (before : ∀ u,0≤u → u<τ → 0≤Q u) (terminal : Q τ= -1)
    (tp : 0≤τ) (non : 0≤t) {e : ℝ} :
    ((D t< -e-1) → (t≤τ → |Q t-D t|≤e) → τ<t) ∧
    ((∀ u∈Set.Icc 0 t,e≤D u) → (∀ u∈Set.Icc 0 t,u≤τ → |Q u-D u|≤e) → t<τ) := by
  constructor
  · intro neg good; by_contra! order
    have lim := (abs_le.mp (good order)).2
    rcases order.eq_or_lt with rfl|lt
    · linarith
    · linarith [before _ non lt]
  · intro high good; by_contra! order
    have diff := (abs_le.mp (good τ ⟨tp,order⟩ le_rfl)).1
    linarith [high τ ⟨tp,order⟩]

end GTAll.Endpoints
