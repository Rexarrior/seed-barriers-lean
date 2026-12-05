import GTAll.QuenchedUnlimitedDeadlineEntries
namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Revealment GTAll.Energy
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- Exact normalized physical field at the actual deadline rank on the
unrestricted terminal word. The same original bits determine both sides. -/
theorem unlimited_completed_deadline_field (M : Model V C) (g : Geometry M) (order : List (C×V))
    (uniq : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (scan : ∀ v,v∈M.scan) (b : Edges V) (τ p α : ℝ) (f : ℕ) (fill : PhysicalCell V f (Fintype.card V) → Bool) :
    let N := Fintype.card V
    let U := {withCaps M N (N+1) with deadline:=none}
    let s := initial order (∅ : Finset C)
    let st := fullState M order b τ
    let h := (M.slow∩labels st.history).card
    let W := wordColumns U (physicalWord U b f N s fill)
    h≤f → originalField M order b τ p α=α*∑ c,(if c∈s.seen then 0 else ((members M c).card:ℝ))*
      normalizedEntry p (members M c).card h (if columnTime f (members M c).card (W c)≤h then 1 else 0) := by
  intro N U s st h W room
  have entries := unlimited_completed_deadline_entries M g order uniq fixed scan b τ f fill room
  change α*(∑ c∈univ \ s.seen,(members M c).card*normalizedEntry p _ h (if c∈st.seen then 1 else 0))=_
  apply congrArg (α*·)
  rw [show univ \ s.seen=univ.filter (fun c => c∉s.seen) by ext c; simp,sum_filter]
  apply sum_congr rfl
  intro c _
  by_cases own : c∈s.seen
  · simp [own]
  · have hit : c∈st.seen ↔ columnTime f (members M c).card (W c)≤h := (entries c).trans (or_iff_right own)
    simp [own,hit]
end GTAll.Service
