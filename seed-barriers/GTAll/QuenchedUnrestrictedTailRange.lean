import GTAll.QuenchedUnrestrictedSeedTail
namespace GTAll.Service
open Finset Set MeasureTheory Filter Topology Real GTAll.Quenched GTAll.Marks GTAll.Clocks GTAll.Revealment GTAll.Energy GTAll.Path GTAll.ERCenter
open Classical
attribute [local instance 2000] frozenFourierFinEq
attribute [local instance] fourierExactMeas fourierExactDisc errorSeedSpace errorSeedDiscrete
theorem unrestricted_seed_tail_range {n k : ℕ} (r : Fin n → ℕ) (H : SimpleGraph (Ordinary r))
    [DecidableEq H.ConnectedComponent] (S : ExactSeeds n k) (ord scan : Equiv.Perm (Fin n))
    (walk : H.ConnectedComponent → Fin n → Equiv.Perm (Fin n)) (d q c B J K₀ C_A a₀ C₀ C_m kH F u : ℝ)
    (edge : d/n<1) :
    unrestrictedSeedTail r H S ord scan walk d q c B J K₀ C_A a₀ C₀ C_m kH F u edge∈Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg,measureReal_le_one⟩
end GTAll.Service
