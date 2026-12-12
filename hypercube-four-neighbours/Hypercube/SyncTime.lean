import Hypercube.Dynamics

namespace Hypercube.Time
open OMA.S_opg_extremal_4_neighbour_bootstrap_percolation_in_the_hypercube
noncomputable section

abbrev Vertex (d : ℕ) := Fin d → Bool
def dist {d : ℕ} (x y : Vertex d) : ℕ :=
  (Finset.univ.filter (fun i => x i ≠ y i)).card

def time {d : ℕ} (A : Set (Vertex d)) : WithTop ℕ :=
  ⨅ n : ℕ, ⨅ (_ : infectIter (hypercube d) 4 A n = Set.univ), (n : WithTop ℕ)

def t (d : ℕ) : WithTop ℕ :=
  ⨅ A : Set (Vertex d), ⨅ (_ : A.ncard = m (hypercube d) 4), time A

def tR (d R : ℕ) (o : Vertex d) : WithTop ℕ :=
  ⨅ A : Set (Vertex d), ⨅ (_ : A.ncard = m (hypercube d) 4),
    ⨅ (_ : ∀ x ∈ A, dist x o ≤ R), time A

theorem time_le {d n : ℕ} {A : Set (Vertex d)}
    (h : infectIter (hypercube d) 4 A n = Set.univ) : time A ≤ n :=
  iInf₂_le n h

theorem tR_le {d R : ℕ} {o : Vertex d} {A : Set (Vertex d)}
    (h : A.ncard = m (hypercube d) 4) (hR : ∀ x ∈ A, dist x o ≤ R) :
    tR d R o ≤ time A := (iInf₂_le A h).trans (iInf_le _ hR)

theorem t_le_tR (d R : ℕ) (o : Vertex d) : t d ≤ tR d R o := by
  apply le_iInf; intro A; apply le_iInf; intro h; apply le_iInf; intro _
  exact iInf₂_le A h

end
end Hypercube.Time
