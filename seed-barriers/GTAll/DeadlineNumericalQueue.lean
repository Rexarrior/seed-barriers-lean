import GTAll.EarlyRankExpansion
import GTAll.HybridRanks

namespace GTAll.Quenched
open Finset
open Classical

/-- Exact splitting of genuine row births at a common (possibly random) total rank. -/
theorem birth_split_classes {V : Type*} [DecidableEq V] (L seed : Finset V)
    (q : V → ℕ) (n : ℕ) (J : V → Fin n → Bool) (r : ℕ) :
    (bornOutside L seed q n J r).card=(bornOutside (L.filter (fun v => q v=2)) seed q n J r).card+
      (bornOutside (L.filter (fun v => q v≠2)) seed q n J r).card := by
  let X := bornOutside L seed q n J r
  have left : X.filter (fun v => q v=2)=bornOutside (L.filter (fun v => q v=2)) seed q n J r := by
    ext v; simp [X,bornOutside,and_assoc,and_left_comm,and_comm]
  have right : X.filter (fun v => q v≠2)=bornOutside (L.filter (fun v => q v≠2)) seed q n J r := by
    ext v; simp [X,bornOutside,and_assoc,and_left_comm,and_comm]
  rw [←left,←right]
  exact (filter_card_add_filter_neg_card_eq_card (s:=X) (p:=fun v => q v=2)).symm

/-- Uniform deterministic error for the retained queue on a word satisfying
the component, two-hit, and higher-row tests. All seed and binomial biases
are included, along with the random rank's quadratic replacement. -/
theorem numerical_deadline_queue {p M N k k₀ B₂ B₃ ρ h R t b εq : ℝ} (pos : 0≤p) (p1 : p≤1)
    (np : 0≤N) (nm : N≤M) (r : ℕ) (rank : (r:ℝ)≤R) (rp : 0≤ρ) (ub : ρ≤R)
    (dev : |(r:ℝ)-ρ|≤t) (two : |B₂-N*twoBirth p r|≤b) (other : 0≤B₃)
    (three : B₃≤b) (seed : |k-k₀|≤εq) :
    |(k+B₂+B₃-h)-(k₀+M*p^2*ρ^2/2-h)|≤εq+2*b+
      N*((p*R)^3/3+p^2*R/2)+(M-N)*p^2*R^2/2+M*p^2*R*t := by
  have rn : (0:ℝ)≤r := Nat.cast_nonneg _
  have rnR := rn.trans rank
  have mp := np.trans nm
  have diffp := sub_nonneg.mpr nm
  have replace := two_birth_mean_replacement pos p1 np nm r
  have poly : N*((p*(r:ℝ))^3/3+p^2*r/2)+(M-N)*p^2*(r:ℝ)^2/2≤
      N*((p*R)^3/3+p^2*R/2)+(M-N)*p^2*R^2/2 := by gcongr
  have quad : |(r:ℝ)^2-ρ^2|≤t*(2*R) := by
    rw [sq_sub_sq,mul_comm ((r:ℝ)+ρ),abs_mul,abs_of_nonneg (add_nonneg rn rp)]
    exact mul_le_mul dev (by linarith) (by positivity) ((abs_nonneg _).trans dev)
  have diff : |M*p^2*(r:ℝ)^2/2-M*p^2*ρ^2/2|≤M*p^2*R*t := by
    rw [show M*p^2*(r:ℝ)^2/2-M*p^2*ρ^2/2=(M*p^2/2)*((r:ℝ)^2-ρ^2) by ring,
      abs_mul,abs_of_nonneg (by positivity : 0≤M*p^2/2)]
    exact (mul_le_mul_of_nonneg_left quad (by positivity)).trans_eq (by ring)
  have tri := abs_add_le (k-k₀) (B₂-N*twoBirth p r)
  have tr2 := abs_add_le ((k-k₀)+(B₂-N*twoBirth p r)) B₃
  have tr3 := abs_add_le (((k-k₀)+(B₂-N*twoBirth p r))+B₃) (N*twoBirth p r-M*p^2*(r:ℝ)^2/2)
  have tr4 := abs_add_le ((((k-k₀)+(B₂-N*twoBirth p r))+B₃)+(N*twoBirth p r-M*p^2*(r:ℝ)^2/2))
    (M*p^2*(r:ℝ)^2/2-M*p^2*ρ^2/2)
  rw [abs_of_nonneg other] at tr2
  have eq : (k+B₂+B₃-h)-(k₀+M*p^2*ρ^2/2-h)=((((k-k₀)+(B₂-N*twoBirth p r))+B₃)+
      (N*twoBirth p r-M*p^2*(r:ℝ)^2/2))+(M*p^2*(r:ℝ)^2/2-M*p^2*ρ^2/2) := by ring
  rw [eq]
  linarith only [tri,tr2,tr3,tr4,seed,two,three,replace,poly,diff]

end GTAll.Quenched
