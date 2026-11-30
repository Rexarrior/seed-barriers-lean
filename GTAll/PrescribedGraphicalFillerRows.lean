import GTAll.PrescribedTwoRegularPopulation
import GTAll.PrescribedTwoPopulationMoments
namespace GTAll.Prescribed
open Finset

def populationHalves (n : ℕ) : Fin n ≃ (Fin (n/2) ⊕ Fin (n-n/2)) :=
  (finCongr (show n=n/2+(n-n/2) by omega)).trans finSumFinEquiv.symm

/-- The unused small sizes receive the empty graph. Once the classes have
room, precisely the prescribed pair of even regular degrees is realized;
this applies to odd as well as even total population. -/
def fillerDegree (n u v : ℕ) (i : Fin n) : ℕ :=
  if 2*u<n/2 ∧ 2*v<n-n/2 then Sum.elim (fun _ => 2*u) (fun _ => 2*v) (populationHalves n i) else 0

theorem filler_degree_graphical (n u v : ℕ) : listGraphical (fillerDegree n u v) := by
  by_cases h : 2*u<n/2 ∧ 2*v<n-n/2
  · change listGraphical (fun i => fillerDegree n u v i)
    simpa only [fillerDegree,if_pos h] using two_even_regular_classes (populationHalves n) h.1 h.2
  · refine ⟨⊥,fun i => ?_⟩
    simp [fillerDegree,h,SimpleGraph.neighborSet]

theorem filler_active_rows (n u v : ℕ) (h : 2*u<n/2 ∧ 2*v<n-n/2) (hu : 0<u) (hv : 0<v) :
    let j := fillerDegree n u v
    let d := mean (fun i => (j i:ℝ))
    (∀ i,0<j i) ∧ d=(n:ℝ)⁻¹*(((n/2:ℕ):ℝ)*(2*u)+((n-n/2:ℕ):ℝ)*(2*v)) ∧
    mean (fun i => ((j i:ℝ)-d)^2)=((n/2:ℕ):ℝ)*((n-n/2:ℕ):ℝ)*((2*(u:ℝ))-(2*(v:ℝ)))^2/n^2 := by
  intro j d
  have np : 0<n := by omega
  refine ⟨?_,?_,?_⟩
  · intro i
    simp only [j,fillerDegree,if_pos h]
    cases populationHalves n i with
    | inl _ => exact Nat.mul_pos (by decide : 0<(2:ℕ)) hu
    | inr _ => exact Nat.mul_pos (by decide : 0<(2:ℕ)) hv
  · simpa only [j,d,fillerDegree,if_pos h,Nat.cast_mul,Nat.cast_ofNat] using
      two_population_moment (populationHalves n) (2*u) (2*v) (fun k => (k:ℝ))
  · simpa only [j,d,fillerDegree,if_pos h,Nat.cast_mul,Nat.cast_ofNat] using
      two_population_variance (populationHalves n) (2*u) (2*v) np
end GTAll.Prescribed
