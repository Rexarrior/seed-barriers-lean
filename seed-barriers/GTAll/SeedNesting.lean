import GTAll.PermutedSeeds
import GTAll.Closure

namespace GTAll.SeedCoupling
open Finset MeasureTheory GTAll.Clocks

set_option autoImplicit false

def baseSegment {n a : ℕ} (ha : a≤n) : Finset (Fin n) := univ.map (Fin.castLEEmb ha)
def segment {n a : ℕ} (ha : a≤n) (π : Equiv.Perm (Fin n)) := (baseSegment ha).map π.toEmbedding

theorem segment_card {n a : ℕ} (ha : a≤n) (π : Equiv.Perm (Fin n)) : (segment ha π).card=a := by
  simp [segment,baseSegment]

theorem segment_nested {n a b : ℕ} (ha : a≤n) (hb : b≤n) (ab : a≤b) (π : Equiv.Perm (Fin n)) :
    segment ha π⊆segment hb π := by
  apply Finset.map_subset_map.mpr
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  exact mem_map.mpr ⟨Fin.castLE ab j,mem_univ _,Fin.ext rfl⟩

theorem segment_law {n a : ℕ} (ha : a≤n) [MeasurableSpace (Equiv.Perm (Fin n))]
    [DiscreteMeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSpace (Finset (Fin n))]
    [DiscreteMeasurableSpace (Finset (Fin n))] :
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toMeasure.map (segment ha)=seeds a (by simpa using ha) := by
  have h := uniform_image (baseSegment ha)
  simpa only [imageSet,segment,baseSegment,card_map,card_univ,Fintype.card_fin] using h

theorem coupled_closure {n a b : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (R : Fin n → ℕ)
    (ha : a≤n) (hb : b≤n) (ab : a≤b) (π : Equiv.Perm (Fin n)) :
    closure G R (segment ha π)⊆closure G R (segment hb π) :=
  closure_mono G R (segment_nested ha hb ab π)

end GTAll.SeedCoupling
