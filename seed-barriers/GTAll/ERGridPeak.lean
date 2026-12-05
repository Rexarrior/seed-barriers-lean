import GTAll.Center
import Mathlib.Order.Interval.Set.Monotone

namespace GTAll.ERCenter

open Set
open scoped Classical

def Maximizes (B : ℕ → ℝ) (M t : ℕ) : Prop := t≤M ∧ ∀ j≤M,B j≤B t

/-- A positive initial increment, a negative final increment and strictly decreasing
    increment numerators permit exactly one interior maximum or one adjacent tied pair.
    No strict discrete concavity of the actual heights is needed. -/
theorem grid_peak (B J : ℕ → ℝ) (M : ℕ) (m : 1≤M)
    (start : 0<J 0) (stop : J (M-1)<0)
    (dec : StrictAntiOn J (Iio M))
    (pos : ∀ t<M, 0<J t ↔ B t<B (t+1))
    (neg : ∀ t<M, J t<0 ↔ B (t+1)<B t) :
    ∃ k,0<k ∧ k<M ∧ B 0<B k ∧ J (k-1)>0 ∧ J k≤0 ∧
      (J k=0 → k+1<M) ∧
      ∀ t,Maximizes B M t ↔ t=k ∨ (J k=0 ∧ t=k+1) := by
  have ex : ∃ j,J j≤0 := ⟨M-1,stop.le⟩
  let k := Nat.find ex
  have sk : J k≤0 := Nat.find_spec ex
  have km : k≤M-1 := Nat.find_min' ex stop.le
  have ki : k<M := by omega
  have kz : 0<k := by
    by_contra! h
    have eq : k=0 := by omega
    exact (not_le_of_gt start) (eq ▸ sk)
  have prev (j : ℕ) (hj : j<k) : 0<J j := lt_of_not_ge (Nat.find_min ex hj)
  have after (j : ℕ) (hj : k<j) (hm : j<M) : J j<0 := (dec ki hm hj).trans_le sk
  have rise : StrictMonoOn B (Iic k) := strictMonoOn_Iic_of_lt_succ (fun j hj =>
    (pos j (by omega)).mp (prev j hj))
  have fall : StrictAntiOn B (Icc (k+1) M) := by
    apply strictAntiOn_of_succ_lt ordConnected_Icc
    intro j _ hj hj'
    have j₁ := hj.1; have j₂ : j+1≤M := hj'.2
    exact (neg j (by omega)).mp (after j (by omega) (by omega))
  have kd : B (k+1)≤B k := le_of_not_gt (fun hn => (not_lt_of_ge sk) ((pos k ki).mpr hn))
  have tie : B (k+1)=B k ↔ J k=0 := by
    constructor
    · intro eq; exact le_antisymm sk (le_of_not_gt (fun h => ((neg k ki).mp h).ne eq))
    · intro z; apply le_antisymm kd; exact le_of_not_gt (fun h => ((neg k ki).mpr h).ne z)
  have peak : Maximizes B M k := by
    refine ⟨ki.le,?_⟩; intro j jm
    rcases lt_trichotomy j k with jh|rfl|jh
    · exact (rise jh.le (mem_Iic.mpr le_rfl) jh).le
    · exact le_rfl
    · by_cases eq : j=k+1
      · simpa [eq] using kd
      · exact (fall ⟨le_rfl,(by omega)⟩ ⟨(by omega),jm⟩ (by omega)).le.trans kd
  refine ⟨k,kz,ki,rise (Nat.zero_le _) (mem_Iic.mpr le_rfl) kz,prev _ (by omega),sk,?_,?_⟩
  · intro z
    by_contra! hm
    have ke : k=M-1 := by omega
    rw [ke] at z; exact stop.ne z
  · intro t
    constructor
    · intro ht
      rcases lt_trichotomy t k with h|h|h
      · exact False.elim ((not_le_of_gt (rise h.le (mem_Iic.mpr le_rfl) h)) (ht.2 _ ki.le))
      · exact Or.inl h
      · by_cases e : t=k+1
        · exact Or.inr ⟨tie.mp (by rw [← e]; exact le_antisymm (peak.2 _ ht.1) (ht.2 _ ki.le)),e⟩
        · have tm := ht.1
          have ls := fall (show k+1∈Icc (k+1) M from ⟨le_rfl,by omega⟩)
            (show t∈Icc (k+1) M from ⟨by omega,tm⟩) (by omega)
          exact False.elim ((not_le_of_gt ls) (ht.2 _ (by omega)))
    · rintro (rfl|⟨z,rfl⟩)
      · exact peak
      · exact ⟨by omega,fun j hj => (peak.2 j hj).trans_eq (tie.mpr z).symm⟩

end GTAll.ERCenter
