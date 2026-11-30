import GTAll.ERMarkedVariance
import GTAll.PrescribedMixture
import GTAll.Energy
import Mathlib.Probability.Distributions.Uniform

namespace GTAll.Clocks

open GTAll.Rows GTAll.Marks GTAll.ERCenter Finset MeasureTheory

private theorem bin_add (p : ℝ) (m : ℕ) (f g : ℕ → ℝ) :
    bin p m (fun k => f k+g k)=bin p m f+bin p m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih => simp only [bin,ih,ih (fun k => f (k+1)) (fun k => g (k+1))]; ring

/-- Size bias by the number of still unexpired ends leaves one fewer Bernoulli trial. -/
theorem unused_ends (p : ℝ) (j : ℕ) (f : ℕ → ℝ) :
    bin p j (fun k => ((j:ℝ)-k)*f k)=j*(1-p)*bin p (j-1) f := by
  cases j with
  | zero => simp [bin]
  | succ j =>
    simp only [Nat.add_one_sub_one]
    induction j generalizing f with
    | zero => simp [bin]
    | succ j ih =>
      let m := j+1
      have one (k : ℕ) : (((m+1:ℕ):ℝ)-k)*f k=f k+((m:ℝ)-k)*f k := by push_cast; ring
      have next (k : ℕ) : (((m+1:ℕ):ℝ)-(k+1:ℕ))*f (k+1)=((m:ℝ)-k)*f (k+1) := by push_cast; ring
      change (1-p)*bin p m (fun k => (((m+1:ℕ):ℝ)-k)*f k)+
        p*bin p m (fun k => (((m+1:ℕ):ℝ)-(k+1:ℕ))*f (k+1))=_
      rw [funext one,funext next,bin_add]
      change (1-p)*(bin p (j+1) f+bin p (j+1) (fun k => (((j+1:ℕ):ℝ)-k)*f k))+
        p*bin p (j+1) (fun k => (((j+1:ℕ):ℝ)-k)*f (k+1))=_
      rw [ih f,ih (fun k => f (k+1))]
      simp only [bin,Nat.cast_succ]; ring

theorem weighted_failures (z : ℝ) (j : ℕ) (g : ℕ → ℝ) :
    bin z j (fun k => ((j:ℝ)-k)*(1-g k))=j*(1-z)*(1-bin z (j-1) g) := by
  rw [unused_ends]
  have e : (fun k => 1-g k)=(fun k => (-1)*g k+1) := by funext k; ring
  rw [e,affine]; ring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact seed law on the finite uniform sample of a vertices. -/
noncomputable def seedOptions (a : ℕ) := (univ : Finset V).powersetCard a

omit [DecidableEq V] in
theorem seed_nonempty (a : ℕ) (ha : a≤Fintype.card V) : (seedOptions (V:=V) a).Nonempty := by
  apply card_pos.mp
  simpa [seedOptions,card_powersetCard] using Nat.choose_pos ha

theorem seed_probability (a : ℕ) (ha : a≤Fintype.card V) (v : V) :
    let M := seedOptions (V:=V) a
    ((M.filter (fun S => v∈S)).card:ℝ)/M.card=a/(Fintype.card V:ℝ) := by
  have hn : 0<Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have nc := Nat.choose_pos ha
  cases a with
  | zero => simp [seedOptions]; ext S; simp +contextual
  | succ k =>
    have h := GTAll.Energy.parent_frequency (univ : Finset V) v (mem_univ _) k
    simp only [card_univ] at h
    simp only [seedOptions,h,card_powersetCard,card_univ]
    have eq := GTAll.Energy.gain_coefficient (Fintype.card V) (k+1) (by omega) hn
    simp only [Nat.add_one_sub_one] at eq
    apply (div_eq_div_iff (by exact_mod_cast nc.ne') (by exact_mod_cast hn.ne')).mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using eq.symm :
      (Fintype.card V-1).choose k*Fintype.card V=(k+1)*(Fintype.card V).choose (k+1))

end GTAll.Clocks
