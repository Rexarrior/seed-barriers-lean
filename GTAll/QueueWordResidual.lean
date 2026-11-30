import GTAll.DeadlineWordCertification
import GTAll.EarlyRankExpansion

namespace GTAll.Service
open Finset GTAll.Quenched GTAll.Path GTAll.Marks GTAll.Revealment
open Classical
variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

/-- Running remainder of the original hybrid queue on every word below the
single terminal rank cutoff. All fluctuations on the right are unrestricted
maxima on deterministic intervals, with the same seed set throughout. -/
theorem early_word_queue_residual (M : Model V C) (order : List (C × V)) (f R : ℕ)
    (p k₀ E : ℝ) (hp : 0≤p) (p1 : p≤1) (ρ : ℕ → ℝ) (w : PhysicalCell V f (Fintype.card V) → Bool) :
    let n := Fintype.card V
    let z (c : C) := (members M c).card
    let seeded := (initial order (∅ : Finset C)).seen
    let L₂ := M.slow.filter (fun v => M.threshold v=2)
    let L₃ := M.slow.filter (fun v => M.threshold v≠2)
    let N := ((L₂ \ M.seed).card:ℝ)
    let T := (L₂.card:ℝ)
    let X := ordinaryMass z seeded f (wordColumns M w)
    let r (h : ℕ) := h+X h
    let Z (h : ℕ) := (X h:ℝ)-expectedMass M seeded p h
    let e (h : ℕ) := (h:ℝ)+expectedMass M seeded p h-ρ h
    let B (L : Finset V) (j : ℕ) := ((bornOutside L M.seed M.threshold n (wordMarks w) j).card:ℝ)
    let Q := hybridQueue M.slow M.seed M.threshold z seeded n f (wordColumns M w) (wordMarks w)
    let Y (h : ℕ) := (Q h:ℝ)-(k₀+T*p^2*(ρ h)^2/2-h)-T*p^2*(ρ h)*Z h
    r f≤R → running e f≤E →
    running Y f≤|((M.slow∩M.seed).card:ℝ)-k₀|+running (fun j => B L₂ j-N*twoBirth p j) R+B L₃ R+
      (N*((p*R)^3/3+p^2*R/2)+(T-N)*p^2*(R:ℝ)^2/2)+
      (T*p^2/2)*((2*R+E)*running e f+(running Z f)^2) := by
  let n := Fintype.card V
  let z (c : C) := (members M c).card
  let seeded := (initial order (∅ : Finset C)).seen
  let L₂ := M.slow.filter (fun v => M.threshold v=2)
  let L₃ := M.slow.filter (fun v => M.threshold v≠2)
  let N := ((L₂ \ M.seed).card:ℝ)
  let T := (L₂.card:ℝ)
  let X := ordinaryMass z seeded f (wordColumns M w)
  let r (h : ℕ) := h+X h
  let Z (h : ℕ) := (X h:ℝ)-expectedMass M seeded p h
  let e (h : ℕ) := (h:ℝ)+expectedMass M seeded p h-ρ h
  let B (L : Finset V) (j : ℕ) := ((bornOutside L M.seed M.threshold n (wordMarks w) j).card:ℝ)
  let Q := hybridQueue M.slow M.seed M.threshold z seeded n f (wordColumns M w) (wordMarks w)
  let Y (h : ℕ) := (Q h:ℝ)-(k₀+T*p^2*(ρ h)^2/2-h)-T*p^2*(ρ h)*Z h
  dsimp only
  intro cap emax
  obtain ⟨h,hf,eq⟩ := running_attained Y f
  have rh : r h≤R := (Nat.add_le_add hf (ordinaryMass_mono z seeded f _ hf)).trans cap
  have rh' : (r h:ℝ)≤R := by exact_mod_cast rh
  have nT : N≤T := by dsimp only [N,T]; exact_mod_cast (card_le_card (sdiff_subset : L₂ \ M.seed ⊆ L₂))
  have nN : 0≤N := Nat.cast_nonneg _
  have rN : (0:ℝ)≤r h := Nat.cast_nonneg _
  have diff := sub_nonneg.mpr nT
  have split := birth_split_classes M.slow M.seed M.threshold n (wordMarks w) (r h)
  have qval : (Q h:ℝ)=((M.slow∩M.seed).card:ℝ)+B L₂ (r h)+B L₃ (r h)-h := by
    change (((((M.slow∩M.seed).card:ℤ)+(bornOutside M.slow M.seed M.threshold n (wordMarks w) (r h)).card-h):ℤ):ℝ)=_
    rw [split]; push_cast; dsimp only [B,L₂,L₃]; ring
  have rid : (r h:ℝ)=ρ h+e h+Z h := by dsimp only [r,e,Z]; push_cast; ring
  have main := early_rank_queue_error (R:=(R:ℝ)) (E:=E) (M:=T) (N:=N) (k:=((M.slow∩M.seed).card:ℝ)) (target:=k₀)
    (b₂:=B L₂ (r h)) (b₃:=B L₃ (r h)) (h:=(h:ℝ)) hp p1 nN nT
    (Nat.cast_nonneg _) (r h) rid (by rwa [abs_of_nonneg rN]) ((le_running e hf).trans emax)
  change running Y f≤_
  rw [eq]
  change |(Q h:ℝ)-_-_|≤_
  rw [qval]
  have high : B L₃ (r h)≤B L₃ R := by
    dsimp only [B]
    exact_mod_cast card_le_card (bornOutside_mono L₃ M.seed M.threshold n (wordMarks w) rh)
  have mark := le_running (fun j => B L₂ j-N*twoBirth p j) rh
  have poly : N*((p*(r h))^3/3+p^2*(r h)/2)+(T-N)*p^2*(r h:ℝ)^2/2≤
      N*((p*R)^3/3+p^2*R/2)+(T-N)*p^2*(R:ℝ)^2/2 := by gcongr
  have en := (running_nonneg e f).trans emax
  have ez := mul_le_mul_of_nonneg_left (le_running e hf) (by positivity : 0≤2*(R:ℝ)+E)
  have zz := pow_le_pow_left₀ (abs_nonneg _) (le_running Z hf) 2
  rw [sq_abs] at zz
  apply main.trans
  exact add_le_add (add_le_add (add_le_add (add_le_add_left mark _) high) poly)
    (mul_le_mul_of_nonneg_left (add_le_add ez zz) (by dsimp [T]; positivity))

end GTAll.Service
