import GTAll.EnergyIncident
import Mathlib.Data.Sym.Sym2

namespace GTAll.Energy

open Finset GTAll.Revealment

variable {ι V W : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V] [DecidableEq W]

/-- The coordinate of an undirected edge with a fixed receiving vertex.
    In applications the list excludes the loop, so the diagonal can be dropped. -/
def edgeAt (u : V) : V ↪ Sym2 V where
  toFun v := s(u,v)
  inj' := by
    intro v w h
    rcases Sym2.eq_iff.mp h with h | h
    · exact h.2
    · exact h.2.trans h.1

/-- Contact majorant including every edge from a candidate transmitter to a
    specified original component. Only first moments are used in this sum. -/
noncomputable def contactMajorant (e : V → W → ι) (U : Finset V) (C : Finset W)
    (a : V → ℝ) (x : Bits ι) : ℝ :=
  ∑ u ∈ U,∑ v ∈ C,(1+a u) * allPresent {e u v} x

private theorem expect_sum {α : Type*} (s : Finset α) (p : ι → ℝ)
    (g : α → Bits ι → ℝ) :
    GTAll.Revealment.expect p (fun b => ∑ v ∈ s,g v b) = ∑ v ∈ s,GTAll.Revealment.expect p (g v) := by
  simp only [GTAll.Revealment.expect,mul_sum]
  exact sum_comm

private theorem expect_const_mul (c : ℝ) (p : ι → ℝ) (g : Bits ι → ℝ) :
    GTAll.Revealment.expect p (fun x => c*g x) = c*GTAll.Revealment.expect p g := by
  simp only [GTAll.Revealment.expect,mul_sum]
  apply sum_congr rfl
  intro b _
  ring

omit [DecidableEq V] [DecidableEq W] in
theorem contactMajorant_integral (e : V → W → ι) (U : Finset V) (C : Finset W)
    (a : V → ℝ) (p : ℝ) :
    GTAll.Revealment.expect (fun _ => p) (contactMajorant e U C a) =
      p * C.card * (U.card + ∑ u ∈ U,a u) := by
  classical
  unfold contactMajorant
  rw [expect_sum]
  simp_rw [expect_sum,expect_const_mul,integral_allPresent,card_singleton,pow_one,
    sum_const,nsmul_eq_mul]
  simp_rw [mul_comm (1+_) p,←mul_assoc]
  rw [←mul_sum,sum_add_distrib]
  simp [mul_comm]

omit [DecidableEq V] [DecidableEq W] in
theorem incident_contact_integral (e : V → W → ι) (J : Finset ι) (U : Bits ι → Finset V)
    (C : Finset W) (a : Bits ι → V → ℝ)
    (he : ∀ b u, u ∈ U b → ∀ v ∈ C,e u v ∈ J) {p : ℝ} (hp : 0<p) (h1 : p<1) :
    GTAll.Revealment.expect (fun _ => p) (fun b =>
      contactMajorant e (U (exterior J b)) C (a (exterior J b)) b) =
    GTAll.Revealment.expect (fun _ => p) (fun b => p*C.card *
      ((U (exterior J b)).card + ∑ u ∈ U (exterior J b),a (exterior J b) u)) := by
  let f (b x : Bits ι) := contactMajorant e (U b) C (a b) x
  have loc (b x y : Bits ι) (hxy : ∀ i ∈ J,x i=y i) : f b x=f b y := by
    unfold f contactMajorant
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    simp [allPresent,hxy _ (he b u hu v hv)]
  simpa only [f,contactMajorant_integral] using
    integrate_incident J (fun _ => p) (fun _ => ⟨hp,h1⟩) f loc

omit [DecidableEq V] in
/-- An actual set of completing parents pays its full score once in the sum. -/
theorem score_le_parentMajorant (e : V ↪ ι) {P s : Finset V} {k : ℕ} (a : V → ℝ)
    (ha : ∀ v ∈ P,0 ≤ a v) (hs : s ⊆ P) (hc : s.card = k+1) (x : Bits ι)
    (hx : ∀ v ∈ s,x (e v) = true) :
    ((k+1 : ℕ) : ℝ) + ∑ v ∈ s,a v ≤ parentMajorant e P k a x := by
  have hq : s ∈ P.powersetCard (k+1) := mem_powersetCard.mpr ⟨hs,hc⟩
  have all : allPresent (s.map e) x = 1 := by
    apply if_pos
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hi
    exact hx v hv
  have sign (t : Finset V) (ht : t ∈ P.powersetCard (k+1)) :
      0 ≤ (((k+1 : ℕ) : ℝ)+∑ v ∈ t,a v) * allPresent (t.map e) x := by
    apply mul_nonneg
    · exact add_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun v hv => ha v ((mem_powersetCard.mp ht).1 hv)))
    · unfold allPresent
      split <;> norm_num
  simpa only [all,mul_one,parentMajorant] using single_le_sum sign hq

omit [DecidableEq V] [DecidableEq W] in
/-- The first contacting source and its selected edge are one summand of
    the component score majorant, even when its bundle overshoots the cap. -/
theorem score_le_contactMajorant (e : V → W → ι) {U : Finset V} {C : Finset W}
    (a : V → ℝ) (ha : ∀ u ∈ U,0 ≤ a u) {u : V} {v : W}
    (hu : u ∈ U) (hv : v ∈ C) (x : Bits ι) (hx : x (e u v) = true) :
    1+a u ≤ contactMajorant e U C a x := by
  have sign (w : V) (hw : w ∈ U) (z : W) :
      0 ≤ (1+a w) * allPresent {e w z} x := by
    apply mul_nonneg (by linarith [ha w hw])
    unfold allPresent
    split <;> norm_num
  have vbound := single_le_sum (s:=C) (f:=fun z => (1+a u)*allPresent {e u z} x)
    (fun z _ => sign u hu z) hv
  have ubound := single_le_sum (s:=U) (f:=fun w => ∑ z ∈ C,(1+a w)*allPresent {e w z} x)
    (fun w hw => sum_nonneg (fun z _ => sign w hw z)) hu
  exact (by simpa [allPresent,hx] using vbound : 1+a u ≤ _).trans ubound

end GTAll.Energy
