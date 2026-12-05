import GTAll.CubicModelJets
import GTAll.PrescribedRows

namespace GTAll.CubicPassage
open GTAll.Prescribed GTAll.Rows Set Finset
set_option autoImplicit false

/-- Split trials into independent equal blocks, requiring one success in
    each. The response can have arbitrary additional high-threshold mass. -/
theorem block_hit (p q : ℝ) (hp : 0≤p) (p1 : p≤1) (qp : 0≤q) (a k m : ℕ) (room : m*a≤k)
    (g : ℕ → ℝ) (non : ∀ i,0≤g i) (low : ∀ i,m ≤ i → q≤g i) :
    q*(((a:ℝ)*p)/(1+a*p))^m≤bin p k g := by
  let x := (a:ℝ)*p/(1+a*p)
  let hit := fun i : ℕ => if 0 < i then (1:ℝ) else 0
  have xp : 0≤x := by dsimp [x]; positivity
  induction m generalizing k g with
  | zero => simpa [bin_constant] using (bin_mono_payoff hp p1 k (g:=fun _ => q) (fun i => low i (Nat.zero_le _)))
  | succ m ih =>
    let r := k-a
    have rem : m*a≤r := by dsimp [r]; rw [Nat.succ_mul] at room; omega
    have eq : k=a+r := by dsimp [r]; rw [Nat.succ_mul] at room; omega
    rw [eq,bin_epochs]
    let v := q*x^m
    have vp : 0≤v := by dsimp [v]; positivity
    have b (j : ℕ) : v*hit j≤bin p r (fun t => g (j+t)) := by
      by_cases jp : 0<j
      · simp only [hit,if_pos jp,mul_one]
        exact ih r rem _ (fun _ => non _) (fun t ht => low _ (by omega))
      · simp only [hit,if_neg jp,mul_zero]
        simpa [bin_constant] using bin_mono_payoff hp p1 r (g:=fun _ => 0) (fun t => non (j+t))
    have product := affine p v 0 a hit
    simp only [add_zero,hit,hit_probability] at product
    have one : x≤1-(1-p)^a := one_hit_lower hp p1 a
    calc
      _ = v*x := by dsimp [v,x]; ring
      _ ≤ v*(1-(1-p)^a) := mul_le_mul_of_nonneg_left one vp
      _ = bin p a (fun i => v*hit i) := product.symm
      _ ≤ _ := bin_mono_payoff hp p1 a b

/-- Three successful blocks in each prescribed excess degree. This supplies a
    strictly positive late drift uniformly in the near-regular graphical list. -/
theorem prescribed_three_hit {V : Type*} [Fintype V] [Nonempty V] {d q t : ℝ} (deg : V → ℕ)
    (large : 24≤d) (avg : mean (fun i => (deg i:ℝ))=d) (reg : ∀ i,d/2≤deg i)
    (qp : 0≤q) (tp : 0≤t) (td : t≤d) (g : ℕ → ℝ) (non : ∀ i,0≤g i) (three : ∀ i,3 ≤ i → q≤g i) :
    q*(t/(12+t))^3≤GTAll.Prescribed.response deg d g (t/d) := by
  have dp : 0<d := by linarith
  have ws := weight_sum dp avg
  have row (i : V) : q*(t/(12+t))^3≤bin (t/d) (deg i-1) g := by
    let a := (deg i-1)/3
    have bound : deg i≤3*a+3 := by dsimp [a]; omega
    have br : (deg i:ℝ)≤3*(a:ℝ)+3 := by exact_mod_cast bound
    have ar : d/12≤(a:ℝ) := by linarith [reg i]
    have mu : t≤12*((a:ℝ)*(t/d)) := by
      have hh := mul_le_mul_of_nonneg_right ar tp
      rw [show 12*((a:ℝ)*(t/d))=(12*a*t)/d by ring,le_div_iff₀ dp]
      linear_combination 12*hh
    apply le_trans _ (block_hit _ _ (div_nonneg tp dp.le) ((div_le_one dp).mpr td) qp a (deg i-1) 3 (by dsimp [a]; omega) g non three)
    apply mul_le_mul_of_nonneg_left _ qp
    apply pow_le_pow_left₀ (div_nonneg tp (by linarith))
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith only [mu]
  unfold GTAll.Prescribed.response
  calc
    _ = ∑ i,weight deg d i*(q*(t/(12+t))^3) := by rw [←sum_mul,ws,one_mul]
    _ ≤ _ := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (row i) (by unfold weight; positivity))

/-- At an ER grid rank, the same comparison uses independent Bernoulli rows
    directly, without a Poisson limit, for every count of at least six trials. -/
theorem er_three_hit {p q t : ℝ} (p0 : 0≤p) (p1 : p≤1) (qp : 0≤q) (t0 : 0≤t) (k : ℕ)
    (large : 6≤k) (mean : t≤(k:ℝ)*p) (g : ℕ → ℝ) (non : ∀ i,0≤g i) (three : ∀ i,3 ≤ i → q≤g i) :
    q*(t/(6+t))^3≤bin p k g := by
  let a := k/3
  have cap : k≤6*a := by dsimp [a]; omega
  have cr : (k:ℝ)≤6*(a:ℝ) := by exact_mod_cast cap
  have m : t≤6*((a:ℝ)*p) := by nlinarith only [mean,mul_le_mul_of_nonneg_right cr p0]
  apply le_trans _ (block_hit p q p0 p1 qp a k 3 (by dsimp [a]; omega) g non three)
  apply mul_le_mul_of_nonneg_left _ qp
  apply pow_le_pow_left₀ (div_nonneg t0 (by linarith))
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith only [m]
end GTAll.CubicPassage
