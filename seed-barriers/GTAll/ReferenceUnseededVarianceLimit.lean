import GTAll.ReferenceVariance
import GTAll.ReferenceVarianceRatios

namespace GTAll.Quenched
open Finset Filter Topology

/-- For a fixed seed set this bounds the variance deficit by the cubic
mass of hit components and a multiple-exposure error. No comparison is
made with a new sample of the component rows. -/
theorem true_reference_variance_deficit {C : Type*} [Fintype C] [DecidableEq C]
    (z : C → ℕ) (seeded : Finset C) (h : ℕ) {p δ : ℝ} (hp : 0≤p) (p1 : p≤1)
    (δp : 0≤δ) (max : ∀ c,p*h*z c≤δ) (a : ℝ) :
    let s c := (1-p)^(h*z c)
    let V := a^2*∑ c∈univ \ seeded,(z c:ℝ)^2*s c*(1-s c)
    let N := a^2*(p*h)*(∑ c,(z c:ℝ)^3)
    0≤N-V ∧ N-V≤a^2*(p*h)*(∑ c∈seeded,(z c:ℝ)^3)+(3*δ/2)*N := by
  intro s V N
  let A := univ \ seeded
  let k := a^2*(p*h)
  let U := ∑ c∈A,(z c:ℝ)^3
  let T := ∑ c∈seeded,(z c:ℝ)^3
  have decomp : U+T=∑ c,(z c:ℝ)^3 := sum_sdiff (s₁:=seeded) (s₂:=univ) (subset_univ _)
  have un : 0≤U := by dsimp [U]; positivity
  have tn : 0≤T := by dsimp [T]; positivity
  have kn : 0≤k := mul_nonneg (sq_nonneg _) (mul_nonneg hp (Nat.cast_nonneg _))
  have sc : N=k*U+k*T := by dsimp only [N,k]; rw [←decomp,mul_add]
  have raw := reference_variance_sum A z h hp p1 (fun c _ => max c)
  have l : 0≤k*U-V := by
    convert mul_nonneg (sq_nonneg a) raw.1 using 1; dsimp only [V,k,s,U,A]; ring
  have u : k*U-V≤(3*δ/2)*(k*U) := by
    convert mul_le_mul_of_nonneg_left raw.2 (sq_nonneg a) using 1 <;> dsimp only [V,k,s,U,A] <;> ring
  rw [sc]
  have paid := mul_nonneg kn tn
  have less := mul_nonneg (show 0≤3*δ/2 by positivity) paid
  change 0≤k*U+k*T-V ∧ k*U+k*T-V≤k*T+(3*δ/2)*(k*U+k*T)
  constructor
  · linarith only [paid,l]
  · linarith only [u,less,show (3*δ/2)*(k*U+k*T)=(3*δ/2)*(k*U)+(3*δ/2)*(k*T) by ring]

/-- The required variance limit uses a scale equivalent for *all* components,
a vanishing fraction of removed cubic mass, and vanishing maximal exposure. -/
theorem true_reference_variance_limit {ι : Type*} {l : Filter ι} (C : ι → Type*)
    [∀ i,Fintype (C i)] [∀ i,DecidableEq (C i)] (z : ∀ i,C i → ℕ) (S : ∀ i,Finset (C i))
    (h : ι → ℕ) (p δ a : ι → ℝ) {v : ℝ}
    (model : ∀ᶠ i in l,0≤p i ∧ p i≤1 ∧ 0≤δ i ∧ ∀ j,p i*h i*z i j≤δ i)
    (small : Tendsto δ l (𝓝 0))
    (mass : Tendsto (fun i => (a i)^2*(p i*h i)*(∑ j,(z i j:ℝ)^3)) l (𝓝 v))
    (removed : Tendsto (fun i => (a i)^2*(p i*h i)*(∑ j∈S i,(z i j:ℝ)^3)) l (𝓝 0)) :
    Tendsto (fun i => (a i)^2*∑ j∈univ \ S i,(z i j:ℝ)^2*(1-p i)^(h i*z i j)*(1-(1-p i)^(h i*z i j))) l (𝓝 v) := by
  let N i := (a i)^2*(p i*h i)*(∑ j,(z i j:ℝ)^3)
  let V i := (a i)^2*∑ j∈univ \ S i,(z i j:ℝ)^2*(1-p i)^(h i*z i j)*(1-(1-p i)^(h i*z i j))
  have err := removed.add (((small.const_mul 3).div_const 2).mul mass)
  simp only [mul_zero,zero_div,zero_mul,add_zero] at err
  have paid := model.mono (fun i m => true_reference_variance_deficit (z i) (S i) (h i) m.1 m.2.1 m.2.2.1 m.2.2.2 (a i))
  have lim : Tendsto (fun i => N i-V i) l (𝓝 0) := squeeze_zero' (paid.mono fun _ r => r.1) (paid.mono fun _ r => r.2) err
  have res := mass.sub lim
  rw [sub_zero] at res
  apply res.congr'
  exact .of_forall fun i => by change N i-(N i-V i)=V i; ring

end GTAll.Quenched
