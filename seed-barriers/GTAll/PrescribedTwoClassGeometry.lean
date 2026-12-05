import GTAll.PrescribedGraphicalFillerRows
namespace GTAll.Prescribed
open Real

/-- For the two actual classes, the empirical mean lies one deviation
from the nominal center; each individual degree lies within two such
deviations of the empirical mean. The full finite-population variance
uses the actual integers n/2 and n-n/2. -/
theorem two_class_geometry (n m h : ℕ) (hm : h<m) (room : 2*(m-h)<n/2 ∧ 2*(m+h)<n-n/2) :
    let j := fillerDegree n (m-h) (m+h)
    let d := mean (fun i => (j i:ℝ))
    let S : ℝ := (2*m:ℕ)
    let D : ℝ := (2*h:ℕ)
    (∀ i,0<j i) ∧ |d-S|≤D ∧ (∀ i,|(j i:ℝ)-d|≤2*D) ∧
    mean (fun i => ((j i:ℝ)-d)^2)=((n/2:ℕ):ℝ)*((n-n/2:ℕ):ℝ)*(2*D)^2/n^2 := by
  intro j d S D
  have np : 0<n := by omega
  have nz : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr np.ne'
  let a : ℝ := (n/2:ℕ)
  let b : ℝ := (n-n/2:ℕ)
  have an : 0≤a := Nat.cast_nonneg _
  have bn : 0≤b := Nat.cast_nonneg _
  have sum : a+b=n := by dsimp only [a,b]; exact_mod_cast (show n/2+(n-n/2)=n by omega)
  have pos : 0<(n:ℝ) := by exact_mod_cast np
  have Dp : 0≤D := Nat.cast_nonneg _
  have u : ((2*(m-h):ℕ):ℝ)=S-D := by dsimp only [S,D]; push_cast [Nat.cast_sub hm.le]; ring
  have v : ((2*(m+h):ℕ):ℝ)=S+D := by dsimp only [S,D]; push_cast; ring
  obtain ⟨positive,avg,var⟩ := filler_active_rows n (m-h) (m+h) room (by omega) (by omega)
  have meanEq : d=(n:ℝ)⁻¹*(a*(S-D)+b*(S+D)) := by
    simpa only [a,b,S,D,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hm.le,Nat.cast_add,mul_sub,mul_add] using avg
  have diff : d-S=(b-a)/n*D := by
    rw [meanEq]
    field_simp [nz]
    linear_combination S * sum
  have control : |d-S|≤D := by
    rw [diff,abs_mul,abs_of_nonneg Dp]
    apply (mul_le_mul_of_nonneg_right _ Dp).trans_eq (one_mul D)
    rw [abs_div,abs_of_pos pos]
    apply (div_le_one pos).mpr
    exact abs_le.mpr ⟨by linarith only [an,bn,sum],by linarith only [an,bn,sum]⟩
  refine ⟨positive,control,?_,?_⟩
  · intro i
    have inRange : |(j i:ℝ)-S|=D := by
      simp only [j,fillerDegree,if_pos room]
      cases populationHalves n i with
      | inl _ => change |((2*(m-h):ℕ):ℝ)-S|=D; rw [u,show S-D-S= -D by ring,abs_neg,abs_of_nonneg Dp]
      | inr _ => change |((2*(m+h):ℕ):ℝ)-S|=D; rw [v]; simp [abs_of_nonneg Dp]
    calc |(j i:ℝ)-d| ≤ |(j i:ℝ)-S|+|S-d| := abs_sub_le _ _ _
         _ ≤ 2*D := by rw [inRange,abs_sub_comm S d,two_mul]; exact add_le_add_left control D
  · change _=a*b*(2*D)^2/n^2
    convert var using 1
    dsimp only [a,b,D]
    push_cast [Nat.cast_sub hm.le]
    ring
end GTAll.Prescribed
