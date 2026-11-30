import GTAll.EnumerationPhysicalSimplicitySandwich
import GTAll.DeadlineExponentialMoment

namespace GTAll.Enumeration
open Finset MeasureTheory Real GTAll.Clocks GTAll.GraphPorts
open scoped Classical

/-- Convert the two physical Bonferroni bounds to a logarithmic price in the
range of small mean defect. The leading linear term is retained even when
it dominates the quadratic error. -/
theorem sparse_defect_logarithm {L T b : ℝ} (many : 6≤L) (non : 0≤T) (bp : 0≤b)
    (small : T/L≤1/16)
    (lo : T/(2*(L-1))-T^2/(8*(L-3)*(L-1))≤b)
    (hi : b≤T/(2*(L-1))+T^2/((L-3)*(L-1))) :
    0<1-b ∧ |log (1-b)+(T/L)/2+(T/L)^2/4|≤16*(T/L)^2+(T/L)/L := by
  let ν := T/L
  have lp : 0<L := by linarith
  have l₁ : 0<L-1 := by linarith
  have l₃ : 0<L-3 := by linarith
  have np : 0≤ν := div_nonneg non lp.le
  change ν≤1/16 at small
  have base : T/(2*(L-1))=ν/2+ν/(2*(L-1)) := by dsimp only [ν]; field_simp; ring
  have part : ν/(2*(L-1))≤ν/L := by
    apply div_le_div_of_nonneg_left np lp
    linarith
  have part' : ν/(2*(L-1))≤ν/2 := by
    apply div_le_div_of_nonneg_left np (by norm_num)
    linarith
  have thick : L^2≤4*((L-3)*(L-1)) := by
    have half := mul_le_mul (by linarith : L/2≤L-3) (by linarith : L/2≤L-1) (half_pos lp).le l₃.le
    nlinarith only [half]
  have double : T^2/((L-3)*(L-1))≤4*ν^2 := by
    have eqn : T^2=ν^2*L^2 := by dsimp only [ν]; field_simp
    rw [div_le_iff₀ (mul_pos l₃ l₁),eqn]
    exact (mul_le_mul_of_nonneg_left thick (sq_nonneg ν)).trans_eq (by ring)
  have pair : T^2/(8*(L-3)*(L-1))≤4*ν^2 := by
    apply le_trans _ double
    apply div_le_div_of_nonneg_left (sq_nonneg T) (mul_pos l₃ l₁)
    nlinarith only [mul_pos l₃ l₁]
  rw [base] at lo hi
  have bmax : b≤2*ν := by
    nlinarith only [hi,double,part',mul_nonneg np (sub_nonneg.mpr small),np]
  have bh : b≤1/2 := by linarith only [bmax,small]
  have norm : |b|<1 := by rw [abs_of_nonneg bp]; linarith only [bh]
  have err : |b+log (1-b)|≤b^2/(1-|b|) := by simpa using abs_log_sub_add_sum_range_le norm 1
  have logErr : |b+log (1-b)|≤8*ν^2 := by
    apply err.trans
    rw [abs_of_nonneg bp,div_le_iff₀ (by linarith only [bh])]
    have pow := pow_le_pow_left₀ bp bmax 2
    nlinarith only [pow,mul_nonneg (sq_nonneg ν) (sub_nonneg.mpr bh)]
  have term : |ν/2-b+ν^2/4|≤8*ν^2+ν/L := by
    rw [abs_le]
    have sn : 0≤ν/(2*(L-1)) := div_nonneg np (by positivity)
    have un : 0≤ν/L := div_nonneg np lp.le
    constructor <;> linarith only [lo,hi,pair,double,part,sn,un,sq_nonneg ν]
  refine ⟨by linarith only [bh],?_⟩
  change |log (1-b)+ν/2+ν^2/4|≤_
  rw [show log (1-b)+ν/2+ν^2/4=(b+log (1-b))+(ν/2-b+ν^2/4) by ring]
  exact (abs_add_le ..).trans ((add_le_add logErr term).trans_eq (by ring))

/-- The printed two-term log simplicity estimate on the genuine uniform
pairing, for all lists with ν≤1/16 and ν²≤Δ⁴/L. The unrestricted statement
also permits divergent ν and is a separate obligation. -/
theorem original_sparse_log_simplicity {E V : Type*} [Fintype E] [LinearOrder E] [Fintype V] [DecidableEq V]
    [Nonempty (Perfect E)] [MeasurableSpace (Perfect E)] [DiscreteMeasurableSpace (Perfect E)]
    (owner : E → V) (Δ : ℕ) (one : 1≤Δ) (many : 6≤Fintype.card E) :
    let P := (PMF.uniformOfFintype (Perfect E)).toMeasure
    let L := (Fintype.card E:ℝ)
    let T := ∑ v : V,((Fintype.card (Port owner v)).descFactorial 2:ℝ)
    let ν := T/L
    let p := P.real {f : Perfect E | SimpleEnds owner f.val}
    ν≤1/16 → ν^2≤(Δ:ℝ)^4/L → 0<p ∧ |log p+ν/2+ν^2/4|≤17*(Δ:ℝ)^4/L := by
  intro P L T ν p small cap
  let b := P.real {f : Perfect E | ¬ SimpleEnds owner f.val}
  have pos : 6≤L := by dsimp only [L]; exact_mod_cast many
  have lp : 0<L := by linarith
  have non : 0≤T := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  obtain ⟨lo,hi⟩ := original_nonsimplicity_mass_sandwich owner
  have l₁ : ((Fintype.card E-1:ℕ):ℝ)=L-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have l₃ : ((Fintype.card E-3:ℕ):ℝ)=L-3 := by rw [Nat.cast_sub (by omega),Nat.cast_ofNat]
  rw [l₁,l₃] at lo hi
  have price := sparse_defect_logarithm pos non (measureReal_nonneg : 0≤b) small lo hi
  have eq : p=1-b := by
    have same : {f : Perfect E | SimpleEnds owner f.val}={f : Perfect E | ¬SimpleEnds owner f.val}ᶜ := by ext f; simp
    change P.real _=_
    rw [same,measureReal_compl MeasurableSet.of_discrete,measureReal_univ_eq_one]
  rw [eq]
  have unit : (1:ℝ)≤(Δ:ℝ)^4 := one_le_pow₀ (by exact_mod_cast one)
  have last : ν/L≤(Δ:ℝ)^4/L := div_le_div_of_nonneg_right ((small.trans (by norm_num : (1:ℝ)/16≤1)).trans unit) lp.le
  refine ⟨price.1,price.2.trans ?_⟩
  calc 16*ν^2+ν/L ≤ 16*((Δ:ℝ)^4/L)+(Δ:ℝ)^4/L := add_le_add (mul_le_mul_of_nonneg_left cap (by norm_num)) last
       _ = _ := by ring
end GTAll.Enumeration
