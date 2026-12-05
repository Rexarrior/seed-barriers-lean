import GTAll.ERGridSlope
import Mathlib.Analysis.SpecificLimits.Basic

namespace GTAll.ERCenter

open Filter Set GTAll.Rows
open scoped Topology

structure ThresholdLaw (c q d : ℝ) (g : ℕ → ℝ) : Prop where
  support : ∀ j, g j∈Icc (0:ℝ) 1
  zero : g 0=0
  first : g 1=(1-c/d)/d
  second : q≤g 2-g 1

def s (g : ℕ → ℝ) := delta (delta g) 0
def third (g : ℕ → ℝ) := delta (delta (delta g)) 0
def fourth (g : ℕ → ℝ) := delta (delta (delta (delta g))) 0
noncomputable def cutoff (L n d : ℝ) := ⌊L*n/d^3⌋₊

theorem inverse_small (b : ℝ) (k : ℕ) (hk : k≠0) (v : ℝ) (hv : 0<v) :
    ∀ᶠ d : ℝ in atTop,b/d^k<v := by
  have lim : Tendsto (fun d : ℝ => b/d^k) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,inv_pow,zero_pow hk,mul_zero] using
      (tendsto_inv_atTop_zero (𝕜:=ℝ)).pow k |>.const_mul b
  exact lim.eventually (gt_mem_nhds hv)

theorem slope_at_zero {c q d n : ℝ} {g : ℕ → ℝ} (h : ThresholdLaw c q d g)
    (hd : 0<d) (hn : 0<n) : slope n (d/n) g 0=c/d := by
  simp only [slope,bin,h.zero,h.first,Nat.cast_zero,sub_zero,mul_zero,zero_add]
  field_simp; ring

theorem coefficient_range {c q d : ℝ} {g : ℕ → ℝ} (h : ThresholdLaw c q d g)
    (hc : 0<c) (hd : 0<d) (hq : 1/d≤q/2) : q/2≤s g ∧ |s g|≤2 := by
  have p : g 1≤1/d := by rw [h.first]; gcongr; linarith [div_nonneg hc.le hd.le]
  have eq : s g=g 2-2*g 1 := by unfold s delta; rw [h.zero]; ring
  rw [eq]
  refine ⟨by linarith [h.second],abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith [(h.support 1).1,(h.support 1).2,(h.support 2).1,(h.support 2).2]

theorem cutoff_bounds {L d n : ℝ} (hL : 0<L) (hd : 0<d) (hn : 0<n) :
    (cutoff L n d:ℝ)≤L*n/d^3 ∧ L*n/d^3-1<(cutoff L n d:ℝ) :=
  ⟨Nat.floor_le (by positivity),Nat.sub_one_lt_floor _⟩

theorem local_slope {c q L d n : ℝ} {g : ℕ → ℝ} (law : ThresholdLaw c q d g)
    (hd : 1≤d) (hn : 0<n) (hp : d/n ≤ 1)
    (t : ℕ) (ht : (t:ℝ)≤n) (hgrid : (t:ℝ)/n≤L/d^3) :
    |slope n (d/n) g t-(c/d-s g*d^2*(t/n))|≤12*L^2/d^3 := by
  have dp : 0<d := by linarith
  have ps := div_nonneg dp.le hn.le
  have hg (j : ℕ) : |g j|≤1 := by simp [(law.support j).1,abs_of_nonneg,(law.support j).2]
  have se : |s g|≤2 := by
    dsimp [s,delta]; rw [law.zero]
    exact abs_le.mpr ⟨by linarith [(law.support 2).1,(law.support 1).2],
      by linarith [(law.support 2).2,(law.support 1).1]⟩
  have eq : n*(d/n)^2*s g*t=s g*d^2*(t/n) := by field_simp; ring
  have base := grid_tangent ps hp g hg t ht
  change |slope n (d/n) g t-(slope n (d/n) g 0-n*(d/n)^2*s g*t)|≤_ at base
  rw [eq,slope_at_zero law dp hn] at base
  apply base.trans
  have t2 : ((t:ℝ)+1)*t≤2*(t:ℝ)^2 := by
    cases t with
    | zero => norm_num
    | succ t => push_cast; nlinarith [sq_nonneg (t:ℝ)]
  have f : (d/n)^2*(t+1)*|s g| *t≤4*d^2*(t/n)^2 := by
    have u := mul_le_mul_of_nonneg_left se (by positivity : 0≤(d/n)^2*((t:ℝ)+1)*t)
    have v := mul_le_mul_of_nonneg_left t2 (by positivity : 0≤2*(d/n)^2)
    have e : 4*d^2*(t/n)^2=4*(d/n)^2*t^2 := by ring
    rw [e]; nlinarith only [u,v]
  have e : 8*n*(d/n)^3*t^2=8*d^3*(t/n)^2 := by field_simp; ring
  have d2 : d^2≤d^3 := by simpa only [pow_succ d 2,mul_one] using mul_le_mul_of_nonneg_left hd (sq_nonneg d)
  have rest := mul_le_mul_of_nonneg_right d2 (sq_nonneg ((t:ℝ)/n))
  have sq := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hn.le) hgrid 2
  have top := mul_le_mul_of_nonneg_left sq (by positivity : 0≤12*d^3)
  have e' : 12*d^3*(L/d^3)^2=12*L^2/d^3 := by field_simp; ring
  change (d/n)^2*(t+1)*|s g| *t+8*n*(d/n)^3*t^2≤_
  rw [e]
  nlinarith only [f,rest,top,e']

end GTAll.ERCenter
