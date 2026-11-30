import GTAll.PhaseAssembly
import GTAll.ExtraMoment

namespace GTAll.Service
open Finset GTAll.Revealment GTAll.Energy
open Classical

theorem lift_update {ι : Type*} [DecidableEq ι] (I : Finset ι) (x : Bits {i // i∈I}) (e : {i // i∈I}) (a : Bool) :
    liftFree I (Function.update x e a)=Function.update (liftFree I x) e.val a := by
  funext i
  by_cases same : i=e.val
  · subst i; simp [liftFree,e.property]
  · by_cases mem : i∈I
    · have ne : (⟨i,mem⟩ : {i // i∈I})≠e := fun h => same (congrArg Subtype.val h)
      simp [liftFree,mem,same,ne,Function.update_of_ne]
    · simp [liftFree,mem,same,Function.update_of_ne]

variable {V C : Type*} [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

private theorem budget_factor (A p S Λ k : ℝ) :
    A^2*p*S*Λ+A^2*k*p*S=A^2*p*S*(Λ+k) := by ring

omit [Fintype C] in
private theorem root_update (M : Model V C) (order : List (C × V)) (x : Edges V) (e : Sym2 V) (t p : ℝ) (c : C) :
    rootWeight M order (Function.update x e true) e t p c=rootWeight M order x e t p c := by
  have act : rootActive M order (Function.update x e true) e t c ↔ rootActive M order x e t c := by
    unfold rootActive DirectRoot
    simp only [Function.update_idem]
  unfold rootWeight
  by_cases yes : rootActive M order x e t c
  · simp only [if_pos (act.mpr yes),if_pos yes,Function.update_idem]
  · simp only [if_neg (fun h => yes (act.mp h)),if_neg yes]

theorem frozen_phase_energy (M : Model V C) (g : Geometry M) (order : List (C × V))
    (unique : (order.map Prod.snd).Nodup) (fixed : ∀ a∈order,M.component a.2=some a.1)
    (complete : ∀ a∈order,∀ v,M.component v=some a.1 → (a.1,v)∈order)
    (scan : ∀ v,v∈M.scan) (partition : ∀ v,M.component v=none ↔ v∈M.slow)
    (threshold : ∀ v∈M.slow,2≤M.threshold v) (bpos : 0<M.massCap)
    (delay : ∀ u∈M.slow,0≤M.delay u) (τ : ℝ) (nn : 0≤τ) (deadline : M.deadline=some τ)
    {p A : ℝ} (hp : 0<p) (h1 : p<1) (eps : 0<1-(1+u₀ M p)*gain M p)
    (limit : ∀ c,(survivalFactor p (members M c).card (2*M.serviceCap))⁻¹≤A) (t w α : ℝ) :
    let I := randomEdges M.slow
    let S := ∑ c : C,((members M c).card:ℝ)^3
    let Λ := gain M p*(M.massCap+u₀ M p*M.serviceCap)/(1-(1+u₀ M p)*gain M p)
    dirichlet (fun _ : {e // e∈I} => p) (fun x => unitPhase t w (originalField M order (liftFree I x) τ p α)) ≤
      2*(t*α/w)^2*(A^2*p*S*(Λ+M.serviceCap))+
        ∑ e : {i // i∈I},p*(1-p)*GTAll.Revealment.expect (fun _ => p)
          (fun x => if crossesCaps M order (liftFree I (Function.update x e true)) τ then 4 else 0) := by
  let I := randomEdges M.slow
  let s := initial order (∅ : Finset C)
  let S := ∑ c : C,((members M c).card:ℝ)^3
  let Λ := gain M p*(M.massCap+u₀ M p*M.serviceCap)/(1-(1+u₀ M p)*gain M p)
  let N (e : {i // i∈I}) (x : Bits {j // j∈I}) := compensated M s e p (physicalRecord M s e M.serviceCap τ (liftFree I x))
  let R (e : {i // i∈I}) (x : Bits {j // j∈I}) := ∑ c,rootWeight M order (liftFree I (Function.update x e true)) e.val τ p c
  let bad (e : {i // i∈I}) (x : Bits {j // j∈I}) := crossesCaps M order (liftFree I (Function.update x e true)) τ
  let F (x : Bits {j // j∈I}) := originalField M order (liftFree I x) τ p α
  have identity (e x) (ok : ¬bad e x) : F (Function.update x e true)-F (Function.update x e false)=α*(N e x+R e x) := by
    have valid : ¬crossesCaps M order (Function.update (liftFree I x) e.val true) τ := by simpa only [bad,lift_update] using ok
    have diff := original_field_response M g order unique fixed complete scan delay (fun u hu => by have := threshold u hu; omega)
      (liftFree I x) e τ nn deadline h1 α valid
    change originalField M order (liftFree I (Function.update x e true)) τ p α-
      originalField M order (liftFree I (Function.update x e false)) τ p α=
      α*(N e x+∑ c,rootWeight M order (liftFree I (Function.update x e true)) e.val τ p c)
    simp only [lift_update,root_update]
    exact diff
  have extra := extra_moment_original M g order unique fixed complete scan partition threshold bpos delay τ nn deadline hp h1 eps limit
  have nBound : ∑ e : {i // i∈I},p*(1-p)*GTAll.Revealment.expect (fun _ => p) (fun x => (N e x)^2) ≤ A^2*p*S*Λ := by
    let cost (e : Sym2 V) := p*(1-p)*GTAll.Revealment.expect (fun _ : {j // j∈I} => p)
      (fun x => (compensated M s e p (physicalRecord M s e M.serviceCap τ (liftFree I x)))^2)
    change (∑ e : {i // i∈I},cost e.val)≤_
    rw [Finset.sum_coe_sort I cost]
    exact extra
  have roots := direct_root_moment M g order unique fixed complete scan τ deadline hp h1 limit
  have both := phase_from_responses hp h1 t w α F N R bad identity nBound roots
  change _≤2*(t*α/w)^2*(A^2*p*S*Λ+A^2*(M.serviceCap:ℝ)*p*S)+_ at both
  rw [budget_factor] at both
  exact both

end GTAll.Service
