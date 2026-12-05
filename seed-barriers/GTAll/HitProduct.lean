import GTAll.HitHazards

set_option autoImplicit false

namespace GTAll.HitTimes
open scoped Classical
open Finset Fintype

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

noncomputable def weight (p : X → ℝ) (w : I → X) := ∏ i,p (w i)

omit [Fintype X] [DecidableEq X] in
theorem coordinate_moment (p g : X → ℝ) (cell : I → Finset X) (v : I) :
    (∑ w∈piFinset cell,weight p w*g (w v))=
    (∑ x∈cell v,p x*g x)*∏ i∈univ.erase v,mass p (cell i) := by
  let f := fun (i : I) (x : X) => if i=v then p x*g x else p x
  have row (w : I → X) : (∏ i,f i (w i))=weight p w*g (w v) := by
    unfold weight
    rw [←mul_prod_erase univ (fun i => f i (w i)) (mem_univ v),←mul_prod_erase univ (fun i => p (w i)) (mem_univ v)]
    have same : (∏ i∈univ.erase v,f i (w i))=∏ i∈univ.erase v,p (w i) :=
      prod_congr rfl (fun i hi => if_neg (ne_of_mem_erase hi))
    simp [f,same]; ring
  simp_rw [←row]
  rw [←Finset.prod_univ_sum,←mul_prod_erase univ (fun i => ∑ x∈cell i,f i x) (mem_univ v)]
  congr 1
  · simp [f]
  · exact prod_congr rfl (fun i hi => by simp [f,ne_of_mem_erase hi,mass])

noncomputable def aggregate (p : X → ℝ) (s : Finset X) (w : I → X) := ∑ i,score s (mass p s) (w i)

omit [Fintype X] in
theorem aggregate_hazard (p : X → ℝ) (s u : Finset X) (a b : ℝ) (cell : I → Finset X)
    (hz : ∀ i,a*(∑ x∈cell i,p x*score u (mass p u) x)=b*(∑ x∈cell i,p x*score s (mass p s) x)) :
    a*(∑ w∈piFinset cell,weight p w*aggregate p u w)=b*(∑ w∈piFinset cell,weight p w*aggregate p s w) := by
  have collect (v : Finset X) : (∑ w∈piFinset cell,weight p w*aggregate p v w)=
      ∑ i,(∑ x∈cell i,p x*score v (mass p v) x)*∏ j∈univ.erase i,mass p (cell j) := by
    simp only [aggregate,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => coordinate_moment p _ cell i)
  rw [collect,collect,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←mul_assoc,←mul_assoc,hz]

theorem aggregate_variance (p : X → ℝ) (s : Finset X) (one : ∑ x,p x=1) :
    (∑ w : I → X,weight p w*(aggregate p s w)^2)=Fintype.card I*mass p s*(1-mass p s) := by
  let g := score s (mass p s)
  have moment (i : I) : (∑ w : I → X,weight p w*(g (w i))^2)=mass p s*(1-mass p s) := by
    have eq := coordinate_moment p (fun x => (g x)^2) (fun _ : I => univ) i
    have norm : mass p univ=1 := one
    simpa only [Fintype.piFinset_univ,norm,prod_const_one,mul_one,g,score_variance p s one] using eq
  have cross (i j : I) (ne : i≠j) : (∑ w : I → X,weight p w*(g (w i)*g (w j)))=0 := by
    let h := fun k x => p x*(if k=i then g x else 1)*(if k=j then g x else 1)
    have single (w : I → X) (v : I) : (∏ k,if k=v then g (w k) else 1)=g (w v) := by simp
    have mult (w : I → X) : (∏ k,h k (w k))=weight p w*(g (w i)*g (w j)) := by
      simp only [h,Finset.prod_mul_distrib,single,weight]; ring
    simp_rw [←mult]; rw [←Fintype.prod_sum]
    apply prod_eq_zero (mem_univ i)
    simp [h,ne,score_center p s one,g]
  have expand (w : I → X) : weight p w*(aggregate p s w)^2=∑ i,∑ j,weight p w*(g (w i)*g (w j)) := by
    simp only [aggregate,g,pow_two,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  simp_rw [expand]
  rw [Finset.sum_comm]
  have atI (i : I) : (∑ w : I → X,∑ j,weight p w*(g (w i)*g (w j)))=mass p s*(1-mass p s) := by
    rw [Finset.sum_comm,Finset.sum_eq_single i]
    · simpa [pow_two] using moment i
    · intro j _ ne; exact cross i j ne.symm
    · simp
  simp_rw [atI]; simp; ring

end GTAll.HitTimes
