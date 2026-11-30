import GTAll.ERTrialModel
import GTAll.ERPoissonTaylor

namespace GTAll.ERCenter

set_option maxHeartbeats 3000000 in
/-- Exact algebra of the trial point, with the two normalized Taylor remainders
    left independent. This allows nonsymmetric and n-dependent threshold laws. -/
theorem trial_ids (v c s r u e f F D : ℝ) (hs : s≠0) :
    let p := coefficientData v c s r u e f
    let intensity := v^2*location p
    F=(v-c*v^2)*intensity+s*intensity^2/2+r*intensity^3/6+u*intensity^4/24+e*intensity^5 →
    D=(v-c*v^2)+s*intensity+r*intensity^2/2+u*intensity^3/6+f*intensity^4 →
    v*(1-F)-(1-v*intensity)*D = v^6*stationarityError p ∧
    (v*intensity-F)-target p*(1-F) = v^9*heightError p := by
  let p := coefficientData v c s r u e f
  let a := leading p
  let Y := quadraticShift p
  let Z := cubicShift p
  let U := displacement p
  let X := location p
  let A := leadingHeight p
  let T := highTerms p
  let N₂ := numTail p
  have ca : c=s*a := by dsimp [a,leading,p,coefficientData]; field_simp
  have sy : s*Y= -r*a^2/2 := by dsimp [Y,quadraticShift,p,coefficientData,a]; field_simp; ring
  have zz : Z=a^2/2 := rfl
  have uu : U=Y+v*Z := rfl
  have xx : X=a+v^2*U := rfl
  have aa : A=s*a^2/2 := by change c*a/2=_; rw [ca]; ring
  dsimp only
  intro vf vd
  change F=(v-c*v^2)*(v^2*X)+s*(v^2*X)^2/2+r*(v^2*X)^3/6+u*(v^2*X)^4/24+e*(v^2*X)^5 at vf
  change D=(v-c*v^2)+s*(v^2*X)+r*(v^2*X)^2/2+u*(v^2*X)^3/6+f*(v^2*X)^4 at vd
  constructor
  · change v*(1-F)-(1-v*(v^2*X))*D=v^6*((-r/2+s*v/2)*U*(X+a)-u*X^3/6-f*v^2*X^4+
        r/3*v*X^3+u/8*v^3*X^4+(f-e)*v^5*X^5)
    rw [vf,vd,ca,xx,uu,zz]
    linear_combination -v^4*sy
  · let N := v*(v^2*X)-F
    have n : N=v^4*(A+v^2*N₂) := by
      change v*(v^2*X)-F=v^4*(A+v^2*(-s*v^2*U^2/2-r*X^3/6-u*v^2*X^4/24-e*v^4*X^5))
      rw [vf,ca,xx,aa]; ring
    let A₈ := eighthNum p
    let A₆ := sixth p
    have nm : N-(v^4*A+v^6*A₆+v^8*A₈)=v^9*numeratorError p := by
      rw [n]
      change v^4*(A+v^2*(-s*v^2*U^2/2-r*X^3/6-u*v^2*X^4/24-e*v^4*X^5))-
        (v^4*A+v^6*(-r*a^3/6)+v^8*(-s*Y^2/2-r*a^2*Y/2-u*a^4/24))=
        v^9*(-s*Z*(U+Y)/2-r*a^2*Z/2-r/6*v*U^2*(X+2*a)-u/24*v*U*(X+a)*(X^2+a^2)-e*v*X^5)
      rw [xx,uu]; ring
    have prod : target p*F=v^7*A*a-v^8*A^2+v^9*(A*U+T*X-v*(A*N₂+T*(A+v^2*N₂))) := by
      have fv : F=v*(v^2*X)-N := by dsimp [N]; ring
      change v^4*(A+v^2*T)*F=_
      rw [fv,n,xx]; ring
    have tv : target p=v^4*A+v^6*A₆+v^7*(A*a)+v^8*(A₈-A^2) := by
      change v^4*(A+v^2*(A₆+v*(A*a)+v^2*(A₈-A^2)))=_
      ring
    change N-target p*(1-F)=v^9*(numeratorError p+A*U+T*X-v*(A*N₂+T*(A+v^2*N₂)))
    linear_combination nm+prod-tv

end GTAll.ERCenter
