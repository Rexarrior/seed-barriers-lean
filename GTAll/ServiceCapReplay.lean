import GTAll.ServiceSplit

namespace GTAll.Service

open Finset
variable {V C : Type*} [Fintype V] [LinearOrder V] [DecidableEq C]

def withCaps (M : Model V C) (cap K : ℕ) : Model V C := {M with massCap:=cap, serviceCap:=K}

omit [Fintype V] in
theorem final_service_count (M : Model V C) (s : State V C) (qs : List (Bundle V C)) :
    (qs.foldl (appendBundle M) s).services=s.services+qs.length := by
  induction qs generalizing s with
  | nil => simp
  | cons q qs ih => simp [ih,appendBundle,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Once enough steps are available to exhaust the nonordinary service cap,
    supplying more fuel never changes the computed physical trace. -/
theorem fuel_after_service_cap (M : Model V C) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (f extra : ℕ) (s : State V C) (enough : M.serviceCap≤s.services+f) :
    bundles M T blocked b (f+extra) s=bundles M T blocked b f s := by
  induction f generalizing s with
  | zero =>
    simp only [Nat.add_zero] at enough
    have stop : next M T blocked b s=none := by simp [next,winner,not_lt.mpr enough]
    cases extra <;> simp [bundles,stop]
  | succ f ih =>
    rw [Nat.succ_add]
    simp only [bundles]
    cases choice : next M T blocked b s with
    | none => rfl
    | some q =>
      simp only
      congr 1
      exact ih _ (by change M.serviceCap≤(s.services+1)+f; omega)

/-- At the same deadline and on the same original edge configuration, full
    cap success gives equality of all ordered auxiliary bundles, including
    their true service times, parents' scores and component contacts. -/
theorem full_trace_on_cap_success (M : Model V C) (T : Finset V) (blocked : Finset C)
    (b : Edges V) (f : ℕ) (s : State V C) (cap K : ℕ)
    (mass : ((bundles M T blocked b f s).foldl (appendBundle M) s).history.length≤cap)
    (services : ((bundles M T blocked b f s).foldl (appendBundle M) s).services<K)
    (largeMass : cap≤M.massCap) (largeServices : K≤M.serviceCap) :
    bundles (withCaps M cap K) T blocked b f s=bundles M T blocked b f s := by
  induction f generalizing s with
  | zero => rfl
  | succ f ih =>
    have hm := ((history_grows M s (bundles M T blocked b (f+1) s)).length_le).trans mass
    have hs : s.services<K := by rw [final_service_count] at services; omega
    have choice : next (withCaps M cap K) T blocked b s=next M T blocked b s := by
      simp [next,winner,withCaps,hm,hs,hm.trans largeMass,hs.trans_le largeServices]
    simp only [bundles,choice]
    cases h : next M T blocked b s with
    | none => rfl
    | some q =>
      simp only
      change q :: bundles (withCaps M cap K) T blocked b f (appendBundle M s q) =
        q :: bundles M T blocked b f (appendBundle M s q)
      exact congrArg (List.cons q) (ih _ (by simpa [bundles,h] using mass)
        (by simpa [bundles,h] using services))

end GTAll.Service
