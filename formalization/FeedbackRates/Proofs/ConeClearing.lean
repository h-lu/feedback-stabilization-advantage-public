module

public import FeedbackRates.Proofs.ConeDigits

/-!
# A single positive integer for all fixed inputs to the endpoint calculation

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof

namespace Cone
open AddMonoidAlgebra
open scoped Pointwise
variable {R : Type} [CommRing R] {ι : Type} {i j k : Point} {n N D : ℕ}

open Real (exp log)
variable {a b r s x y σ τ ε c H : ℝ} {A B : Beam}

structure Clears (a b r s : ℝ) (D : ℕ) : Prop where
  pos : 0 < D
  da : Digits D 1 a⁻¹
  db : Digits D 1 b⁻¹
  dr : Digits D 1 r
  ds : Digits D 1 s
  slope : Digits D 1 (Mech.slope a r s 0)
  inv : Digits D 1 (jump a r s)⁻¹
  value : Digits D 1 (s*star a b r s)

theorem clear_exists (a b r s : ℚ) (e : ¬ Irrational (star a b r s)) :
    ∃ D, Clears a b r s D := by
  classical
  obtain ⟨z,hz⟩ := not_not.mp e
  let k := (if r = 1 then 1-s else r-1)/(a-1)
  let t := (k*(r-a)/r)⁻¹
  have eq : (k:ℝ) = Mech.slope a r s 0 := by
    by_cases u : r = 1
    · subst r
      simp [k,Mech.slope,knot]
    simp [k,u,Mech.slope,knot,show (r:ℝ) ≠ 1 by exact_mod_cast u]
  have inv : (t:ℝ) = (jump a r s)⁻¹ := by simp [t,jump,eq]
  let T : Finset ℚ := {a⁻¹,b⁻¹,r,s,k,t,s*z}
  let D := ∏ i ∈ T, i.den
  have d (i : ℚ) (m : i ∈ T) : Digits D 1 i := by
    rw [Digits,pow_one]
    exact whole_rat i (Finset.dvd_prod_of_mem Rat.den m)
  refine ⟨D,Finset.prod_pos fun _ _ => Rat.den_pos _,?_,?_,d r (by simp [T]),
    d s (by simp [T]),?_,?_,?_⟩
  · rw [← Rat.cast_inv]
    exact d _ (by simp [T])
  · rw [← Rat.cast_inv]
    exact d _ (by simp [T])
  · rw [← eq]
    exact d _ (by simp [T])
  · rw [← inv]
    exact d _ (by simp [T])
  rw [← hz,← Rat.cast_mul]
  exact d _ (by simp [T])

def Beam.span (A : Beam) := A.q + A.p + 1

theorem Beam.q_le (A : Beam) : A.q ≤ A.span := by unfold span; omega
theorem Beam.p_le (A : Beam) : A.p ≤ A.span := by unfold span; omega
theorem Beam.span_pos (A : Beam) : 1 ≤ A.span := by unfold span; omega

namespace Clears
variable (d : Clears a b r s D)
include d

theorem base (A : Beam) : Digits D (2*A.span) (A.base r s) := by
  rw [Beam.base,two_mul]
  exact (d.ds.power A.q_le).mul (d.dr.power A.p_le)

theorem twist (A : Beam) : Digits D (2*A.span) (A.twist a b) := by
  rw [Beam.twist,two_mul,div_eq_mul_inv,← inv_pow,← inv_pow]
  exact (d.db.power A.q_le).mul (d.da.power A.p_le)

theorem full (A : Beam) : Digits D (4*A.span) (A.full a b r s) := by
  rw [show 4*A.span=2*A.span+2*A.span by omega]
  exact (d.base A).mul (d.twist A)

theorem knot (l : n ≤ A.span) : Digits D A.span (FeedbackProof.knot r s n) := by
  unfold FeedbackProof.knot
  split
  · exact (((Digits.one D 1).sub d.ds).raise A.span_pos).integer (Zval.nat n)
  exact d.dr.power l

theorem total (A : Beam) : Digits D A.span (totalDrift r s A) := by
  apply (d.ds.power (show A.q+1 ≤ A.span by unfold Beam.span; omega)).integer
  split
  · exact Zval.nat _
  exact Zval.zero

end Clears

end Cone
end FeedbackProof
end
