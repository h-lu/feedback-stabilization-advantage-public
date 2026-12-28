module

public import FeedbackRates.Proofs.ScaleCritical

/-!
# Factorwise height bounds away from a critical polynomial

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Spectrum
open Real (exp log)
open Polynomial
variable {D n m : ℕ} {p q : ℤ[X]} {P Q : ℂ[X]} {z w : ℂ} {A B H M d x : ℝ}

namespace Level
variable {s t : Level} {C : ℝ}

theorem limit.nonneg (s : Level) (y : 0 ≤ C) (e : p ≠ 0) :
    0 ≤ limit C s p := by
  have a := s.nonneg
  have b := s.nonneg.trans s.larger
  have l := height_nonneg e
  unfold limit
  positivity

theorem constant_bound (e : p ≠ 0) (d : p.natDegree = 0) (x : ℝ) :
    1 ≤ |aeval x p| := by
  have h := eq_C_of_natDegree_eq_zero d
  have b : p.coeff 0 ≠ 0 := fun k => e (h.trans (by rw [k,map_zero]))
  conv_rhs => rw [h,aeval_C,algebraMap_int_eq,eq_intCast]
  exact_mod_cast Int.one_le_abs b

theorem unit_degree (e : IsUnit p) : p.natDegree = 0 := by
  obtain ⟨u,_,rfl⟩ := Polynomial.isUnit_iff.mp e
  simp

theorem associated_value (x : ℝ) (e : Associated p q) : |aeval x p| = |aeval x q| := by
  obtain ⟨u,rfl⟩ := e
  rw [map_mul,abs_mul]
  obtain ⟨v,y,h⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← h,aeval_C,algebraMap_int_eq,eq_intCast]
  rcases Int.isUnit_iff.mp y with m|m <;> simp [m]

def good (C : ℝ) (s : Level) (x : ℝ) := ∀ p, ¬ Critical C s x p

theorem good.lower (g : good C s x) (cp : 0 ≤ C) (e : p ≠ 0) (a : s.accepts p) :
    exp (-limit C s p) ≤ |aeval x p| := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit p v =>
    exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (limit.nonneg s cp e))).trans
      (constant_bound e (unit_degree v) _)
  | mul p i u r ih =>
    obtain ⟨b,y⟩ := accepts.reduce r.ne_zero u a
    rw [limit.mul s C r.ne_zero u,map_mul,abs_mul,neg_add,Real.exp_add]
    apply mul_le_mul _ (ih u y) (Real.exp_pos _).le (abs_nonneg _)
    rcases Nat.eq_zero_or_pos i.natDegree with k|k
    · exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (limit.nonneg s cp r.ne_zero))).trans
        (constant_bound r.ne_zero k _)
    exact le_of_not_gt fun h => g i ⟨r,k,b,h⟩

theorem good.uniform (g : good C s x) (cp : 0 ≤ C) (e : p ≠ 0) (a : s.accepts p) :
    exp (-(3*C*s.degree*s.height)) ≤ |aeval x p| := by
  apply le_trans _ (g.lower cp e a)
  rw [Real.exp_le_exp,neg_le_neg_iff,limit]
  have b := s.nonneg.trans s.larger
  linarith only [mul_le_mul_of_nonneg_left a.2 (mul_nonneg cp s.nonneg),
    mul_le_mul_of_nonneg_left a.1 (mul_nonneg cp b)]

end Level

end Spectrum
end LogMatrix
end FeedbackProof
end
