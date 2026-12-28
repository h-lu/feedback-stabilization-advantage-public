module

public import FeedbackRates.Proofs.ClusterLevel

/-!
# A simultaneous lower bound on shrinking disks for all integer polynomials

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

namespace Cluster
variable {K E : ℝ} {a b : ℂ} {s : Multiset ℂ}

open Level
variable {r : ℝ} {l : Level}

theorem unbounded_degree (u : 2 ≤ r) (g : good r l x) (k : 0 < l.degree) (e : p ≠ 0) :
    exp (-limit r l p) ≤ ((overC p).comp (disk (radius l) x)).mahlerMeasure := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit p v =>
    have a := eval_to_disk (overC p) (radius l) x
    rw [← real_as_complex] at a
    exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (limit.nonneg _ (by linarith) e))).trans
      ((constant_bound e (unit_degree v) _).trans a)
  | mul p i f a ih =>
    rw [limit.mul _ _ a.ne_zero f,neg_add,Real.exp_add,overC,Polynomial.map_mul,
      mul_comp,mahlerMeasure_mul]
    exact mul_le_mul (irreducible_bound a u g k) (ih f) (Real.exp_pos _).le
      (Polynomial.mahlerMeasure_nonneg _)

theorem obstacle (u : 2 ≤ r) (g : good r l x) (k : 0 < l.degree) (e : p ≠ 0)
    (y : (p.natDegree:ℝ) ≤ d)
    (a : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖(overC p).eval w‖ ≤ exp H)
    (b : ∀ w : ℂ, ‖w-x‖ ≤ exp (-radius l) → ‖(overC p).eval w‖ ≤ exp (-B)) :
    B ≤ r*(l.degree*H + 2*l.height*d) := by
  have v := (unbounded_degree u g k e).trans (disk_upper b)
  rw [Real.exp_le_exp,neg_le_neg_iff,limit] at v
  have h := k.trans_le l.larger
  exact v.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (at_one e a) k.le)
      (mul_le_mul_of_nonneg_left y (by positivity))) (by linarith))

theorem scaled (u : 2 ≤ r) (g : good r l x) (k : 0 < l.degree) (e : p ≠ 0)
    (y : (p.natDegree:ℝ) ≤ d*A)
    (a : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖(overC p).eval w‖ ≤ exp (H*A))
    (b : ∀ w : ℂ, ‖w-x‖ ≤ exp (-radius l) → ‖(overC p).eval w‖ ≤ exp (-(B*A)))
    (ap : 0 < A) : B ≤ r*(l.degree*H + 2*l.height*d) := by
  apply le_of_mul_le_mul_right _ ap
  exact (obstacle u g k e y a b).trans_eq (by ring)

end Cluster

end Spectrum
end LogMatrix
end FeedbackProof
end
