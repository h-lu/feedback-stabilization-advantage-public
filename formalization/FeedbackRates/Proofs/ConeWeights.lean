module

public import FeedbackRates.Proofs.ConeJump

/-!
# Exponential weights on the two rays and strict positivity in the open cone

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cone
open AddMonoidAlgebra
open scoped Pointwise
variable {R : Type} [CommRing R] {ι : Type} {i j k : Point} {n N D : ℕ}

open Real (exp log)
variable {a b r s x y σ τ ε c u v H : ℝ} {A B : Beam} {p q l : ℕ}

namespace Beam

def base (A : Beam) (r s : ℝ) := s^A.q * r^A.p
def twist (A : Beam) (a b : ℝ) := (b^A.q)⁻¹ / a^A.p
def full (A : Beam) (a b r s : ℝ) := A.base r s * A.twist a b
def cost (A : Beam) (r s : ℝ) := -(log s + A.slope * log r)
def Decays (A : Beam) (a b r s c : ℝ) : Prop :=
  A.base r s ≤ exp (-(A.q*c)) ∧ A.full a b r s ≤ exp (-(A.q*c))

theorem base_mix (r s : ℝ) (A B : Beam) (i : Point) :
    wt0 r s (A.mix B i) = mono (A.base r s) (B.base r s) i := by
  simp only [wt0,mono,base,mix,pow_add,pow_mul,mul_pow]
  ring

theorem twist_mix (a b : ℝ) (A B : Beam) (i : Point) :
    multiplier a b (A.mix B i) = mono (A.twist a b) (B.twist a b) i := by
  simp only [multiplier,mono,twist,mix,pow_add,pow_mul,div_pow,inv_pow,mul_inv]
  ring

theorem atom_mix (a b r s : ℝ) (A B : Beam) (i : Point) :
    atom a b r s (A.mix B i) =
      mono (A.full a b r s) (B.full a b r s) i - mono (A.base r s) (B.base r s) i := by
  simp only [atom,base_mix,twist_mix,mono,full,mul_pow]
  ring

end Beam

def rate (a b r s : ℝ) := -(log s + nu a b * log r)

variable (h : seriesData a b r s)
include h

theorem rate_pos : 0 < rate a b r s := by
  have l := Real.log_neg h.prod_pos h.decay
  rw [Real.log_mul h.ps.ne' (Real.rpow_pos_of_pos h.pr _).ne',Real.log_rpow h.pr] at l
  exact neg_pos.mpr l

theorem mul_exp (i : Point) : multiplier a b i = exp (off (nu a b) i * log a) := by
  rw [multiplier,← h.power,off,Real.rpow_def_of_pos h.pa,← Real.rpow_natCast a i.2,
    Real.rpow_def_of_pos h.pa,← Real.exp_sub]
  congr 1
  ring

theorem Beam.twist_exp (A : Beam) : A.twist a b = exp (A.err (nu a b) * log a) :=
  mul_exp h (A.q,A.p)

theorem Beam.base_exp (A : Beam) : A.base r s = exp (-(A.q * A.cost r s)) := by
  rw [Beam.base,Beam.cost,mul_neg,neg_neg,mul_add,← mul_assoc,A.q_mul,Real.exp_add,
    Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log h.ps,Real.exp_log h.pr]

theorem Beam.full_exp (A : Beam) : A.full a b r s =
    exp (-(A.q * (A.cost r s - (nu a b-A.slope)*log a))) := by
  rw [Beam.full,A.base_exp h,A.twist_exp h,← Real.exp_add,Beam.err]
  congr 1
  rw [mul_sub,← mul_assoc (A.q:ℝ) (_-_),mul_sub,A.q_mul]
  ring

theorem Beam.pos_base (A : Beam) : 0 < A.base r s := by
  rw [A.base_exp h]; exact Real.exp_pos _

theorem Beam.pos_full (A : Beam) : 0 < A.full a b r s := by
  rw [A.full_exp h]; exact Real.exp_pos _

theorem strip_pos (e : σ = 1 ∨ σ = -1) (w : wedge (nu a b) σ A i) :
    0 < strip a b r s σ A i := by
  classical
  have p : 0 < wt0 r s i := mul_pos (pow_pos h.ps _) (pow_pos h.pr _)
  rw [strip,ite_eq_left w,atom,mul_left_comm,mul_exp h]
  apply mul_pos p
  have t := w.2
  rcases e with e|e
  · rw [e,one_mul] at t ⊢
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos t (Real.log_pos h.a1)))
  rw [e,neg_one_mul,neg_pos] at t ⊢
  exact sub_neg.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos t (Real.log_pos h.a1)))

theorem strip_nn (e : σ = 1 ∨ σ = -1) (A : Beam) (i : Point) :
    0 ≤ strip a b r s σ A i := by
  by_cases w : wedge (nu a b) σ A i
  · exact (strip_pos h e w).le
  rw [strip_none w]

end Cone
end FeedbackProof
end
