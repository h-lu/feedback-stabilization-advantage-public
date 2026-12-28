module

public import FeedbackRates.Proofs.WeylLimits

/-!
# Algebraic branch corrections for the scalar of a Weyl commutator

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Clock
open Matrix Estimate Window Window.Fourier
variable {B K Y R δ σ ρ : ℝ} {u v : ℂ}

namespace Weyl
variable {a b s : A} {g : G} {c : Fin n} {h : ι → Fin n}

def liftLog (x : ℝ) (a : ℕ) : ℂ := (x:ℂ) + theta*a

def correction (z w s : A) (a b : ℕ) := ((z^(a*b))⁻¹*w^b*s^a)⁻¹

def probe (n : ℕ) (z w s : A) (a b : ℕ) :=
  correction z w s a b • commute n z w s

def target (q : Shape ι) (n : ℕ) (z : A) (r : ι → A) (h : ι → ℕ) :=
  probe n z (r q.a) (r q.b) (h q.a) (h q.b) -
    probe n z (r q.c) (r q.d) (h q.c) (h q.d)

theorem lift_mark (n : ℕ) (x : ℝ) (a : ℕ) :
    mark n (liftLog x a) = primitive n ^ a * (exp (x/n):ℂ) := by
  change _ = Complex.exp (theta/n) ^ a * _
  rw [mark,liftLog,← Complex.exp_nat_mul,Complex.ofReal_exp,Complex.ofReal_div,
    Complex.ofReal_natCast,← Complex.exp_add]
  exact congrArg _ (by ring)

theorem unwrapped (n : ℕ) (u v : ℂ) (a b : ℕ) (_p : 0 < n) :
    ((((primitive n)^ (a*b))⁻¹ * (mark n u)^b * (mark n v)^a)⁻¹) *
      center n u v = center n (u-theta*a) (v-theta*b) := by
  change (((Complex.exp (theta/n))^ (a*b))⁻¹ * _ * _)⁻¹ * _ = _
  rw [mark,mark,center,center,← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_nat_mul,
    ← Complex.exp_neg,← Complex.exp_add,← Complex.exp_add,← Complex.exp_neg,← Complex.exp_add,
    Nat.cast_mul]
  congr 1
  have := theta_ne
  field_simp
  ring

theorem corrected (p : 0 < n) (l : included g z = primitive n)
    (e : included g w = mark n u) (f : included g s = mark n v)
    (a b : ℕ) :
    included g (correction z w s a b) * center n u v =
      center n (u-theta*a) (v-theta*b) := by
  simp only [correction,map_inv₀,map_mul,map_pow,l,e,f]
  exact unwrapped n u v a b p

theorem lift_norm (n : ℕ) (x : ℝ) (a : ℕ) :
    ‖mark n (liftLog x a)‖ = exp (x/n) := by
  rw [mark,Complex.norm_exp,← Complex.ofReal_natCast,Complex.div_ofReal_re,liftLog,
    Complex.add_re,theta,Complex.mul_re,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  simp

theorem correction_cost (p : 0 < n) (l : included g z = primitive n)
    (e : included g w = mark n (liftLog x k)) (f : included g s = mark n (liftLog y d))
    (a b : ℕ) (i : a ≤ n) (j : b ≤ n) :
    ‖included g (correction z w s a b)‖ ≤ exp (|x|+|y|) := by
  simp only [correction,map_inv₀,map_mul,map_pow,l,e,f,norm_inv,norm_mul,norm_pow,
    lift_norm,(is_primitive p).norm'_eq_one p.ne',one_pow,inv_one,one_mul]
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_neg,Real.exp_le_exp]
  have hh (t : ℝ) (j : ℕ) (z : j ≤ n) : -((j:ℝ)*(t/n)) ≤ |t| := by
    rw [← mul_div_assoc,← neg_div,div_le_iff₀ (by positivity : 0 < (n:ℝ)),mul_comm |t|]
    rw [← mul_neg]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs t) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast z) (abs_nonneg _))
  rw [neg_add]
  exact add_le_add (hh x _ j) (hh y _ i)

end Weyl

end Clock

end Kummer
end FeedbackProof
end
