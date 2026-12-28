module

public import FeedbackRates.Proofs.ClockGap

/-!
# Common denominators of cyclic quadratic tests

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

variable {X M N U V : Matrix (Fin n) (Fin n) ℂ}

variable {g : G} {c : Fin n} {h h' : ι → Fin n} {H : Subgroup G}

def clears (d : ℕ) (M : Matrix (Fin n) (Fin n) A) :=
  ∀ i j, IsIntegral ℤ ((d:A)*M i j)

variable {Z W : Matrix (Fin n) (Fin n) A}

theorem clears.mul (p : clears m Z) (q : clears k W) : clears (m*k) (Z*W) := by
  intro i j
  rw [Matrix.mul_apply,Finset.mul_sum]
  refine IsIntegral.sum _ fun l _ => ?_
  rw [Nat.cast_mul,mul_mul_mul_comm]
  exact (p _ _).mul (q _ _)

theorem clears.sub (p : clears m Z) (q : clears k W) : clears (m*k) (Z-W) := by
  intro i j
  rw [Matrix.sub_apply,Nat.cast_mul,mul_sub,mul_comm (m:A),mul_assoc,mul_comm (k:A) m,
    mul_assoc (m:A)]
  exact ((isIntegral_natCast _).mul (p _ _)).sub ((isIntegral_natCast _).mul (q _ _))

theorem clears.diag (d : Fin n → ℕ) :
    clears 1 (diagonal (fun i => (d i:A))) := by
  intro i j
  rw [Nat.cast_one,one_mul,Matrix.diagonal_apply]
  split
  · exact isIntegral_natCast _
  exact isIntegral_zero

theorem clears.cyclic_matrix (p : 0 < n) (e : z^n = 1) {q : ℚ} (v : w^n = q) :
    clears (n*q.den) (cyclic n z w) := by
  intro i j
  rw [cyclic,of_apply,Finset.mul_sum]
  refine IsIntegral.sum _ fun l _ => ?_
  rw [Nat.cast_mul,mul_comm (n:A),mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast p.ne')]
  have a : ((z^i.val)⁻¹ * w * z^j.val)^n = (q:A) := by
    rw [mul_pow,mul_pow,inv_pow,pow_right_comm z i.val,pow_right_comm z j.val,e,
      one_pow,one_pow,inv_one,one_mul,mul_one,v]
  simpa using clear_one (D:=1) p a (by simp : l.val ≤ 1*n)

def divisor (n : ℕ) (q : ℚ) := n*(q⁻¹).den*(n*q.den)

theorem divisor_bound (p : 0 < n) (q : ℚ) (a : q.den ≤ n) (b : (q⁻¹).den ≤ n) :
    0 < divisor n q ∧ divisor n q ≤ n^4 := by
  unfold divisor
  exact ⟨Nat.mul_pos (Nat.mul_pos p (Rat.den_pos _)) (Nat.mul_pos p (Rat.den_pos _)),
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ b) (Nat.mul_le_mul_left _ a)).trans_eq (by ring)⟩

theorem clears.inc (p : 0 < n) (e : z^n = 1) {q : ℚ} (v : w^n = q) (c h : Fin n) :
    clears (divisor n q) (increment n z w c h) := by
  have w' : w⁻¹^n = (↑q⁻¹:A) := by rw [inv_pow,v,Rat.cast_inv]
  have g := (((clears.cyclic_matrix p e (q:=q⁻¹) w').mul
    (clears.diag (fun j => (c*j).val))).mul (clears.cyclic_matrix p e v)).sub
    (clears.diag (fun j => (c*j+h).val))
  simpa only [Nat.mul_one,divisor,increment,action] using g

theorem clears.probe_matrix (q : Shape ι) (p : 0 < n) (e : z^n = 1)
    {s : ι → ℚ} (v : ∀ i, r i^n = s i) (d : ∀ i, (s i).den ≤ n)
    (u : ∀ i, ((s i)⁻¹).den ≤ n) (c : Fin n) (h : ι → Fin n) :
    ∃ k, 0 < k ∧ k ≤ n^16 ∧ clears k (probe q n z r c h) := by
  have f (i : ι) := clears.inc p e (v i) c (h i)
  have a (i : ι) := (divisor_bound p (s i) (d i) (u i)).1
  have b (i : ι) := (divisor_bound p (s i) (d i) (u i)).2
  refine ⟨_,?_,?_,((f q.a).mul (f q.b)).sub ((f q.c).mul (f q.d))⟩
  · exact Nat.mul_pos (Nat.mul_pos (a _) (a _)) (Nat.mul_pos (a _) (a _))
  exact (Nat.mul_le_mul (Nat.mul_le_mul (b _) (b _)) (Nat.mul_le_mul (b _) (b _))).trans_eq
    (by ring)

end Clock

end Kummer
end FeedbackProof
end
