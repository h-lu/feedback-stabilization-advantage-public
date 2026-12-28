module

public import FeedbackRates.Proofs.FacingRotation

/-!
# Two independent prime directions in the cyclotomic quotient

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

namespace Facing
open Matrix Estimate Clock Transfer
variable {B K Y δ ε : ℝ} {z w : A} {r : ι → A} {t : ι → ℝ}
variable {Z : Sq A m} {τ g : G}

variable {p q i j : ℕ} {σ W : ℝ}

def level (p q k : ℕ) := (p*q)^(2*k)

def step (p q k : ℕ) (v : Fin k × Fin k) := p^(v.1.val+1) * q^(v.2.val+1)

theorem select (d : 0 < D) :
    ∃ p q, p.Prime ∧ q.Prime ∧ p.Coprime q ∧ D.Coprime (p*q) := by
  obtain ⟨p,a,b⟩ := Nat.exists_infinite_primes (D+1)
  obtain ⟨q,c,e⟩ := Nat.exists_infinite_primes (p+1)
  have y (l : ℕ) (m : l.Prime) (v : D < l) : D.Coprime l :=
    (m.coprime_iff_not_dvd.mpr (fun u => v.not_ge (Nat.le_of_dvd d u))).symm
  exact ⟨p,q,b,e,(Nat.coprime_primes b e).mpr (by omega),
    (y _ b a).mul_right (y _ e (by omega))⟩

theorem step_square (p q k : ℕ) (v : Fin k × Fin k) :
    step p q k v * step p q k v ∣ level p q k := by
  have t : step p q k v ∣ (p*q)^k := by
    rw [mul_pow]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ v.1.isLt) (pow_dvd_pow _ v.2.isLt)
  rw [level,two_mul,pow_add]
  exact Nat.mul_dvd_mul t t

theorem exponent {s r : ℕ} (a : 1 < p) (u : p.Coprime q)
    (h : p^i*q^s = p^j*q^r) : i ≤ j := by
  apply (Nat.pow_dvd_pow_iff_le_right a).mp
  apply (u.pow i r).dvd_of_dvd_mul_right
  rw [← h]
  exact dvd_mul_right _ _

theorem step_injective (a : p.Prime) (b : q.Prime) (u : p.Coprime q) (k : ℕ) :
    Function.Injective (step p q k) := by
  intro v w e
  unfold step at e
  have f := exponent a.one_lt u e
  have g := exponent a.one_lt u e.symm
  rw [mul_comm,mul_comm (p^((w.1).val+1))] at e
  have h := exponent b.one_lt u.symm e
  have l := exponent b.one_lt u.symm e.symm
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem half (a : p.Prime) (i : ℕ) : p^(i+1) ≤ 2*(p^(i+1)).totient := by
  rw [Nat.totient_prime_pow a (by omega),Nat.add_sub_cancel,pow_succ,mul_left_comm]
  exact Nat.mul_le_mul_left _ (by have := a.two_le; omega)

theorem quarter (a : p.Prime) (b : q.Prime) (u : p.Coprime q)
    (v : Fin k × Fin k) : step p q k v ≤ 4*(step p q k v).totient := by
  unfold step
  rw [Nat.totient_mul (u.pow _ _)]
  have y := Nat.mul_le_mul (half a v.1.val) (half b v.2.val)
  linarith only [y]

theorem step_pos (a : p.Prime) (b : q.Prime) (v : Fin k × Fin k) :
    0 < step p q k v := by
  have := a.pos
  have := b.pos
  unfold step
  positivity

end Facing
end Kummer
end FeedbackProof
end
