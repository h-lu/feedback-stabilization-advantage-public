module

public import FeedbackRates.Proofs.FiberOrbit

/-!
# Algebraic matrices of controlled size throughout the tower of roots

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

namespace Transfer
open Matrix Estimate Clock
variable {Ω : Type} {B Y K δ ε : ℝ}

open Hilbert
variable {t : ι → ℝ} {R : ℕ → ι → A} {z u : ℂ}


def markedAll (t : ι → ℝ) (R : ℕ → ι → A) := ∀ n, 0 < n → marked n t (R n)

theorem chooseTower (a : ∀ i, rationalExp (t i)) : ∃ R, markedAll t R := by
  have v (n : ℕ) : ∃ r, 0 < n → marked n t r := by
    by_cases p : 0 < n
    · obtain ⟨r,h⟩ := marking p a
      exact ⟨r,fun _ => h⟩
    exact ⟨0,fun h => False.elim (p h)⟩
  exact Classical.axiomOfChoice v

def datum (R : ℕ → ι → A) (i : ι) : Data := fun n => kernel n (R n i)
def angle (R : ℕ → ι → A) (i : ι) (n : ℕ) (g : G) : ℂ :=
  included g (R n i) / (R n i:ℂ)

theorem angle_tag (v : markedAll t R) (p : 0 < n) {g : G} {h : ι → Fin n}
    (w : Sieve.tag (R n) g h) (i : ι) : angle R i n g = primitive n ^ (h i).val := by
  rw [angle,w,mul_div_cancel_right₀ _ (show (R n i:ℂ) ≠ 0 from
    fun e => (v n p i).1.1 (Subtype.ext e))]

theorem angle_unit (v : markedAll t R) (p : 0 < n) (g : G) (i : ι) :
    ‖angle R i n g‖ = 1 := by
  obtain ⟨_,w⟩ := Sieve.pick p (v n p) g
  rw [angle_tag v p w,norm_pow,(is_primitive p).norm'_eq_one p.ne',one_pow]

theorem angle_read (v : markedAll t R) (p : 0 < n) (g : G) (i : ι) :
    included g (R n i) = angle R i n g * Complex.exp ((t i:ℂ)/n) := by
  obtain ⟨_,w⟩ := Sieve.pick p (v n p) g
  rw [angle_tag v p w,w,(v n p i).2,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_natCast]

variable [Fintype ι]

theorem datum_priced (a : ∀ i, rationalExp (t i)) (v : markedAll t R) (i : ι) :
    priced (datum R i) := by
  obtain ⟨q,e⟩ := a i
  refine ⟨9,by norm_num,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop q.den,
    eventually_ge_atTop (q⁻¹).den,large 0 t] with n p d l h
  obtain ⟨w,b⟩ := Hilbert.cost n q d l
  refine ⟨⟨_,w,b,kernel_cleared p (constant_power p e (v n p i).2)⟩,fun g => ?_⟩
  rw [datum,algebraic]
  refine (kernel_size p (v n p) h.1 i g).mono ?_
  calc
    _ ≤ (exp n)^3 := pow_le_pow_left₀ (by positivity) (exp_covers _) _
    _ ≤ exp (9*n) := by
      rw [← Real.exp_nat_mul,Real.exp_le_exp]
      gcongr
      norm_num

omit [Fintype ι] in
theorem arbitrarily_large (b : 0 < D) (m : ℕ) : ∃ n ≥ m, 0 < n ∧ D.Coprime n :=
  ⟨1+m*D,(Nat.le_mul_of_pos_right m b).trans (Nat.le_add_left _ _),by positivity,
    (Nat.coprime_add_mul_right_right D 1 m).mpr (Nat.coprime_one_right _)⟩

end Transfer
end Kummer
end FeedbackProof
end
