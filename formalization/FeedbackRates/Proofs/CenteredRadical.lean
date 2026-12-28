module

public import FeedbackRates.Proofs.CarryGrowth
public import FeedbackRates.Proofs.RadicalHeight

/-!
# Low-denominator representation of long products of radicals near their central values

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

namespace Window
variable {X : Type}

variable (F : Frame X) {a b : X → ℕ} {s t : X → ℤ}

open Estimate

def level (n : ℕ) (T : ℤ) (m : ℕ) : ℤ := ↑(m/n)+T

def band (n : ℕ) (T : ℤ) (D : ℕ) (r : A) (m : ℕ) :=
  r^(m%n) * interpolate (r^n) D (level n T m)

def multiplier (n : ℕ) (q : ℚ) (D : ℕ) := n*q.den * denom n q.den (q⁻¹).den D

theorem multiplier_pos (p : 0 < n) (q : ℚ) (D : ℕ) : 0 < multiplier n q D :=
  Nat.mul_pos (Nat.mul_pos p (Rat.den_pos _))
    (Nat.mul_pos (Nat.pow_pos (Rat.den_pos _)) (Nat.pow_pos
      (Nat.mul_pos (Nat.pow_pos p) (Rat.den_pos _))))

theorem clear_rat (q : ℚ) : IsIntegral ℤ ((q.den : A) * q) := by
  rw [show (q.den : A)*q = (q.num : A) by exact_mod_cast q.den_mul_eq_num]
  exact isIntegral_intCast _

theorem band_clear_aux {T : ℤ} {q : ℚ} {r : A} (eq : r^n = q)
    (u : IsPrimitiveRoot z n) (p : 0 < n) (h : knows F z a)
    (e : binomials F n (fun x => level n T (a x))) (D : ℕ) :
    (fun x => (multiplier n q D:A) * band n T D r (a x)) ∈ F.ring := by
  have w := sample F u p h (fun i => (q.den : A) * r^i.val)
    (fun i => by simpa using clear_one (D:=1) p eq (by simp : i.val ≤ 1*n))
  have h1 : IsIntegral ℤ ((q.den : A) * (r^n - 1)) := by
    rw [eq,mul_sub,mul_one]
    exact (clear_rat q).sub (isIntegral_natCast _)
  have h2 : IsIntegral ℤ (((q⁻¹).den : A) * (r^n)⁻¹) := by
    rw [eq,← Rat.cast_inv]
    exact clear_rat _
  have v := F.ring.mul_mem w (clear_interpolation (D:=D) F e h1 h2)
  convert v using 1
  funext x
  simp only [Pi.mul_apply,multiplier,Nat.cast_mul,band,residue]
  ring

theorem band_clear {q : ℚ} {r : A} (eq : r^n = q)
    (u : IsPrimitiveRoot z n) (p : 0 < n) (d : ι → X → ℕ)
    (h : ∀ i, knows F z (d i)) (l : ∀ i x, d i x < n) (I : Finset ι) (T : ℤ) (D : ℕ) :
    (fun x => (multiplier n q D:A) * band n T D r (∑ i ∈ I, d i x)) ∈ F.ring := by
  obtain ⟨v,k⟩ := carries F u p d h l I
  exact band_clear_aux F eq u p v (binomials_add F k (binomials_const F _ _)) D

theorem band_exact {T : ℤ} (p : z ≠ 0) (h : (level n T m).natAbs ≤ D) :
    band n T D z m = z^m * (z^n)^T := by
  rw [band,centered (pow_ne_zero n p) h,level,zpow_add₀ (pow_ne_zero n p),
    zpow_natCast,← pow_mul,← mul_assoc,← pow_add,Nat.mod_add_div]

theorem band_growth {C : ℝ} (g : G) {r : A} (h : 0 ≤ C)
    (e : ‖included g (r^n-1)‖ ≤ exp C) (v : ‖included g (r^n)⁻¹‖ ≤ exp C)
    (e' : ‖included g (r^n)‖ ≤ exp C) (p : 0 < n) (T : ℤ) (m D : ℕ) :
    ‖included g (band n T D r m)‖ ≤ exp (C + (level n T m).natAbs + D*(5+3*C)) := by
  rw [band,map_mul,norm_mul,map_pow,norm_pow,add_assoc,Real.exp_add]
  apply mul_le_mul _ (growth g h e v _ _) (norm_nonneg _) (Real.exp_pos _).le
  rw [map_pow,norm_pow] at e'
  rcases le_total ‖included g r‖ 1 with k|k
  · exact (pow_le_one₀ (norm_nonneg _) k).trans (Real.one_le_exp h)
  exact (pow_le_pow_right₀ k (Nat.mod_lt _ p).le).trans e'

end Window

end Kummer
end FeedbackProof
end
