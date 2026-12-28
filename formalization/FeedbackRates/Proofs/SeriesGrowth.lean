module

public import FeedbackRates.Proofs.TailVolume

/-!
# Growth on and off the central interval, including negative exponents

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

open Matrix Estimate
variable [Fintype X] [DecidableEq X] {C B Y : ℝ}

variable {q : ℚ} {r : A}

theorem Control.zpow (cc : Control q C) (g : G) (t : ℤ) :
    ‖included g ((q:A)^t)‖ ≤ exp (t.natAbs*C) := by
  rw [Real.exp_nat_mul]
  cases t with
  | ofNat j =>
    rw [Int.ofNat_eq_natCast,zpow_natCast,map_pow,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (cc.direct g) _
  | negSucc j =>
    rw [zpow_negSucc,← inv_pow,map_pow,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (cc.inv g) _

theorem Control.small_power (eq : r^n = q) (cc : Control q C)
    (g : G) (p : 0 < n) (m : ℕ) : ‖included g (r^(m%n))‖ ≤ exp C := by
  have e : ‖included g (r^n)‖ ≤ exp C := by rw [eq]; exact cc.direct g
  rw [map_pow,norm_pow] at e ⊢
  rcases le_total ‖included g r‖ 1 with k|k
  · exact (pow_le_one₀ (norm_nonneg _) k).trans (Real.one_le_exp cc.pos)
  exact (pow_le_pow_right₀ k (Nat.mod_lt _ p).le).trans e

theorem Control.ordinary (eq : r^n = q) (cc : Control q C)
    (g : G) (p : 0 < n) (v : r ≠ 0) (T : ℤ) (m : ℕ) :
    ‖included g (r^m * (r^n)^T)‖ ≤ exp (C + (level n T m).natAbs*C) := by
  have e : r^m * (r^n)^T = r^(m%n) * (r^n)^(level n T m) := by
    rw [level,zpow_add₀ (pow_ne_zero _ v),zpow_natCast,← pow_mul,
      ← mul_assoc,← pow_add,Nat.mod_add_div]
  rw [e,eq,map_mul,norm_mul,Real.exp_add]
  exact mul_le_mul (cc.small_power eq g p m) (cc.zpow g _) (norm_nonneg _) (Real.exp_pos _).le

def growthRate (C : ℝ) (D : ℕ) (s : ℤ) :=
  (C + D*(5+3*C)) + (1+C)*s.natAbs

theorem growth_nonneg (h : 0 ≤ C) (D : ℕ) (s : ℤ) : 0 ≤ growthRate C D s := by
  unfold growthRate
  positivity

theorem both_bounds (eq : r^n = q) (cc : Control q C)
    (g : G) (p : 0 < n) (v : r ≠ 0) (T : ℤ) (m D : ℕ) :
    ‖included g (band n T D r m)‖ ≤ exp (growthRate C D (level n T m)) ∧
    ‖included g (r^m * (r^n)^T)‖ ≤ exp (growthRate C D (level n T m)) := by
  have t := band_growth (n:=n) g (r:=r) cc.pos (by rw [eq]; exact cc.diff g)
    (by rw [eq]; exact cc.inv g) (by rw [eq]; exact cc.direct g) p T m D
  have w := cc.pos
  unfold growthRate
  constructor
  · have u : 0 ≤ C * ((level n T m).natAbs:ℝ) := by positivity
    exact t.trans (Real.exp_le_exp.mpr (by linarith))
  have u : 0 ≤ D*(5+3*C) := by positivity
  exact (cc.ordinary eq g p v T m).trans (Real.exp_le_exp.mpr (by
    linarith [Nat.cast_nonneg (α:=ℝ) (level n T m).natAbs]))

omit [DecidableEq X] in
theorem sum_growth {K : ℝ} (d : X → ℤ) (h : 0 ≤ C)
    (b : ∑ i, ((d i).natAbs:ℝ) ≤ Fintype.card X * Y) (s : Finset X) :
    ∑ i ∈ s, (2*K + log 2 + growthRate C D (d i)) ≤
      s.card * (2*K + log 2 + C + D*(5+3*C)) + (1+C)*(Fintype.card X * Y) := by
  have u := (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => ((d i).natAbs:ℝ))
    (Finset.subset_univ s) (fun _ _ _ => Nat.cast_nonneg _)).trans b
  simp only [growthRate,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 1+C)]

end Window

end Kummer
end FeedbackProof
end
