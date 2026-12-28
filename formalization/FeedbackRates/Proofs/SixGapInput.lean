module

public import FeedbackRates.Proofs.SixGapIsolated
public import FeedbackRates.Proofs.RefinedPromise

/-!
# Logarithmic costs and reduced exponents for the original query codes

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus.SixGap

open Real (exp log)
open MvPolynomial Module LogMatrix

variable {ι κ : Type} {n r N D L : ℕ} {B C H x y z u v α : ℝ}
variable {p q g : Ring2} {a b : Power} {s t : ι → ℝ}

open LogMatrix.Patch.Contact.Divided
open Eff LogTest
variable {Q : Query} {f : Query → ℕ} {i j : Fin 4}

theorem cost.nonzero (h : cost N x) (n : x ≠ 0) : exp (-(2*N)) ≤ |x| := by
  obtain ⟨a,δ,p,l,z,v⟩ := h
  simpa using separated p l ((le_abs_self _).trans a) (Nat.cast_nonneg N)
    v (by simpa using z : Zval (δ*exp 0)) n

theorem digits_le (b : Refined.amount Q ≤ N) (i : Fin 4) :
    Refined.digits (Patch.bases Q i).num.natAbs + Refined.digits (Patch.bases Q i).den ≤ N :=
  le_trans (Finset.single_le_sum (f:=fun j => Refined.digits (Patch.bases Q j).num.natAbs +
    Refined.digits (Patch.bases Q j).den) (by intros; omega) (Finset.mem_univ i))
      (le_trans (Nat.le_add_left ..) b)

theorem entry (h : queryData Q) (b : Refined.amount Q ≤ N) (i : Fin 4) :
    cost N (Patch.table Q i) := by
  have a := digits_le b i
  let z := Patch.bases Q i
  have d : 0 < (z.den:ℝ) := Nat.cast_pos.mpr z.den_pos
  refine ⟨(Refined.numerator h i).trans (Nat.cast_le.mpr (by omega)),z.den,d,?_,Zval.nat _,?_⟩
  · rw [← Real.log_le_iff_le_exp d]
    exact (Refined.log_digits _).trans (Nat.cast_le.mpr (by unfold z; omega))
  rw [Patch.table,Real.exp_log (one_pos.trans (base_lower h i)),Rat.cast_def]
  change Zval ((z.den:ℝ)*(z.num/z.den))
  rw [mul_div_cancel₀ _ d.ne']
  exact Zval.cast _

theorem root_digits {r s : ℚ} {m n : ℕ} (h : 1 < r) (u : n.Coprime m)
    (e : r^n = s^m) : m < Refined.digits r.num.natAbs := by
  have d := congrArg (fun v : ℚ => v.num.natAbs) e
  simp only [Rat.num_pow,Int.natAbs_pow] at d
  obtain ⟨c,a,_⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow u d
  have k : 2 ≤ c := by
    by_contra! w
    have f := Nat.pow_le_pow_left (show c ≤ 1 by omega) m
    rw [one_pow,← a] at f
    exact (num_bound h).1.not_ge f
  have t := Nat.log_mono_right (b:=2) (Nat.pow_le_pow_left k m)
  rw [Nat.log_pow (by decide : 1 < 2), ← a] at t
  exact Nat.lt_succ_of_le t

theorem short_ratio (h : queryData Q) (b : Refined.amount Q ≤ N)
    (k : ¬Irrational (Patch.table Q i / Patch.table Q j)) :
    ∃ m n : ℕ, m ≤ N ∧ 0 < n ∧ n ≤ N ∧
      (n:ℝ) * (Patch.table Q i / Patch.table Q j) = m := by
  obtain ⟨z,t⟩ := not_not.mp k
  have p : 0 < (z:ℝ) := by
    rw [t]
    exact div_pos (Real.log_pos (base_lower h _)) (Real.log_pos (base_lower h _))
  have a := Rat.num_pos.mpr (Rat.cast_pos.mp p)
  have e : (z.den:ℝ) * (Patch.table Q i / Patch.table Q j) = z.num.natAbs := by
    rw [← t,Rat.cast_def,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr z.den_pos.ne'),
      ← Int.cast_natCast z.num.natAbs, Int.natAbs_of_nonneg a.le]
  have f := (log_power (Patch.query_pos h i) (Patch.query_pos h j)).mp e
  have r := root_digits (Patch.query_pos h i) z.reduced.symm f
  have s := root_digits (Patch.query_pos h j) z.reduced f.symm
  have u := digits_le b i
  have v := digits_le b j
  exact ⟨_,_,by omega,z.den_pos,by omega,e⟩

end Torus.SixGap
end FeedbackProof
end
