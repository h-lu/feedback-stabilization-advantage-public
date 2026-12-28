module

public import FeedbackRates.Proofs.PatchSeparation

/-!
# Recovering coefficients from two families of mixed moments

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Patch
open Real (exp log)
variable {ι : Type} [Fintype ι] {n K T R : ℕ} {H B U : ℝ} {c : ι → ℝ}

variable {w : ι → Cell} {t : Fin 4 → ℝ}

open LogTest
variable {q : Query} {u : ι → ℤ}

theorem fiber_zero {a : ι → Fin T}
    (h : ∀ k < T, ∑ i, c i * (a i:ℝ)^k = 0) (u : Fin T) :
    ∑ i, (if u = a i then c i else 0) = 0 := by
  have pu := u.isLt
  let d (y : Fin T) := ∑ i, (if y = a i then c i else 0)
  have w : d = 0 := by
    apply jets_independent (n:=T-1) (t:=fun y : Fin T => (y.val:ℝ))
      (u:=fun _ : Unit => 0)
    · intro i j e
      exact Fin.ext (Nat.cast_injective (R:=ℝ) e)
    · exact Function.injective_of_subsingleton _
    · simp only [Fintype.card_fin,Fintype.card_unit,mul_one]
      omega
    intro _ k hk
    simp only [jet,d,mul_zero,Real.exp_zero,mul_one,Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact h k (by omega)
  exact congrFun w u

theorem two_fibers {a b : ι → Fin T} (inj : Function.Injective fun i => (a i,b i))
    (h : ∀ j < T, ∀ k < T, ∑ i, c i * (b i:ℝ)^j * (a i:ℝ)^k = 0) : c = 0 := by
  funext x
  let d (i : ι) := if a x = a i then c i else 0
  have q (j) (e : j < T) : ∑ i, d i * (b i:ℝ)^j = 0 := by
    simpa only [d,ite_mul,zero_mul] using
      fiber_zero (c:=fun i => c i * (b i:ℝ)^j) (a:=a) (h j e) (a x)
  have r := fiber_zero (c:=d) (a:=b) q (b x)
  rw [Finset.sum_eq_single x] at r
  · simpa [d] using r
  · intro i _ hi
    simp only [d]
    split
    · rw [ite_eq_right (show a x ≠ a i by
        intro e
        exact hi (inj (Prod.ext e (by assumption))).symm)]
    · rfl
  · simp

end LogMatrix.Patch
end FeedbackProof
end
