module

public import FeedbackRates.Proofs.SieveDifference

/-!
# A common polynomial row space for many clocks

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

namespace Sieve
open Polynomial
variable {a b L p : ℕ} {ι : Type} [Fintype ι] {α β : ℂ}

variable {S : Set (Fin n)} {M U W : Matrix (Fin n) (Fin n) ℂ}
  {ε η : ℝ} {c : Fin n → ℂ}

/-- The degree bound and the set of columns are common to the whole family. -/
def compress (c : Fin n → ℂ) (L : ℕ) (S : Set (Fin n))
    (M : Matrix (Fin n) (Fin n) ℂ) (ε : ℝ) :=
  ∀ i, ∃ P : ℂ[X], P.natDegree ≤ L ∧ ∀ j ∈ S, ‖M i j - P.eval (c j)‖ ≤ ε

theorem compress.mono (h : compress c L S M ε) (d : L ≤ k)
    {T : Set (Fin n)} (s : T ⊆ S) (p : ε ≤ η) : compress c k T M η := by
  intro i
  obtain ⟨P,v,t⟩ := h i
  exact ⟨P,v.trans d,fun j m => (t _ (s m)).trans p⟩

theorem compress.zero (h : 0 ≤ ε) : compress c L S 0 ε := by
  intro i
  exact ⟨0,by simp,fun _ _ => by simpa using h⟩

theorem compress.add (f : compress c L S M ε) (g : compress c L S U η) :
    compress c L S (M+U) (ε+η) := by
  intro i
  obtain ⟨p,a,v⟩ := f i
  obtain ⟨q,b,t⟩ := g i
  refine ⟨p+q, (natDegree_add_le ..).trans (max_le a b),fun j x => ?_⟩
  rw [Matrix.add_apply,eval_add,add_sub_add_comm]
  exact (norm_add_le ..).trans (add_le_add (v _ x) (t _ x))

theorem compress.smul (h : compress c L S M ε) (x : ℂ) :
    compress c L S (x • M) (‖x‖*ε) := by
  intro i
  obtain ⟨P,v,t⟩ := h i
  refine ⟨C x * P,(natDegree_C_mul_le ..).trans v,fun j k => ?_⟩
  rw [Matrix.smul_apply,smul_eq_mul,eval_mul,eval_C,← mul_sub,norm_mul]
  gcongr
  exact t _ k

theorem compress.sum {f : ι → Matrix (Fin n) (Fin n) ℂ} {e : ι → ℝ}
    (h : ∀ i, compress c L S (f i) (e i)) :
    compress c L S (∑ i, f i) (∑ i, e i) := by
  classical
  suffices g : ∀ s : Finset ι, compress c L S (∑ i ∈ s, f i) (∑ i ∈ s, e i) from g _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact .zero le_rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (h a).add ih

theorem compress.left (h : compress c L S M ε) (f : limitOn U R) :
    compress c L S (U*M) (n*(R*ε)) := by
  choose P a b using h
  intro i
  refine ⟨∑ k, C (U i k)*P k,
    natDegree_sum_le_of_forall_le _ _ (fun k _ => (natDegree_C_mul_le ..).trans (a k)),
    fun j g => ?_⟩
  rw [Matrix.mul_apply,eval_finsetSum,← Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  refine (Finset.sum_le_card_nsmul _ _ (R*ε) ?_).trans (by simp)
  intro k _
  rw [eval_mul,eval_C,← mul_sub,norm_mul]
  exact mul_le_mul (f i k) (b _ j g) (norm_nonneg _) ((norm_nonneg _).trans (f i k))

theorem compress.restrict (h : compress c L S M ε) (hε : 0 ≤ ε)
    {d : Fin n → ℂ} (f : ∀ j, j ∈ S → d j = 1) (g : ∀ j, j ∉ S → d j = 0) :
    small (M * diagonal d) (L+1) ε := by
  choose P a b using h
  let A := Matrix.of fun i j => (P i).eval (c j) * d j
  refine ⟨A,le_trans (sum_rank (τ:=Fin (L+1))
    (fun i k => (P i).coeff k.val) (fun k j => c j^k.val * d j) ?_)
    (Fintype.card_fin _).le,fun i j => ?_⟩
  · intro i j
    rw [show A i j = _ from Matrix.of_apply _ i j,eval_eq_sum_range' (Nat.lt_succ_iff.mpr (a i)),
      Finset.sum_mul,Fin.sum_univ_eq_sum_range (fun k => (P i).coeff k * (c j^k*d j)) (L+1)]
    simp only [mul_assoc]
  rw [Matrix.mul_diagonal,show A i j = _ from Matrix.of_apply _ i j,← sub_mul]
  by_cases l : j ∈ S
  · rw [f j l,mul_one]
    exact b i j l
  rw [g j l,mul_zero,norm_zero]
  exact hε

end Sieve
end Clock

end Kummer
end FeedbackProof
end
