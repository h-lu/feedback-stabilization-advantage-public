module

public import FeedbackRates.Proofs.CasoratianOrder

/-!
# A simultaneous zero estimate for time shifts and polynomial coefficients

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Casoratian
open Matrix Polynomial
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} [Fintype ι] {N J K M L n b : ℕ} {B H Y σ : ℝ}
variable {p : ι → ℂ} {P : ι → ℂ[X]}


def zerosAt (p : ι → ℂ) (P : ι → ℂ[X]) (v : ι → ℂ) (m J : ℕ) :=
  ∀ k < J, ∑ i, (p i ^ m * v i) * (taylor (m:ℂ) (P i)).coeff k = 0

variable [DecidableEq ι] {o : ι → ℕ} {V : Matrix ι ι ℂ}

theorem at_one (e : Function.Injective p) (a : ∀ i, p i ≠ 0) (b : ∀ i, P i ≠ 0)
    (v : V.det ≠ 0)
    (h : ∀ j i : ι, zerosAt p P (fun z => V z i) (m + shift j) (o i)) :
    ∑ i, o i ≤ rootMultiplicity (m:ℂ) (array p P).det := by
  let W : Matrix ι ι ℂ := .of fun z i => p z ^ m * V z i
  have w : W.det ≠ 0 := by
    rw [show W.det = _ from det_mul_column (fun z => p z ^ m) V]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun z _ => pow_ne_zero _ (a _)) v
  refine change _ (exact_degree e a b).1 w ?_
  intro j i k u
  refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) (h j i k u)
  simp only [array,of_apply,taylor_mul,taylor_C,coeff_C_mul,taylor_taylor,Nat.cast_add,
    W,pow_add]
  ring

theorem sum_orders (f : ℂ[X]) (s : Finset ℕ) :
    ∑ i ∈ s, rootMultiplicity (i:ℂ) f ≤ f.natDegree := by
  classical
  rw [← Finset.sum_image (f := fun z => rootMultiplicity z f)
    (Nat.cast_injective (R := ℂ)).injOn]
  let A := s.image (fun i : ℕ => (i:ℂ))
  let S := f.roots.toFinset
  have w : (∑ z ∈ S, f.roots.count z) = ∑ z ∈ A ∪ S, f.roots.count z := by
    refine Finset.sum_subset Finset.subset_union_right fun z _ h => ?_
    exact Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr h)
  simp_rw [← count_roots]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left (s₂ := S)) (by intros; omega)) ?_
  rw [← w,Multiset.toFinset_sum_count_eq]
  exact card_roots' _

theorem interval (e : Function.Injective p) (a : ∀ i, p i ≠ 0) (b : ∀ i, P i ≠ 0)
    (v : V.det ≠ 0) (h : ∀ m < M + Fintype.card ι, ∀ i, zerosAt p P (fun z => V z i) m (o i)) :
    M * (∑ i, o i) ≤ degreeSum P := by
  rw [← (exact_degree e a b).2,← smul_eq_mul,← Finset.card_range M,← Finset.sum_const]
  refine le_trans (Finset.sum_le_sum fun m u => at_one e a b v fun j => h _ ?_)
    (sum_orders _ _)
  exact Nat.add_lt_add (Finset.mem_range.mp u) (Fintype.equivFin ι j).isLt

end LogMatrix.Casoratian
end FeedbackProof
end
