module

public import FeedbackRates.Proofs.ClockEntry

/-!
# Counting boundary rows and discarding exceptional entries at their exact rank cost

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

theorem rank_sum [Fintype ι] [Fintype κ] (M N : Matrix ι κ ℂ) :
    (M+N).rank ≤ M.rank + N.rank := by
  obtain ⟨a,b,h⟩ := factors M
  obtain ⟨c,d,g⟩ := factors N
  refine le_trans (sum_rank (τ:=Fin M.rank ⊕ Fin N.rank)
    (fun i => Sum.elim (a i) (c i)) (Sum.elim b d) ?_) (by simp)
  intro i j
  rw [Matrix.add_apply,h,g,Fintype.sum_sum_type]
  rfl

theorem rows_rank [Fintype ι] [Fintype κ] {M : Matrix ι κ ℂ} {s : Finset ι}
    (h : ∀ i ∉ s, ∀ j, M i j = 0) : M.rank ≤ s.card := by
  classical
  let d : ι → ℂ := fun i => if i ∈ s then 1 else 0
  have e : diagonal d * M = M := by
    ext i j
    rw [Matrix.diagonal_mul]
    by_cases a : i ∈ s
    · simp [d,a]
    simp [d,a,h _ a]
  refine le_trans (e ▸ rank_mul_le_left (diagonal d) M) ?_
  rw [rank_diagonal,Fintype.card_subtype]
  exact Finset.card_le_card fun i a => of_not_not
    fun b => (Finset.mem_filter.mp a).2 (ite_eq_right b)

def boundary (n : ℕ) (δ : ℝ) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin n => (i.val:ℝ) < δ*n) ∪
    (Finset.univ.filter fun i : Fin n => (i.rev.val:ℝ) < δ*n)

theorem count (n : ℕ) (δ : ℝ) : (boundary n δ).card ≤ 2*⌈δ*n⌉₊ := by
  rw [two_mul]
  have h (f : Fin n → Fin n) (k : Function.Injective f) :
      (Finset.univ.filter fun i => ((f i).val:ℝ) < δ*n).card ≤ ⌈δ*n⌉₊ := by
    rw [← Finset.card_range ⌈δ*n⌉₊]
    refine Finset.card_le_card_of_injOn (fun i => (f i).val) ?_
      (fun _ _ _ _ e => k (Fin.ext e))
    intro i m
    exact Finset.mem_range.mpr (Nat.lt_ceil.mpr (Finset.mem_filter.mp m).2)
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (h id Function.injective_id)
    (h Fin.rev Fin.rev_injective))

theorem gap {i : Fin n} (j : Fin n) (h : i ∉ boundary n δ) :
    |(j.val:ℝ) - i.val| ≤ (1-δ)*n := by
  simp only [boundary,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
    not_or,not_lt] at h
  have a : (j.val:ℝ) ≤ n := by exact_mod_cast j.isLt.le
  have b : (i.val:ℝ) + i.rev.val ≤ n := by
    exact_mod_cast (show i.val + i.rev.val ≤ n by rw [Fin.val_rev]; omega)
  rw [abs_le]
  constructor <;> linarith [h.1,h.2,Nat.cast_nonneg (α:=ℝ) j.val]

def radius (δ : ℝ) := (1-δ/2)*‖theta‖

theorem radius_bounds (a : 0 < δ) (b : δ ≤ 1) :
    0 < radius δ ∧ radius δ < ‖theta‖ := by
  have h := norm_pos_iff.mpr theta_ne
  unfold radius
  exact ⟨mul_pos (by linarith) h,mul_lt_of_lt_one_left h (by linarith)⟩

theorem inside (p : 0 < n) (a : |x| ≤ δ/2*‖theta‖*n)
    {i : Fin n} (j : Fin n) (b : i ∉ boundary n δ) :
    ‖angle x i j‖ ≤ radius δ := by
  rw [angle,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    ← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  apply (add_le_add a (mul_le_mul_of_nonneg_left (gap j b) (norm_nonneg _))).trans
  exact le_of_eq (by unfold radius; ring)

end Clock

end Kummer
end FeedbackProof
end
