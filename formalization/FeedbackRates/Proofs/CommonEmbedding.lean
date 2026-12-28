module

public import FeedbackRates.Proofs.PacketMinors

/-!
# One embedding controls a family of unrelated matrix sizes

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

namespace Estimate

variable {H L : Subgroup G} {B K Y δ : ℝ}

variable {τ : Type} [Fintype τ]

theorem weighted [H.FiniteIndex] (a : G ⧸ H)
    {v : τ → A} {r : τ → ℕ} (s : ∀ i, 0 < r i)
    (h : ∀ i, IsIntegral ℤ (v i)) (u : ∀ i, v i ≠ 0)
    (large : ∀ i, ∀ g : G, ‖included g (v i)‖ ≤ exp (r i * B))
    (bound : H.index * (Fintype.card τ * B) < K) :
    ∃ g : G, (g : G ⧸ H) = a ∧ ∀ i, exp (r i * (B-K)) < ‖included g (v i)‖ := by
  classical
  let D := ∏ i, r i
  let w := fun i => ∏ j ∈ Finset.univ.erase i, r j
  have e (i) : w i * r i = D := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have p : 0 < D := Finset.prod_pos (fun i _ => s i)
  have f (i) (x : ℝ) : exp (D*x) = exp (r i*x) ^ w i := by
    rw [← Real.exp_nat_mul,← mul_assoc,← Nat.cast_mul,e]
  obtain ⟨g,l,t⟩ := simultaneous a (fun i => (h i).pow (w i))
    (fun i => pow_ne_zero _ (u i)) (B:=(D:ℝ)*B) (K:=(D:ℝ)*K)
    (fun i g => by
      rw [map_pow,norm_pow,f i]
      exact pow_le_pow_left₀ (norm_nonneg _) (large i g) _)
    (by rw [show (H.index:ℝ)*(Fintype.card τ*(D*B)) = D*(H.index*(Fintype.card τ*B))
        by ring]
        exact mul_lt_mul_of_pos_left bound (by exact_mod_cast p))
  refine ⟨g,l,fun i => ?_⟩
  have v := t i
  rw [← mul_sub,f i,map_pow,norm_pow] at v
  exact lt_of_not_ge fun j => v.not_ge (pow_le_pow_left₀ (norm_nonneg _) j _)

open Matrix

theorem expense_le {n : ℕ} {x : ℝ} (h : B + log (2*((n:ℝ)+1)) ≤ x) :
    expense n B ≤ n*x := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem common [H.FiniteIndex] (a : G ⧸ H)
    {I J : τ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    {Z : (i : τ) → Matrix (I i) (J i) A}
    (e : ∀ k i j, IsIntegral ℤ (Z k i j))
    (large : ∀ k g i j, ‖conjugate (Z k) g i j‖ ≤ exp B)
    (p : 0 ≤ K) (b : 0 ≤ Y)
    (sz : ∀ i, B + log (2*(((Z i).rank:ℝ)+1)) ≤ Y)
    (bound : H.index * (Fintype.card τ * Y) < δ*K) :
    ∃ g : G, (g : G ⧸ H) = a ∧ ∀ i n,
      approximates (conjugate (Z i) g) B K n → (1-δ)*((Z i).rank:ℝ) ≤ n := by
  classical
  choose r c h using fun i => full_minor (Z i)
  let R := fun i => max (Z i).rank 1
  let M := fun i => (Z i).submatrix (r i) (c i)
  have l : ∀ i g, ‖included g (M i).det‖ ≤ exp (R i * Y) := by
    intro i g
    rw [at_det]
    refine (det_coarse (B:=B) (fun _ _ => large i g _ _)).trans (Real.exp_le_exp.mpr ?_)
    rw [Fintype.card_fin]
    exact (expense_le (sz i)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) b)
  obtain ⟨g,l,t⟩ := weighted a (r:=R) (fun i => lt_of_lt_of_le Nat.one_pos (le_max_right _ _))
    (fun i => integral_det (Z:=M i) (fun _ _ => e i _ _)) h l bound
  refine ⟨g,l,fun i n h => ?_⟩
  have d : 0 < δ := pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) bound) p
  by_contra! u
  have w : n < (Z i).rank := by
    have : (n:ℝ) < (Z i).rank := u.trans_le (by nlinarith [Nat.cast_nonneg (α:=ℝ) (Z i).rank])
    exact_mod_cast this
  have o := t i
  have r' : R i = (Z i).rank := max_eq_left (by omega)
  rw [r',at_det] at o
  apply o.not_ge
  have q : defect (atPlace (M i) g) B K ((Z i).rank-n) :=
    minor_defect (r i) (c i) h (by omega)
  refine (q.det_bound p).trans (Real.exp_le_exp.mpr ?_)
  rw [Fintype.card_fin,Nat.cast_sub w.le]
  linarith [expense_le (sz i),mul_le_mul_of_nonneg_right u.le p]

end Estimate

end Kummer
end FeedbackProof
end
