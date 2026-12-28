module

public import FeedbackRates.Proofs.FacingHeight

/-!
# Summing unequal precision bounds over disjoint cyclotomic classes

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

variable {H : Subgroup G} {κ : Type} [Fintype κ] {v : κ → G} {L : κ → ℝ}

theorem collect [H.FiniteIndex] (h : IsIntegral ℤ w) (u : w ≠ 0)
    (a : ∀ g : G, ‖included g w‖ ≤ exp B)
    (i : Function.Injective fun j => (v j : G ⧸ H))
    (k : ∀ j, ∀ g : G, (g : G ⧸ H) = (v j : G ⧸ H) →
      ‖included g w‖ ≤ exp (B - L j)) :
    ∑ j, L j ≤ H.index * B := by
  classical
  let : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  let f (x : G ⧸ H) := ∑ j, if (v j : G ⧸ H) = x then L j else 0
  have e : ∀ g : G, log ‖included g w‖ ≤ B - f g := by
    intro g
    apply (Real.log_le_iff_le_exp (norm_pos_iff.mpr ((map_ne_zero_iff (included g)
      (included g).injective).mpr u))).mpr
    by_cases h : ∃ j, (v j : G ⧸ H) = (g : G ⧸ H)
    · obtain ⟨j,h⟩ := h
      have t : f g = L j := by
        unfold f
        rw [← h,Finset.sum_eq_single j]
        · simp
        · intro b _ l
          exact ite_eq_right fun y => l (i y)
        · simp
      rw [t]
      exact k j g h.symm
    have t : f g = 0 := Finset.sum_eq_zero fun j _ => ite_eq_right fun y => h ⟨j,y⟩
    rw [t,sub_zero]
    exact a g
  have y : ∑ x, f x = ∑ j, L j := by
    unfold f
    rw [Finset.sum_comm]
    simp
  have d := Estimate.all_packets h u (H:=H) (fun x => B - f x) e
  rw [Finset.sum_sub_distrib,y,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,sub_nonneg] at d
  rwa [Subgroup.index_eq_card,Nat.card_eq_fintype_card]

theorem charge [H.FiniteIndex] (p : 0 < m) (b : 0 ≤ B) (e : 0 ≤ ε) (c : controlled Z B)
    (i : Function.Injective fun j => (v j : G ⧸ H)) (k : ∀ j, 0 ≤ L j)
    (s : ∀ j, ∀ g : G, (g : G ⧸ H) = (v j : G ⧸ H) →
      loses (L j) ε Z g ∨ loses (L j) ε Z (g*τ)) :
    ε * ∑ j, L j ≤ H.index * (2 * tariff B m) := by
  obtain ⟨w,h,u,a,t⟩ := minor b e c
  have l : IsIntegral ℤ (w * τ w) := h.mul (h.map τ)
  have n : w * τ w ≠ 0 := mul_ne_zero u ((map_ne_zero_iff τ τ.injective).mpr u)
  have f (g : G) : ‖included g (w * τ w)‖ =
      ‖included g w‖ * ‖included (g*τ) w‖ := by rw [map_mul,norm_mul]; rfl
  have g₀ (g : G) : ‖included g (w * τ w)‖ ≤ exp (m*tariff B m + m*tariff B m) := by
    rw [f,Real.exp_add]
    exact mul_le_mul (a g) (a _) (norm_nonneg _) (Real.exp_pos _).le
  have y := collect (L:=fun j => ε*m*L j) l n g₀ i (fun j g h' => ?_)
  · rw [← Finset.mul_sum] at y
    apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ) by positivity)
    linarith only [y]
  rw [f]
  rcases s j g h' with q|q
  · rw [← sub_add_eq_add_sub,Real.exp_add]
    exact mul_le_mul (t _ _ (k _) q) (a _) (norm_nonneg _) (Real.exp_pos _).le
  · rw [add_sub_assoc,Real.exp_add]
    exact mul_le_mul (a _) (t _ _ (k _) q) (norm_nonneg _) (Real.exp_pos _).le

end Facing
end Kummer
end FeedbackProof
end
