module

public import FeedbackRates.Proofs.PatchPigeon

/-!
# An integral relation simultaneous over every rational point of bounded cost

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

def relation (w : ι → Cell) (K : ℕ) (H : ℝ) (c : ι → ℝ) : Prop :=
  c ≠ 0 ∧ (∀ i, Zval (c i)) ∧ (∀ i, |c i| ≤ exp H) ∧ moments w c K

theorem relation.choose {L : ℕ} {D : ℝ} (b : ∀ i, box T (w i)) (h : 1 ≤ H)
    (num : (Fintype.card ι:ℝ) ≤ exp H) (dp : 0 ≤ D) (hk : D*K ≤ L*H)
    (l : 1 ≤ (L:ℝ)) (width : T*(1+(K:ℝ))^2 ≤ exp D)
    (cards : 24*K^3*L < Fintype.card ι) : ∃ c, relation w K H c := by
  let A (j : Fin K × Fin K × Fin K) (i : ι) :=
    linear (w i) j.2.1.val j.2.2.val ^ j.1.val
  have a (j i) : Zval (A j i) := by
    unfold A linear
    repeat' first | apply Zval.add | apply Zval.pow | apply Zval.mul | apply Zval.nat
  have y (j i) : |A j i| ≤ exp (L*H) := by
    unfold A
    rw [abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _)
      ((sample_size (b i) _ _).trans width) j.1.val).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_comm]
    exact (mul_le_mul_of_nonneg_left (show (j.1.val:ℝ) ≤ K by exact_mod_cast j.1.isLt.le) dp).trans hk
  obtain ⟨c,n,z,u,p⟩ := pigeon_exact h num l (by
    simpa [Fintype.card_prod,show K^3 = K*(K*K) by ring] using cards) A a y
  exact ⟨c,n,z,u,fun j x y => p (j,x,y)⟩

theorem relation.vanish {σ : ℝ} (r : relation w K H c)
    (b : ∀ i, box T (w i)) (num : (Fintype.card ι:ℝ) ≤ exp H)
    (f : cost B t) (y : cone t) (u : t 0 ≠ 0)
    (s : 0 ≤ σ) (j : 2*H + (1+exp σ)*(T*B) < σ*K) : atExp w c t = 0 :=
  r.2.2.2.exact y u num r.2.2.1 r.2.1 b f s j

theorem universal {L : ℕ} {D : ℝ} (b : ∀ i, box T (w i)) (h : 1 ≤ H)
    (num : (Fintype.card ι:ℝ) ≤ exp H) (dp : 0 ≤ D) (hk : D*K ≤ L*H)
    (l : 1 ≤ (L:ℝ)) (width : T*(1+(K:ℝ))^2 ≤ exp D)
    (cards : 24*K^3*L < Fintype.card ι) :
    ∃ c, relation w K H c ∧ ∀ ⦃t : Fin 4 → ℝ⦄ ⦃B σ : ℝ⦄, cost B t → cone t → t 0 ≠ 0 →
      0 ≤ σ → 2*H + (1+exp σ)*(T*B) < σ*K → atExp w c t = 0 := by
  obtain ⟨c,r⟩ := relation.choose b h num dp hk l width cards
  exact ⟨c,r,fun _ _ _ => r.vanish b num⟩

end LogMatrix.Patch
end FeedbackProof
end
