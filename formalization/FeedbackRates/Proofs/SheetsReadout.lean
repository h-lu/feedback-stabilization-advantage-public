module

public import FeedbackRates.Proofs.SheetsRoots

/-!
# Extracting every rational ratio class at once from an arbitrary relation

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

namespace Sheets
open LogMatrix.Patch
variable {ρ : Type} [Fintype ι] {b T U C L K : ℕ} {H B Y : ℝ}
variable {c : ι → ℤ} {w : ι → Cell} {t : Fin 4 → ℝ}

variable [Fintype ρ] {f : ρ → ℝ} {q : ρ → ℚ} {r : ρ → A}
variable {E : Fin 4 → ρ → ℕ} {v : ι → ρ → ℕ}
variable {u : ρ → ℕ}

theorem positive (h : marked b f r) (u : ρ → ℕ) :
    ∃ x : ℝ, 0 < x ∧ (↑(productAt r u:A):ℂ) = x := by
  refine ⟨∏ j, exp (f j / b) ^ u j,Finset.prod_pos fun _ _ => by positivity,?_⟩
  simp only [productAt,IntermediateField.coe_prod,IntermediateField.coe_pow,
    Complex.ofReal_prod,Complex.ofReal_pow,fun i => (h i).2]

theorem pure_product (h : marked b f r) (u : ρ → ℕ) : Kummer.pure b (productAt r u) :=
  Finset.prod_induction _ (Kummer.pure b) (fun _ _ => Kummer.pure.mul)
    (Kummer.pure.one b) fun i _ => (h i).1.pow _

theorem rational_product (k : 0 < b) (h : marked b f r) (y : ∀ i, exp (f i) = q i)
    (u : ρ → ℕ) : productAt r u ^ b = (↑(productAt q u:ℚ):A) := by
  rw [productAt,productAt,← Finset.prod_pow,Rat.cast_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [pow_right_comm,Estimate.constant_power k (y j) (h j).2,Rat.cast_pow]

theorem fixed_product {g : G} (h : g ∈ pins r) (u : ρ → ℕ) :
    g (productAt r u) = productAt r u := by
  rw [productAt,map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [map_pow,h i]

def test (q : ρ → ℚ) (b : ℕ) (u v : ρ → ℕ) : ℚ :=
  rootValue b (productAt q v / productAt q u)

theorem relative [Fintype (G ⧸ pins r)] (k : 0 < b) (h : marked b f r)
    (y : ∀ i, exp (f i) = q i) (u v : ρ → ℕ) :
    total (pins r) (productAt r v / productAt r u) =
      (Fintype.card (G ⧸ pins r):A) * test q b u v := by
  obtain ⟨x,p,hx⟩ := positive h v
  obtain ⟨z,a,hz⟩ := positive h u
  apply filter_total k (div_pos p a).le _
    _ ((pure_product h v).div (pure_product h u))
  · intro g hg
    rw [map_div₀,fixed_product hg,fixed_product hg]
  · rw [IntermediateField.coe_div,hx,hz,Complex.ofReal_div]
  · rw [div_pow,rational_product k h y,rational_product k h y,Rat.cast_div]

theorem filter_sum (k : 0 < b) (h : marked b f r)
    (y : ∀ i, exp (f i) = q i) (e : relation v r c) (u : ρ → ℕ) :
    ∑ i, c i * test q b u (v i) = 0 := by
  have : NeZero b := ⟨k.ne'⟩
  have := (pins_bound h).1
  let : Fintype (G ⧸ pins r) := Subgroup.fintypeQuotientOfFiniteIndex
  apply Rat.cast_injective (α:=A)
  rw [Rat.cast_zero,Rat.cast_sum]
  apply mul_left_cancel₀ (show (Fintype.card (G ⧸ pins r):A) ≠ 0 by exact_mod_cast
    Fintype.card_ne_zero)
  have a : total (pins r) ((∑ i, c i * productAt r (v i)) / productAt r u) = 0 := by
    rw [show (∑ i, c i * productAt r (v i)) = 0 from e,zero_div]
    simp [total]
  rw [Finset.sum_div] at a
  simp only [mul_div_assoc,total,map_sum,map_mul,map_intCast] at a
  rw [Finset.sum_comm] at a
  rw [mul_zero,Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) a
  rw [Rat.cast_mul,Rat.cast_intCast,mul_left_comm,← relative k h y,total,Finset.mul_sum]

end Sheets
end Kummer
end FeedbackProof
end
