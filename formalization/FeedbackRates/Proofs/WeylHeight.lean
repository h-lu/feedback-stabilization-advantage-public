module

public import FeedbackRates.Proofs.WeylDenominator

/-!
# Uniform height bounds independent of the translated labels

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

namespace Weyl
variable {a b s : A} {g : G} {c : Fin n} {h : ι → Fin n}

variable {H J : ι → ℕ} {L : ℕ} {q : Shape ι}

theorem bounded_powers (p : 0 < n) (l : marked n t r) (g : G)
    (i : ι) (b : k ≤ n) : ‖included g (r i)^k‖ ≤ exp |t i| := by
  obtain ⟨a,h⟩ := translate_exists p (l i).1 g
  rw [h,(l i).2,norm_pow,norm_mul,norm_pow,(is_primitive p).norm'_eq_one p.ne',
    one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp,
    ← Real.exp_nat_mul,Real.exp_le_exp,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (n:ℝ)),
    mul_comm |t i|]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast b) (abs_nonneg _))

theorem bounded_inverse (p : 0 < n) (l : marked n t r) (g : G)
    (i : ι) (b : k ≤ n) : ‖(included g (r i))⁻¹^k‖ ≤ exp |t i| := by
  simpa only [Pi.inv_apply,map_inv₀,Pi.neg_apply,abs_neg] using
    bounded_powers p (inv_marked l) g i b

theorem bounded_correction (p : 0 < n) (a : (z:ℂ) = primitive n)
    (l : marked n t r) (g : G) (i j : ι) (f : k ≤ n) (h : d ≤ n) :
    ‖included g (correction z (r i) (r j) k d)‖ ≤ exp |t i| * exp |t j| := by
  obtain ⟨c,b,_⟩ := label_exists p a g
  simp only [correction,map_inv₀,map_pow,map_mul,mul_inv,inv_inv,← inv_pow,norm_mul,
    b,norm_pow,(is_primitive p).norm'_eq_one p.ne',one_pow,one_mul]
  rw [← norm_pow,← norm_pow]
  exact mul_le_mul (bounded_inverse p l g i h) (bounded_inverse p l g j f) (norm_nonneg _)
    (Real.exp_pos _).le

theorem probe_size (p : 0 < n) (a : (z:ℂ) = primitive n) (l : marked n t r)
    (b : ∀ i, exp |t i| ≤ n) (g : G) (i j : ι) (f : k ≤ n) (h : d ≤ n) :
    limitOn (conjugate (probe n z (r i) (r j) k d) g) ((n:ℝ)^9) := by
  have e : limitOn (power n (included g (r j))) n :=
    limitOn.diag fun m => (bounded_powers p l g j m.isLt.le).trans (b _)
  have u : limitOn (power n (included g (r j))⁻¹) n :=
    limitOn.diag fun m => (bounded_inverse p l g j m.isLt.le).trans (b _)
  have w : limitOn (conjugate (cyclic n z (r i)⁻¹) g) (exp |t i|) := inverse_bound p a l g i
  obtain ⟨_,_,y⟩ := labels p a l g
  have x : limitOn (conjugate (cyclic n z (r i)) g) (exp |t i|) := y.bound p l i
  have d' := (((w.mono (b i)).mul e (by positivity)).mul (x.mono (b i))
    (by positivity)).mul u (by positivity)
  rw [← commute_map] at d'
  have j' := (bounded_correction p a l g i j f h).trans
    (mul_le_mul (b _) (b _) (Real.exp_pos _).le (by positivity))
  intro s t
  rw [probe,conjugate,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul,norm_mul]
  exact (mul_le_mul j' (d' s t) (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Weyl

end Clock

end Kummer
end FeedbackProof
end
