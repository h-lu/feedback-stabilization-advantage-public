module

public import FeedbackRates.Proofs.JetBounds

/-!
# Integer boxes and common denominators for products of rational exponentials

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
open Real (exp log)
variable {ι κ : Type} {n m r N L D : ℕ} {x y a b H B : ℝ}

variable {t : ι → ℝ} {u : κ → ℝ}

def rationalExp (x : ℝ) := ∃ q : ℚ, exp x = q

theorem rational_height (e : rationalExp x) :
    ∃ d : ℝ, 0 < d ∧ ∀ {m n : ℕ}, n ≤ m → Zval (d^m*exp (n*x)) := by
  obtain ⟨q,k⟩ := e
  have p : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  refine ⟨q.den,p,fun {m n} h => ?_⟩
  rw [Real.exp_nat_mul,k,Rat.cast_def,← Nat.sub_add_cancel (show n ≤ m from h),pow_add,mul_assoc,
    div_pow,mul_div_cancel₀ _ (by positivity)]
  exact ((Zval.nat _).pow _).mul ((Zval.cast _).pow _)

theorem whole_prod {f : ι → ℝ} {s : Finset ι} (h : ∀ i ∈ s, Zval (f i)) :
    Zval (∏ i ∈ s, f i) :=
  Finset.prod_induction f Zval (fun _ _ => Zval.mul) Zval.one h

variable [Fintype ι] [Fintype κ]

def form (t : ι → ℝ) (i : ι → Fin N) := ∑ a, (i a:ℝ) * t a

theorem distinct (h : LinearIndependent ℚ t) (N : ℕ) :
    Function.Injective (form (N := N) t) := by
  intro v w e
  have k : ∑ i, ((v i:ℚ) - w i) • t i = 0 := by
    simpa only [Rat.smul_def,Rat.cast_sub,Rat.cast_natCast,sub_mul,Finset.sum_sub_distrib,
      form,sub_eq_zero] using (show form t v - form t w = 0 from sub_eq_zero.mpr e)
  ext i
  exact_mod_cast sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp h) _ k i)

def mass (t : ι → ℝ) := (∑ i, |t i|) + 1

theorem mass_pos (t : ι → ℝ) : 0 < mass t := by unfold mass; positivity

theorem radius (i : ι → Fin N) (t : ι → ℝ) : |form t i| ≤ mass t * N := by
  rw [form,mass,mul_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg N)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_mul,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (i a).isLt.le) (abs_nonneg _)

theorem funded (a : ∀ i j, rationalExp (t i*u j)) :
    ∃ d : ℝ, 0 < d ∧ ∀ {N L : ℕ} (i : ι → Fin N) (j : κ → Fin L),
      Zval (d^(N*L) * exp (form t i * form u j)) := by
  choose d p e using fun i j => rational_height (a i j)
  refine ⟨∏ k, ∏ l, d k l,Finset.prod_pos fun k _ => Finset.prod_pos fun l _ => p k l,?_⟩
  intro N L i j
  have q : form t i * form u j =
      ∑ k, ∑ l, (((i k).val*(j l).val:ℕ):ℝ) * (t k*u l) := by
    rw [form,form,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by push_cast; ring
  rw [q,Real.exp_sum,← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply whole_prod
  intro k _
  rw [Real.exp_sum,← Finset.prod_pow,← Finset.prod_mul_distrib]
  exact whole_prod fun l _ => e k l (Nat.mul_le_mul (i k).isLt.le (j l).isLt.le)

end LogMatrix
end FeedbackProof
end
