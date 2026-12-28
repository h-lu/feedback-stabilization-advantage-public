module

public import FeedbackRates.Proofs.ExpApprox

/-!
# Clearing powers of radicals at a cost proportional to the exponent divided by the root order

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

theorem clear_one {q : ℚ} (p : 0 < n) (e : z^n = q) (h : m ≤ D*n) :
    IsIntegral ℤ ((q.den:A)^D * z^m) := by
  apply IsIntegral.of_pow p
  have w : (q.den : A) * q = (q.num : A) := by
    exact_mod_cast q.den_mul_eq_num
  rw [mul_pow,← pow_mul,pow_right_comm z,e]
  have eq : (q.den:A)^(D*n)*(q:A)^m = (q.den:A)^(D*n-m) * (q.num:A)^m := by
    rw [← w,mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel h]
  rw [eq]
  exact ((isIntegral_natCast _).pow _).mul ((isIntegral_intCast _).pow _)

theorem constant_power {q : ℚ} (p : 0 < n)
    (e : exp x = q) (b : (z:ℂ) = exp (x/n)) : z^n = q := by
  apply Subtype.ext
  rw [IntermediateField.coe_pow,b,← Complex.ofReal_pow,← Real.exp_nat_mul,
    mul_div_cancel₀ _ (by positivity),e]
  simp

theorem conjugate_size (p : 0 < n) (u : Kummer.pure n z) (g : G) :
    ‖included g z‖ = ‖(z:ℂ)‖ := by
  obtain ⟨q,a⟩ := u.2.2
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) p.ne').mp
  rw [← norm_pow,← norm_pow,← map_pow,← IntermediateField.coe_pow,a]
  simp

variable {τ : Type} [Fintype τ] {s : τ → ℝ} {f : τ → A}

def cost (s : τ → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∃ q : τ → ℚ, (∀ i, exp (s i) = q i) ∧
    log (∏ i, ((q i).den:ℝ)) ≤ C ∧ ∑ i, |s i| ≤ C

theorem cost_exists (u : ∀ i, rationalExp (s i)) : ∃ C, cost s C := by
  choose q h using u
  let m := log (∏ i, ((q i).den:ℝ))
  let b := ∑ i, |s i|
  exact ⟨max m b,le_max_of_le_right (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    q,h,le_max_left _ _,le_max_right _ _⟩

def radicalTable (f : τ → A) (a : ι → κ → τ → ℕ) : Matrix ι κ A :=
  Matrix.of fun i j => ∏ l, (f l) ^ a i j l

def pairing (n : ℕ) (s : τ → ℝ) (a : τ → ℕ) : ℝ :=
  ∑ l, (a l:ℝ) * (s l / n)

theorem pair_bound {a : τ → ℕ} (p : 0 < n) (c : cost s B) (w : ∀ l, a l ≤ D*n) :
    |pairing n s a| ≤ D*B := by
  obtain ⟨_,q,_,_,h⟩ := c
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg D))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have v : (a i : ℝ) ≤ D*(n:ℝ) := by exact_mod_cast w i
  rw [abs_mul,abs_div,Nat.abs_cast,Nat.abs_cast,mul_div_left_comm,mul_comm |s i|]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr v) (abs_nonneg _)

theorem table_norm {a : ι → κ → τ → ℕ} (p : 0 < n) (e : marked n s f)
    (g : G) (i : ι) (j : κ) : ‖conjugate (radicalTable f a) g i j‖ = exp (pairing n s (a i j)) := by
  rw [conjugate,Matrix.map_apply,radicalTable,Matrix.of_apply,map_prod,norm_prod,pairing,Real.exp_sum]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_pow,norm_pow,conjugate_size p (e l).1,(e l).2,Complex.norm_real,
    Real.norm_eq_abs,Real.abs_exp,Real.exp_nat_mul]

theorem paid {a : ι → κ → τ → ℕ} (p : 0 < n) (e : marked n s f)
    (c : cost s B) (w : ∀ i j l, a i j l ≤ D*n) :
    controlled (radicalTable f a) (D*B) := by
  refine ⟨?_,fun g i j => ?_⟩
  · obtain ⟨_,q,k,h,_⟩ := c
    let Q := ∏ l, (q l).den
    have lQ : 0 < Q := Finset.prod_pos fun _ _ => Rat.den_pos _
    have v : log (Q:ℝ) ≤ B := by simpa [Q] using h
    refine ⟨Q^D,pow_pos lQ _,?_,fun i j => ?_⟩
    · rw [Nat.cast_pow,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) ((Real.log_le_iff_le_exp
        (by positivity)).mp v) _
    simp only [radicalTable,Matrix.of_apply,Q,Nat.cast_pow,Nat.cast_prod,← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    exact IsIntegral.prod _ fun l _ => clear_one p (constant_power p (k l) (e l).2) (w i j l)
  rw [table_norm p e]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (pair_bound p c (w i j)))

end Estimate

end Kummer
end FeedbackProof
end
