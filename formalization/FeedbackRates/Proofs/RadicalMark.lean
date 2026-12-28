module

public import FeedbackRates.Proofs.KummerPairing

/-!
# The positive marking and its logarithmic coordinates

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

theorem radical (p : 0 < n) (u : rationalExp x) :
    ∃ z : A, pure n z ∧ (z:ℂ) = exp (x/n) := by
  obtain ⟨q,e⟩ := u
  have k : ((exp (x/n):ℂ))^n = (q:ℂ) := by
    rw [← Complex.ofReal_pow,← Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity),e,
      Complex.ofReal_ratCast]
  have a : IsIntegral ℚ (exp (x/n):ℂ) :=
    IsIntegral.of_pow p (by rw [k]; exact isAlgebraic_iff_isIntegral.mp (isAlgebraic_ratCast ℚ q))
  let z : A := ⟨_,mem_algebraicClosure_iff.mpr a.isAlgebraic⟩
  refine ⟨z,⟨?_,star_real (x:=exp (x/n)) rfl,q,?_⟩,rfl⟩
  · intro v
    have g : (exp (x/n):ℂ) = 0 := congrArg (fun t : A => (t:ℂ)) v
    exact (Real.exp_pos _).ne' (Complex.ofReal_eq_zero.mp g)
  apply Subtype.ext
  simpa [z] using k

def marked (n : ℕ) (t : ι → ℝ) (r : ι → A) :=
  ∀ i, pure n (r i) ∧ (r i:ℂ) = exp (t i/n)

theorem marking (p : 0 < n) (u : ∀ i, rationalExp (t i)) : ∃ r, marked n t r := by
  choose f a b using fun i => radical p (u i)
  exact ⟨f,fun i => ⟨a i,b i⟩⟩

variable [Fintype ι]

theorem mono_real (d : marked n t r) (u : ι → Fin n) :
    (mono r u:ℂ) = exp (form t u / n) := by
  rw [form,Finset.sum_div,Real.exp_sum,Complex.ofReal_prod,mono]
  simp only [IntermediateField.coe_prod,IntermediateField.coe_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(d i).2,← Complex.ofReal_pow,← Real.exp_nat_mul,mul_div_assoc]

def change (t : ι → ℝ) (u v : ι → Fin n) : ℝ := 2*((form t u - form t v)/n)

theorem collision_real (p : 0 < n) (d : marked n t r) {u v : ι → Fin n}
    (c : character r u = character r v) : rationalExp (change t u v) := by
  obtain ⟨q,e⟩ := collision p (fun i => (d i).1) c
  have f := congrArg (fun a : A => (a:ℂ)) e
  simp [mono_real d] at f
  refine ⟨q,Complex.ofReal_injective ?_⟩
  rw [change,two_mul,Real.exp_add,← sq,sub_div,Real.exp_sub,Complex.ofReal_pow,
    Complex.ofReal_div,Complex.ofReal_ratCast]
  simpa using f

end Kummer
end FeedbackProof
end
