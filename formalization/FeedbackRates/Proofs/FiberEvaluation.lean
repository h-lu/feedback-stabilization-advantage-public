module

public import FeedbackRates.Proofs.FiberShifts

/-!
# Pointwise evaluation of matrix expressions with cyclotomic coefficients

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

namespace Transfer
open Matrix Estimate Clock
variable {Ω : Type} {B Y K δ ε : ℝ}

open Hilbert
variable {t : ι → ℝ} {R : ℕ → ι → A} {z u : ℂ}

variable {W : ℕ → ℝ} {s : ι → ℤ}

/-- Right multiplication by an automorphism fixing μₙ leaves every coefficient
unchanged. No invariance of the order of the roots under other embeddings is needed. -/
def admissible (Z : Data) := priced Z ∧ ∀ n g f, cycl n f →
  conjugate (Z n) (g*f) = conjugate (Z n) g

def coeff (n : ℕ) (g : G) (Z : Data) := conjugate (Z n) g

def values (n : ℕ) (t : ι → ℝ) (h : ι → Fin n) (s : ι → ℤ) (i : ι) :=
  reading n (primitive n ^ (h i).val) (Hilbert.line (t i) (s i))

def evaluate (n : ℕ) (g : G) (t : ι → ℝ) (h : ι → Fin n) (s : ι → ℤ) (P : Expr ι) :=
  P.eval (coeff n g) (values n t h s)

theorem Expr.at_place {X : ι → Family Ω} {C : Data → Family Ω} {Q : Data → Prop}
    {Y : ι → Sq ℂ n} {D : Data → Sq ℂ n} {ω : Ω} (P : Expr ι) (v : P.ready Q)
    (a : ∀ i, X i n ω = Y i) (b : ∀ Z, Q Z → C Z n ω = D Z) :
    P.eval C X n ω = P.eval D Y := by
  induction P with
  | atom i => exact a i
  | fixed Z => exact b Z v
  | add P S p q => exact congrArg₂ (· + ·) (p v.1) (q v.2)
  | sub P S p q => exact congrArg₂ (· - ·) (p v.1) (q v.2)
  | mul P S p q => exact congrArg₂ (· * ·) (p v.1) (q v.2)

variable {g f : G} {h : ι → Fin n} {P : Expr ι}

theorem usual_at (v : markedAll t R) (p : 0 < n) (d : P.ready admissible)
    (l : cycl n f) (y : Sieve.tag (R n) (g*f) h) :
    P.eval (observed ordinary) (usual R t) n (g*f) = evaluate n g t h 0 P := by
  apply Expr.at_place P d _ (fun Z b => b.2 n g f l)
  intro i
  simp only [usual,values,angle_tag v p y,Pi.zero_apply,Hilbert.line,
    Int.cast_zero,mul_zero,add_zero]

theorem rotated_at (v : markedAll t R) (p : 0 < n) (d : P.ready admissible)
    (l : cycl n f) {j : ι → Fin n} (y : Sieve.tag (R n) (g*f) j)
    (b : fits W n s) (e : ∀ i, primitive n ^ (j i).val / jump n (s i) = primitive n ^ (h i).val) :
    P.eval (observed first) (rotated W R t) n (g*f,s) = evaluate n g t h s P := by
  apply Expr.at_place P d _ (fun Z b => b.2 n g f l)
  intro i
  simp only [rotated,values,angle_tag v p y,clamp_eq b,e]

end Transfer
end Kummer
end FeedbackProof
end
