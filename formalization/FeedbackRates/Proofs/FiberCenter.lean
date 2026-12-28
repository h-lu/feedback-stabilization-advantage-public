module

public import FeedbackRates.Proofs.FiberDetection

/-!
# Removing the common kernel and recovering the scalar variables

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

def ground : Data := fun n => kernel n (1:A)

theorem ground_seen (n : ℕ) (g : G) : coeff n g ground = kernel n (1:ℂ) := by
  rw [coeff,ground,algebraic,map_one]

theorem ground_ok : admissible ground := by
  have a : ∀ i : Unit, rationalExp ((fun _ => 0) i) := fun _ => ⟨1,by simp⟩
  have h : markedAll (ι:=Unit) (fun _ => 0) (fun _ _ => 1) := by
    intro n _ _
    exact ⟨⟨one_ne_zero,map_one _,1,by simp⟩,by simp⟩
  exact ⟨datum_priced a h (),fun n g f _ => (ground_seen n (g*f)).trans (ground_seen n g).symm⟩

def centered (i : ι) : Expr ι := .sub (.atom i) (.fixed ground)

def pencil (n : ℕ) (t : ι → ℝ) (h : ι → Fin n) (i : ι) :=
  kernel n (primitive n ^ (h i).val) + scalarMatrix n (t i) - kernel n (1:ℂ)

theorem centered_ready (i : ι) : (centered i).ready admissible := ⟨trivial,ground_ok⟩

theorem centered_at (n : ℕ) (g : G) (t : ι → ℝ) (h : ι → Fin n) (i : ι) :
    evaluate n g t h 0 (centered i) = pencil n t h i := by
  simp only [evaluate,centered,Expr.eval,ground_seen,values,reading,Hilbert.line,Pi.zero_apply,
    Int.cast_zero,mul_zero,add_zero,pencil]

theorem centered_zero (n : ℕ) [NeZero n] (g : G) (t : ι → ℝ) (s : ι → ℤ) (i : ι) :
    evaluate n g t 0 s (centered i) = scalarMatrix n (Hilbert.line (t i) (s i)) := by
  simp [evaluate,centered,Expr.eval,ground_seen,values,reading]

def quadExpr (q : Shape ι) : Expr ι :=
  .sub (.mul (centered q.a) (centered q.b)) (.mul (centered q.c) (centered q.d))

def quadMatrix (q : Shape ι) (n : ℕ) (t : ι → ℝ) (h : ι → Fin n) :=
  pencil n t h q.a * pencil n t h q.b - pencil n t h q.c * pencil n t h q.d

theorem quad_ready (q : Shape ι) : (quadExpr q).ready admissible :=
  ⟨⟨centered_ready _,centered_ready _⟩,⟨centered_ready _,centered_ready _⟩⟩

theorem quad_at (q : Shape ι) (n : ℕ) (g : G) (t : ι → ℝ) (h : ι → Fin n) :
    evaluate n g t h 0 (quadExpr q) = quadMatrix q n t h := by
  unfold quadMatrix
  simp only [← centered_at n g]
  rfl

def branch (t : ι → ℝ) (s : ι → ℤ) (i : ι) := Hilbert.line (t i) (s i)

theorem quad_zero (q : Shape ι) (n : ℕ) [NeZero n] (g : G) (t : ι → ℝ) (s : ι → ℤ) :
    evaluate n g t 0 s (quadExpr q) = scalarMatrix n (q.quad (branch t s)) := by
  change evaluate n g t 0 s (centered q.a) * evaluate n g t 0 s (centered q.b) -
    evaluate n g t 0 s (centered q.c) * evaluate n g t 0 s (centered q.d) = _
  simp only [centered_zero,scalarMatrix,Matrix.diagonal_mul_diagonal,Matrix.diagonal_sub]
  rfl

end Transfer
end Kummer
end FeedbackProof
end
