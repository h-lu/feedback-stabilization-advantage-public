module

public import FeedbackRates.Proofs.SieveParts

/-!
# Expanding the translated quadratic product in four univariate factors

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

namespace Sieve
open Polynomial
variable {a b L p : ℕ} {ι : Type} [Fintype ι] {α β : ℂ}

variable {S : Set (Fin N)} {M U W : Matrix (Fin N) (Fin N) ℂ}
  {ε η : ℝ} {g : G} {c : Fin N} {h : ι → Fin N}
variable {r : ι → A} {t : ι → ℝ} {l : ι → Fin b} {q : Shape ι}

structure Piece where
  left : ℤ[X]
  right : ℤ[X]
  low : ℤ[X]
  high : ℤ[X]

def Piece.unit : Piece := ⟨1,1,1,1⟩

def Piece.mul (p f : Piece) : Piece :=
  ⟨p.left * f.left,p.right * f.right,p.low * f.low,p.high * f.high⟩

def value (q : Shape ι) (p : Piece) (x : ι → ℂ) :=
  (lift p.left).eval (x q.a) * (lift p.right).eval (x q.b) *
    ((lift p.low).eval (x q.c) * (lift p.high).eval (x q.d))

omit [Fintype ι] in
theorem value_mul (q : Shape ι) (p f : Piece) (x : ι → ℂ) :
    value q (p.mul f) x = value q p x * value q f x := by
  simp only [value,Piece.mul,lift,Polynomial.map_mul,eval_mul]
  ring

def splitForm (q : Shape ι) (f : (ι → ℂ) → ℂ) :=
  ∃ (τ : Type) (_ : Fintype τ) (P : τ → Piece), ∀ x : ι → ℂ, f x = ∑ i, value q (P i) x

omit [Fintype ι] in
theorem splitForm.one (q : Shape ι) : splitForm q (fun _ => 1) := by
  refine ⟨Unit,inferInstance,fun _ => Piece.unit,fun x => ?_⟩
  simp [value,Piece.unit,lift]

omit [Fintype ι] in
theorem splitForm.mul {f g : (ι → ℂ) → ℂ} (a : splitForm q f) (b : splitForm q g) :
    splitForm q (fun x => f x * g x) := by
  obtain ⟨τ,e,P,k⟩ := a
  obtain ⟨σ,h,Q,j⟩ := b
  refine ⟨τ × σ,inferInstance,fun i => (P i.1).mul (Q i.2),fun x => ?_⟩
  simp only [k,j,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum,value_mul]
  exact Finset.sum_comm

def translatedForm (q : Shape ι) (s : ι → ℤ) (x : ι → ℂ) :=
  q.quad (fun i => x i - (s i:ℂ))

omit [Fintype ι] in
theorem splitForm.quad (q : Shape ι) (s : ι → ℤ) : splitForm q (translatedForm q s) := by
  let P : Piece := ⟨X-C (s q.a),X-C (s q.b),1,1⟩
  let Q : Piece := ⟨-1,1,X-C (s q.c),X-C (s q.d)⟩
  refine ⟨Bool,inferInstance,fun j => if j then P else Q,fun x => ?_⟩
  simp [translatedForm,Shape.quad,P,Q,value,lift,sub_eq_add_neg]

omit [Fintype ι] in
theorem splitForm.product (q : Shape ι) (F : Finset (ι → ℤ)) :
    splitForm q (fun x => ∏ s ∈ F, translatedForm q s x) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using splitForm.one q
  | @insert y S h ih =>
    simp only [Finset.prod_insert h]
    exact (splitForm.quad q y).mul ih

end Sieve
end Clock

end Kummer
end FeedbackProof
end
