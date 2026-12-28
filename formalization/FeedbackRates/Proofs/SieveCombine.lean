module

public import FeedbackRates.Proofs.SieveFibers

/-!
# Combining polynomial readouts without counting their monomials in the rank bound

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

variable {S : Set (Fin n)} {M U W : Matrix (Fin n) (Fin n) ℂ}
  {ε η : ℝ} {c : Fin n → ℂ}

/-- All rows approximate the scalar action modulo the same moment conditions. -/
def acts (c : Fin n → ℂ) (L : ℕ) (S : Set (Fin n)) (M : Matrix (Fin n) (Fin n) ℂ)
    (α : ℂ) (ε : ℝ) := compress c L S (M - α • (1 : Matrix (Fin n) (Fin n) ℂ)) ε

theorem acts.mono (h : acts c L S M α ε) (d : L ≤ k) (p : ε ≤ η) :
    acts c k S M α η := compress.mono h d Subset.rfl p

theorem acts.mul (h : acts c L S M α ε) (f : acts c L S U β η) (v : limitOn M R) :
    acts c L S (M*U) (α*β) (n*(R*η)+‖β‖*ε) := by
  have k := (compress.left f v).add (compress.smul h β)
  rw [mul_sub,Matrix.mul_smul,Matrix.mul_one,smul_sub,smul_smul,mul_comm β,
    sub_add_sub_cancel] at k
  exact k

theorem acts.sum {f : ι → Matrix (Fin n) (Fin n) ℂ} {a : ι → ℂ} {e : ι → ℝ}
    (h : ∀ i, acts c L S (f i) (a i) (e i)) :
    acts c L S (∑ i, f i) (∑ i, a i) (∑ i, e i) := by
  rw [acts,Finset.sum_smul,← Finset.sum_sub_distrib]
  exact compress.sum h

theorem acts.smul (h : acts c L S M α ε) (x : ℂ) :
    acts c L S (x • M) (x*α) (‖x‖*ε) := by
  rw [acts,← smul_smul,← smul_sub]
  exact compress.smul h _

/-- Restrict the error in an arbitrary matrix to a partition of the columns.
Bad columns are charged only once. -/
theorem collect (s : Finset (Fin n)) (r : Fin n → ι)
    (p : 0 ≤ ε)
    (h : ∀ i, compress c L {j | j ∉ s ∧ r j = i} M ε) :
    small M (Fintype.card ι * (L+1) + s.card) (Fintype.card ι * ε) := by
  classical
  let D (a : ι) (j : Fin n) : ℂ := if j ∉ s ∧ r j = a then 1 else 0
  let A (a : ι) := M * diagonal (D a)
  have t (a : ι) : small (A a) (L+1) ε :=
    (h a).restrict p (fun _ v => ite_eq_left v) (fun _ v => ite_eq_right v)
  have u (f : Finset ι) : small (∑ i ∈ f, A i) (f.card*(L+1)) (f.card*ε) := by
    induction f using Finset.induction_on with
    | empty => simp only [Finset.sum_empty,Finset.card_empty,zero_mul,Nat.cast_zero]
               exact ⟨0,by simp,by simp⟩
    | @insert a f v ih =>
      rw [Finset.sum_insert v,Finset.card_insert_of_notMem v,Nat.cast_add,Nat.cast_one,
        add_mul,add_mul,one_mul,one_mul,add_comm (f.card*(L+1)),add_comm ((f.card:ℝ)*ε)]
      exact (t a).add ih
  obtain ⟨X,x,y⟩ := u .univ
  rw [Finset.card_univ] at x y
  have g := local_small (M:=Mᵀ) (s:=s) (X:=Xᵀ) (Y:=(Fintype.card ι:ℝ)*ε)
    (by positivity) (rank_transpose _ |>.le.trans x)
  obtain ⟨W,b,d⟩ := g (by
    intro j v i
    have z := y i j
    simpa [A,D,Matrix.sum_apply,v] using z)
  exact ⟨Wᵀ, (rank_transpose _).le.trans b, fun i j => d j i⟩

end Sieve
end Clock

end Kummer
end FeedbackProof
end
