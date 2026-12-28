module

public import FeedbackRates.Proofs.RealFinite
public import Mathlib.FieldTheory.Perfect

/-!
# Rational polynomials with coefficient-list codes and decidable product equality

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace RootCut
open Eff Computable Polynomial
variable {p q r : ℚ[X]} {a b : ℚ} {x : ℝ}

def poly : List ℕ → ℚ[X]
  | [] => 0
  | n :: l => C (rat n) + X * poly l

theorem represent (p : ℚ[X]) : ∃ l, poly l = p := by
  induction p using Polynomial.recOnHorner with
  | M0 => exact ⟨[],rfl⟩
  | MC p a _ _ h =>
    obtain ⟨l,rfl⟩ := h
    cases l with
    | nil => exact ⟨[pack a],by simp [poly,pack_spec]⟩
    | cons n l => exact ⟨pack (a+rat n) :: l,by simp [poly,pack_spec]; ring⟩
  | MX p _ h =>
    obtain ⟨l,rfl⟩ := h
    exact ⟨pack 0 :: l,by simp [poly,pack_spec,mul_comm]⟩

theorem degree_bound (l : List ℕ) : (poly l).natDegree ≤ l.length := by
  induction l with
  | nil => simp [poly]
  | cons n l h =>
    rw [poly,List.length_cons]
    apply (natDegree_add_le _ _).trans
    refine max_le (by simp) (natDegree_mul_le.trans ?_)
    rw [natDegree_X]
    omega

theorem product (l u v : List ℕ) :
    poly l = poly u * poly v ↔ ∀ i < l.length+u.length+v.length+1,
      eval (i:ℚ) (poly l) = eval (i:ℚ) (poly u) * eval (i:ℚ) (poly v) := by
  constructor
  · intro e i _
    rw [e,eval_mul]
  intro h
  apply eq_of_natDegree_lt_card_of_eval_eq _ _
    (f := fun i : Fin (l.length+u.length+v.length+1) => (i.val:ℚ))
  · exact fun i j e => Fin.ext (Nat.cast_injective e)
  · intro i; rw [eval_mul]; exact h _ i.isLt
  rw [Fintype.card_fin]
  have d := (natDegree_mul_le (p := poly u) (q := poly v)).trans
    (Nat.add_le_add (degree_bound u) (degree_bound v))
  have g := degree_bound l
  omega

theorem eval_fold (l : List ℕ) (x : ℝ) :
    aeval x (poly l) = l.foldr (fun n v => (rat n:ℝ) + x*v) 0 := by
  induction l <;> simp [poly, *]

theorem rat_point (p : ℚ[X]) (a : ℚ) : aeval (a:ℝ) p = ((p.eval a : ℚ):ℝ) := by
  simpa [aeval_def] using eval₂_at_apply (p := p) (algebraMap ℚ ℝ) a

variable {Y : Type} [Primcodable Y] {l u v : Y → List ℕ} {y : Y → ℚ}

@[fun_prop] theorem ceval (hl : Computable l) (hy : Computable y) :
    Computable fun x => eval (y x) (poly (l x)) := by
  have e (x : Y) (s : List ℕ) :
      eval (y x) (poly s) = s.foldr (fun n w => rat n + y x*w) 0 := by
    induction s <;> simp [poly, *]
  simp only [e]
  exact Eff.foldr (g := fun x n w => rat n + y x*w) hl (const 0) (by fun_prop)

theorem cproduct (hl : Computable l) (hu : Computable u) (hv : Computable v) :
    ComputablePred fun x => poly (l x) = poly (u x) * poly (v x) := by
  simp only [product]
  apply all_lt (by fun_prop)
  apply Eff.eq (ceval (hl.comp fst) (qNat snd))
  exact qMul (ceval (hu.comp fst) (qNat snd)) (ceval (hv.comp fst) (qNat snd))

end RootCut
end FeedbackProof
end
