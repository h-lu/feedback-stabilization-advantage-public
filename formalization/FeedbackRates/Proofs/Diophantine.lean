module

public import FeedbackRates.Proofs.Hilbert10.License
public import FeedbackRates.Proofs.Hilbert10.DPRM
public import FeedbackRates.Proofs.Hilbert10.NormalForm
public import FeedbackRates.Proofs.CutTest
public import FeedbackRates.Proofs.FixedRecords
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Finite DPRM representations with the first two coordinates fixed

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Subseq
open List
variable {u v w ξ : Word 2} {a b i j n : ℕ}

open MvPolynomial Eff Computable

def pos (m : ℕ) : Fin 2 ⊕ Fin m → Fin (m+2) :=
  Sum.elim ![0,1] (fun i => i.succ.succ)

theorem binary {R : ℕ → ℕ → Prop} (h : REPred (fun x : Fin 2 → ℕ => R (x 0) (x 1))) :
    ∃ (k : ℕ) (p : MvPolynomial (Fin (k+2)) ℤ),
      ∀ a b, R a b ↔ ∃ z : Fin (k+2) → ℕ, z 0 = a ∧ z 1 = b ∧
        eval (fun i => (z i:ℤ)) p = 0 := by
  obtain ⟨m,p,e⟩ := (Hilbert10.dioph_iff_exists_fin_mvPolynomial _).mp (Hilbert10.REPred.dioph h)
  refine ⟨m,rename (pos m) p,fun a b => ?_⟩
  let x : Fin 2 → ℕ := ![a,b]
  have v := e x
  change R a b ↔ _ at v
  rw [v]
  constructor
  · rintro ⟨y,f⟩
    let z : Fin (m+2) → ℕ := Fin.cons a (Fin.cons b y)
    refine ⟨z,rfl,rfl,?_⟩
    rw [eval_rename,← f]
    congr 2
    funext i
    cases i with
    | inl i => fin_cases i <;> rfl
    | inr i => simp [pos,z]
  rintro ⟨z,u,w,f⟩
  refine ⟨fun i => z i.succ.succ,?_⟩
  rw [eval_rename] at f
  rw [← f]
  congr 2
  funext i
  cases i with
  | inl i => fin_cases i <;> simp [x,pos,u,w]
  | inr i => rfl

theorem halt_poly :
    ∃ (k : ℕ) (p : MvPolynomial (Fin (k+1)) ℤ), 1 ≤ k ∧ ∀ e : ℕ,
      (halt e ↔ ∃ z : Fin (k+1) → ℕ, z 0 = e ∧ eval (fun i => (z i:ℤ)) p = 0) := by
  have c : Computable fun x : Fin 2 → ℕ => x 0 :=
    Computable.fin_app.comp Computable.id (const 0)
  obtain ⟨k,p,w⟩ := binary (R := fun e _ => halt e) (re_pull re_halt c)
  refine ⟨k+1,p,by omega,fun e => ?_⟩
  constructor
  · intro t
    obtain ⟨z,q,_,r⟩ := (w e 0).mp t
    exact ⟨z,q,r⟩
  rintro ⟨z,q,r⟩
  exact (w e (z 1)).mpr ⟨z,q,rfl,r⟩

theorem cut_poly {α : ℝ} (h : fromBelow α) :
    ∃ k, ∃ p : MvPolynomial (Fin (k+2)) ℤ, codesCut p α := by
  obtain ⟨q,c,m,t⟩ := h
  apply binary (R := fun a b => (a:ℝ)/((b:ℝ)+1)<α)
  let f (x : Fin 2 → ℕ) : ℚ := (x 0:ℚ) / ((x 1:ℚ)+1)
  have a (i : Fin 2) : Computable fun x : Fin 2 → ℕ => x i :=
    Computable.fin_app.comp Computable.id (const _)
  have u : Computable f := qDiv (qNat (a 0)) (qAdd (qNat (a 1)) (const _))
  have r := re_ex (R := fun x : (Fin 2 → ℕ) × ℕ => f x.1 < rat (q x.2))
    (qLt (u.comp fst) (comp_rat.comp (c.comp snd)))
  refine r.of_eq fun x => ?_
  have e : (f x:ℝ) = (x 0:ℝ)/((x 1:ℝ)+1) := by simp [f]
  rw [← e]
  constructor
  · rintro ⟨n,b⟩
    exact lt_of_lt_of_le ((Rat.cast_lt (K := ℝ)).mpr b)
      (ge_of_tendsto t ((eventually_ge_atTop n).mono fun _ l => Rat.cast_le.mpr (m l)))
  intro b
  obtain ⟨n,g⟩ := (t.eventually_const_lt b).exists
  exact ⟨n,Rat.cast_lt.mp g⟩

end Subseq
end FeedbackProof
end
