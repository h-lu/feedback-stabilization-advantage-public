module

public import FeedbackRates.Proofs.LogBasis

/-!
# Rational computations of both crossed orderings

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogTest
open Real (log)
open Eff Computable
variable {A B : Family 2 2} {P Q : Mat 2} {r : Fin 2 → Vec k}
  {X Y : Type} [Primcodable X] [Primcodable Y]

variable {M N : X → Mat 2} {T : X → Family 2 2}

theorem entries_eq (a : Entries M) (b : Entries N) :
    ComputablePred fun x => M x = N x := by
  have t (x : X) : M x = N x ↔
      (M x 0 0 = N x 0 0 ∧ M x 0 1 = N x 0 1) ∧
      (M x 1 0 = N x 1 0 ∧ M x 1 1 = N x 1 1) := by
    constructor
    · intro e; simp [e]
    rintro ⟨⟨p,q⟩,r,s⟩
    ext i j
    fin_cases i <;> fin_cases j <;> assumption
  exact (Eff.and (Eff.and ((a 0 0).eq (b 0 0)) ((a 0 1).eq (b 0 1)))
    (Eff.and ((a 1 0).eq (b 1 0)) ((a 1 1).eq (b 1 1)))).of_eq (fun x => (t x).symm)

theorem entries_choose {p : X → Prop} [DecidablePred p] (c : ComputablePred p)
    (a : Entries M) (b : Entries N) :
    Entries fun x => if p x then M x else N x := by
  intro i j
  convert Exact.choose c (a i j) (b i j) using 1
  funext x
  by_cases h : p x <;> simp [h]

theorem id_entries : Entries fun _ : X => (1:Mat 2) := by
  intro i j
  exact Exact.constant ⟨if i=j then 1 else 0,by split <;> simp [Matrix.one_apply, *]⟩

theorem exact_row (c : ∀ i, Entries fun x => T x i) (j : Fin 2) :
    Exact fun x => row (T x) j := by
  have a : Entries fun x => J (T x) := by
    intro i k
    simp only [J,Matrix.sub_apply]
    exact ((c 0).mul (c 1) i k).sub ((c 1).mul (c 0) i k)
  simp only [row,ite_apply]
  exact Exact.choose (Eff.and ((a 0 0).eq Exact.zero) ((a 0 1).eq Exact.zero))
    (a 1 j) (a 0 j)

theorem exact_tri (c : ∀ i, Entries fun x => T x i) (i : Fin 2) :
    Entries fun x => tri (T x) i := by
  have a := (exact_row c 0).eq Exact.zero
  have b := (exact_row c 1).div (exact_row c 0)
  have g : Entries fun x => U (T x) := by
    apply entries_choose a id_entries
    intro i j
    fin_cases i <;> fin_cases j
    · exact Exact.zero
    · exact Exact.one
    · exact Exact.one
    exact b
  have h : Entries fun x => V (T x) := by
    apply entries_choose a id_entries
    intro i j
    fin_cases i <;> fin_cases j
    · exact b.neg
    · exact Exact.one
    · exact Exact.one
    exact Exact.zero
  exact (g.mul (c i)).mul h

theorem exact_cross (c : ∀ i, Entries fun x => T x i) :
    ComputablePred fun x => crossTest (T x) := by
  have a : ComputablePred fun x => crossing (T x) := by
    simp only [crossing,gt_iff_lt,max_lt_iff]
    exact Eff.and (Eff.and ((c _ _ _).abs.lt (c _ _ _).abs) ((c _ _ _).abs.lt (c _ _ _).abs))
      (Eff.and ((c _ _ _).abs.lt (c _ _ _).abs) ((c _ _ _).abs.lt (c _ _ _).abs))
  have b : ComputablePred fun x => ¬ Commute (T x 0) (T x 1) :=
    (entries_eq ((c 0).mul (c 1)) ((c 1).mul (c 0))).not
  refine Eff.and a (Eff.and b ?_)
  refine (Eff.or ((c 0).det.lt Exact.zero) ((c 1).det.lt Exact.zero)).of_eq ?_
  intro x
  exact ⟨fun w => w.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩),
    fun ⟨i,h⟩ => by rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
                    · exact Or.inl h
                    exact Or.inr h⟩

def ordered (σ : Equiv.Perm (Fin 2)) (z : Input) := tri (plane z) ∘ σ

theorem exact_ordered (σ : Equiv.Perm (Fin 2)) {z : X → Input} (h : Computable z)
    (i : Fin 2) : Entries fun x => ordered σ (z x) i :=
  exact_tri (read_pair h) (σ i)

theorem computable_cross (σ : Equiv.Perm (Fin 2)) {z : X → Input} (h : Computable z) :
    ComputablePred fun x => crossTest (ordered σ (z x)) :=
  exact_cross (exact_ordered σ h)

end LogTest
end FeedbackProof
end
