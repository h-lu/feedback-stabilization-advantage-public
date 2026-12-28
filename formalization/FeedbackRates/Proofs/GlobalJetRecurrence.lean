module

public import FeedbackRates.Proofs.GlobalJetEstimate

/-!
# Fixing the embedding along arbitrarily long sampling intervals

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.GlobalJet
open Casoratian
open Matrix Polynomial
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} [Fintype ι] {N J K M L n b : ℕ} {B H Y σ : ℝ}
variable {p : ι → ℂ} {P : ι → ℂ[X]}

open Kummer (G)
open Kummer.Estimate (included conjugate)
variable {V : Matrix κ ι Kummer.A} {o : κ → ℕ}
variable {D A : ℕ} {P : ι → Kummer.A} {T E : ℕ} {S δ : ℝ}

theorem recurring {α : Type} [Fintype α] (w : α → Kummer.A) (g : ℕ → G) :
    ∃ f : G, ∃ᶠ n in atTop, ∀ i, (g n) (w i) = f (w i) := by
  let L (i : α) := MulAction.stabilizer G (w i)
  have : ∀ i, (L i).FiniteIndex := fun i => Kummer.Estimate.finite_stabilizer_index _
  let : ∀ i, Fintype (G ⧸ L i) := fun _ => Subgroup.fintypeQuotientOfFiniteIndex
  let q (n : ℕ) (i : α) : G ⧸ L i := g n
  have a : ∃ᶠ n in (atTop : Filter ℕ), ∃ b, q n = b := .of_forall fun n => ⟨_,rfl⟩
  obtain ⟨b,e⟩ := frequently_exists.mp a
  obtain ⟨m,f⟩ := e.exists
  refine ⟨g m, e.mono fun n u i => ?_⟩
  exact Kummer.Estimate.fixed_on (L:=L i) (fun _ l => l) (congrFun (u.trans f.symm) i)

variable [Fintype κ] [Fintype τ]

theorem recurring_data (P : ι → Kummer.A) (V : Matrix κ ι Kummer.A)
    (s : τ → G) (g : ℕ → G) :
    ∃ f : G, ∃ᶠ n in atTop, ∀ i, (included (g n*s i) ∘ P = included (f*s i) ∘ P)
      ∧ conjugate V (g n*s i) = conjugate V (f*s i) := by
  let w (u : τ × (ι ⊕ (κ × ι))) := s u.1 (Sum.elim P (fun x => V x.1 x.2) u.2)
  obtain ⟨f,h⟩ := recurring w g
  refine ⟨f,h.mono fun n l i => ⟨?_,?_⟩⟩
  · funext j
    exact congrArg (fun x : Kummer.A => (x:ℂ)) (l (i,.inl j))
  ext j k
  exact congrArg (fun x : Kummer.A => (x:ℂ)) (l (i,.inr (j,k)))

theorem leading_often {u v w x : ℝ} (p : 0 < J)
    (h : ∃ᶠ n : ℕ in atTop, u*(J*n^2:ℝ) ≤ v*(J*n^2:ℝ)+w*n+x) : u ≤ v := by
  by_contra! y
  have a : 0 < (u-v)*J := mul_pos (sub_pos.mpr y) (by positivity)
  obtain ⟨m,hm⟩ := exists_nat_gt ((|w|+|x|)/((u-v)*J))
  obtain ⟨n,k,hn'⟩ := frequently_atTop.mp h m
  have hn := hm.trans_le (Nat.cast_le.mpr k)
  have t : 0 < n := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hn)
  have c : 1 ≤ (n:ℝ) := by exact_mod_cast t
  have z := mul_lt_mul_of_pos_right ((div_lt_iff₀ a).mp hn) (by positivity : 0 < (n:ℝ))
  linarith only [z,hn',mul_le_mul_of_nonneg_right (le_abs_self w) (Nat.cast_nonneg (α:=ℝ) n),
    le_abs_self x,le_mul_of_one_le_right (abs_nonneg x) c]

end LogMatrix.GlobalJet
end FeedbackProof
end
