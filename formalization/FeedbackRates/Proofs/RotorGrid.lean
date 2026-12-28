module

public import FeedbackRates.Proofs.SieveCriterion
public import FeedbackRates.Proofs.FacingCriterion

/-!
# Polynomial interpolation on a single coordinate of a fourfold grid

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer.Clock.Rotor
open Matrix Estimate Window Window.Fourier Sieve
open Real (exp log)
open Polynomial LogMatrix
open scoped BigOperators
variable {ι κ : Type} {N n k m L b p d a : ℕ} {B K Y R δ σ ρ ε E : ℝ}
variable {z : A} {r : ι → A} {t : ι → ℝ} {g : G} {c : Fin N}

abbrev Four (α : Type) := Fin 4 → α
abbrev Sites (N : ℕ) := Four (Fin N)
abbrev Other (s : Fin 4) (N : ℕ) := {u : Fin 4 // u ≠ s} → Fin N
abbrev Array4 (N : ℕ) (α : Type) := Matrix (Sites N) (Sites N) α

def forget (s : Fin 4) (j : Sites N) : Other s N := fun u => j u

theorem card_other (s : Fin 4) (N : ℕ) : Fintype.card (Other s N) = N^3 := by
  have c : Fintype.card {u : Fin 4 // u ≠ s} = 3 := by
    rw [Fintype.card_subtype_compl (· = s)]
    simp
  rw [Fintype.card_fun,c,Fintype.card_fin]

theorem forget_ext {s : Fin 4} {i j : Sites N} (e : forget s i = forget s j)
    (h : i s = j s) : i = j := by
  funext u
  by_cases a : u = s
  · exact a.symm ▸ h
  exact congrFun e ⟨u,a⟩

def excluded (s : Fin 4) (bad : Finset (Fin N)) :=
  Finset.univ.filter (fun j : Sites N => j s ∈ bad)

theorem card_excluded (s : Fin 4) (bad : Finset (Fin N)) :
    (excluded s bad).card ≤ N^3 * bad.card := by
  let f : ↥(excluded s bad) → Other s N × ↥bad :=
    fun j => (forget s j.val, ⟨j.val s,(Finset.mem_filter.mp j.property).2⟩)
  have t : Function.Injective f := by
    intro i j h
    exact Subtype.ext (forget_ext (congrArg Prod.fst h) (congrArg (fun x => x.2.val) h))
  simpa [Fintype.card_prod,card_other] using Fintype.card_le_of_injective f t

variable {τ : Type} [Fintype τ] {V U : Array4 N ℂ}

theorem row_space (index : Sites N → τ) (x : Sites N → ℂ) (P : Sites N → τ → ℂ[X])
    (h : ∀ i t, (P i t).natDegree ≤ L) :
    (Matrix.of fun i j => (P i (index j)).eval (x j)).rank ≤ Fintype.card τ * (L+1) := by
  classical
  refine le_trans (sum_rank (τ:=τ × Fin (L+1))
    (fun i t => (P i t.1).coeff t.2.val)
    (fun t j => if t.1 = index j then x j ^ t.2.val else 0) ?_) (by simp)
  intro i j
  rw [Matrix.of_apply,eval_eq_sum_range' (Nat.lt_succ_iff.mpr (h i (index j))),
    Fintype.sum_prod_type,Finset.sum_comm]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Fin.sum_univ_eq_sum_range (fun l => (P i (index j)).coeff l * x j ^ l) (L+1)]

theorem along (s : Fin 4) (color : Fin N → τ) (bad : Finset (Fin N))
    (p : 0 ≤ ε) (h : ∀ (i : Sites N) (j : Other s N) (v : τ),
      ∃ P : ℂ[X], P.natDegree ≤ L ∧
        ∀ a : Sites N, forget s a = j → color (a s) = v → a s ∉ bad →
          ‖V i a - P.eval ((a s).val:ℂ)‖ ≤ ε) :
    small V (N^3*(Fintype.card τ*(L+1)+bad.card)) ε := by
  let index : Sites N → Other s N × τ := fun a => (forget s a, color (a s))
  choose P d e using fun i (u : Other s N × τ) => h i u.1 u.2
  let X := Matrix.of fun i j => (P i (index j)).eval ((j s).val:ℂ)
  have r : Xᵀ.rank ≤ N^3*(Fintype.card τ*(L+1)) := by
    rw [Matrix.rank_transpose]
    simpa only [Fintype.card_prod,card_other,Nat.mul_assoc] using
      row_space index (fun a => ((a s).val:ℂ)) P d
  have c : small Vᵀ (N^3*(Fintype.card τ*(L+1))+(excluded s bad).card) ε := by
    refine local_small p r (fun a f i => e i (index a) a rfl rfl ?_)
    exact fun l => f (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩)
  obtain ⟨M,u,w⟩ := c
  refine ⟨Mᵀ,?_,fun i j => w j i⟩
  rw [Matrix.rank_transpose,Nat.mul_add]
  exact u.trans (Nat.add_le_add_left (card_excluded s bad) _)

theorem plus (a : small V k B) (b : small U m Y) : small (V+U) (k+m) (B+Y) := by
  obtain ⟨X,r,e⟩ := a
  obtain ⟨Z,s,h⟩ := b
  refine ⟨X+Z,(rank_sum ..).trans (Nat.add_le_add r s),fun i j => ?_⟩
  rw [Matrix.add_apply,Matrix.add_apply,add_sub_add_comm]
  exact (norm_add_le ..).trans (add_le_add (e i j) (h i j))

end Kummer.Clock.Rotor
end FeedbackProof
end
