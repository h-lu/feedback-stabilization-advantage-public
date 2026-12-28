module

public import FeedbackRates.Proofs.ClusterTruncate
public import FeedbackRates.Proofs.PatchOrder

/-!
# Decomposing displacement along two left factors of a singular table

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Spectrum
open Real (exp log)
open Polynomial
variable {D n m : ℕ} {p q : ℤ[X]} {P Q : ℂ[X]} {z w : ℂ} {A B H M d x : ℝ}

namespace Cluster
variable {K E : ℝ} {a b : ℂ} {s : Multiset ℂ}

open Matrix Level
open Kummer.Estimate (approximates expense)
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {r : ℝ} {l : Level} {T : Matrix ι κ ℤ[X]}

open Kummer.Estimate (trunc scale_le trunc_bound trunc_tail)
open Kummer.Clock (rank_sum)
variable {u : ι → ℝ} {v : κ → ℝ} {W : Matrix ι κ ℂ} {R σ Y : ℝ} {j : ℕ}

open Patch LogTest
variable {q : Query} {t : Fin 4 → ℝ} {a : ι → Cell} {b : κ → Cell}
variable {F : Matrix ι κ ℤ[X]} {L : ℕ} {U : ℝ}

def direction (q : Query) := table q 1 / table q 0

def output (F : Matrix ι κ ℤ[X]) (a : ι → Cell) (b : κ → Cell) (q : Query) (z : ℂ) :=
  act (value F z) (fun i => power q (a i)) (fun j => power q (b j))

def cost (F : Matrix ι κ ℤ[X]) (a : ι → Cell) (b : κ → Cell) (x : ℝ) :=
  (act (value F x) (Patch.first a x) (Patch.first b x)).rank +
    (act (value F x) (Patch.second a x) (Patch.second b x)).rank

theorem cone_rank (F : Matrix ι κ ℤ[X]) (h : cone t) (y : t 0 ≠ 0)
    (a : ι → Cell) (b : κ → Cell) :
    (act (value F (t 1/t 0 : ℝ)) (coordinate t ∘ a) (coordinate t ∘ b)).rank ≤
      cost F a b (t 1/t 0) := by
  let s := t 1/t 0
  let A := value F s
  let U := act A (Patch.first a s) (Patch.first b s)
  let V := act A (Patch.second a s) (Patch.second b s)
  have e : act A (coordinate t ∘ a) (coordinate t ∘ b) =
      (t 0:ℂ) • U + (t 2:ℂ) • V := by
    ext i j
    simp only [U,V,s,act,of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Function.comp_apply,h.normal y,Patch.linear,Patch.first,Patch.second]
    have d : (t 0:ℂ) ≠ 0 := by exact_mod_cast y
    push_cast
    field_simp
    ring
  rw [show value F (↑(t 1/t 0:ℝ)) = A from rfl,e]
  exact (rank_sum _ _).trans (Nat.add_le_add (scale_le _ U) (scale_le _ V))

theorem exceptional_cone (h : queryData q) (e : exceptionAt q) :
    cone (table q) ∧ table q 0 ≠ 0 ∧ Transcendental ℚ (direction q) := by
  have p (i : Fin 4) : 0 < table q i := Real.log_pos (by exact_mod_cast query_pos h i)
  have r : table q 1 / table q 0 = table q 3 / table q 2 := e.1
  exact ⟨by rw [cone,mul_comm]; exact ((div_eq_div_iff (p 0).ne' (p 2).ne').mp r).symm,
    (p 0).ne',(necessary _ h e).1⟩

end Cluster

end Spectrum
end LogMatrix
end FeedbackProof
end
