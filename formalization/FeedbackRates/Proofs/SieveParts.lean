module

public import FeedbackRates.Proofs.SieveLabels

/-!
# Cost of the common exceptional columns and the partition by wrap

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

def discarded (c : Fin N) (h : ι → Fin N) (δ : ℝ) :=
  Finset.univ.biUnion fun i : ι =>
    Finset.univ.filter fun j : Fin N => c*j + h i ∈ boundary N δ

def block (c : Fin N) (h : ι → Fin N) (δ : ℝ) (e : ι → Bool) : Set (Fin N) :=
  {j | j ∉ discarded c h δ ∧ wrap c h j = e}

theorem discarded_count (u : Labels N z r g c h) (δ : ℝ) :
    (discarded c h δ).card ≤ Fintype.card ι * (2*⌈δ*N⌉₊) := by
  rw [← Finset.card_univ (α:=ι)]
  apply Finset.card_biUnion_le_card_mul
  intro i _
  refine le_trans (Finset.card_le_card_of_injOn (fun j => c*j + h i)
    (fun _ a => (Finset.mem_filter.mp a).2) ?_) (count _ _)
  exact fun _ _ _ _ e => u.2.1.1 (add_right_cancel e)

theorem safe {j : Fin N} {e : ι → Bool} (a : j ∈ block c h δ e) (i : ι) :
    c*j + h i ∉ boundary N δ :=
  fun y => a.1 (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,y⟩⟩)

def pieces (ι : Type) [Fintype ι] := 2^Fintype.card ι

theorem read_all (u : Labels N z r g c h)
    (y : 0 ≤ ε) (v : ∀ e, acts (digit c) L (block c h δ e) M α ε) :
    small (M - α • (1 : Matrix (Fin N) (Fin N) ℂ))
      (pieces ι * (L+1) + Fintype.card ι * (2*⌈δ*N⌉₊)) (pieces ι * ε) := by
  classical
  have a : Fintype.card (ι → Bool) = pieces ι := by simp [pieces]
  have d := collect (c:=digit c) (M:=M - α • (1 : Matrix (Fin N) (Fin N) ℂ))
    (L:=L) (discarded c h δ) (wrap c h) y v
  rw [a] at d
  exact d.mono (Nat.add_le_add_left (discarded_count u δ) _) le_rfl

omit [Fintype ι] in
theorem placed_zero (p : 0 < b) (u : marked b t r) (v : tag r g l)
    (i : ι) {j : Fin N} (d : 0 < n) (a : N = n*b)
    {e : ι → Bool} (y : wrap c (move d a l) j = e) :
    place l e i = 0 ↔ g (r i) = r i := by
  rw [tag_zero p u v,place,← y,wrap]
  simp only [decide_eq_true_eq]
  split
  next h =>
    have f : (l i).val ≠ 0 := by
      intro k
      simp only [move,k,Nat.mul_zero,Nat.add_zero] at h
      exact (c*j).isLt.not_ge h
    have := (l i).isLt
    omega
  omega

omit [Fintype ι] in
theorem placed_small (l : ι → Fin b) (e : ι → Bool) (i : ι) :
    (place l e i).natAbs ≤ b := by
  have := (l i).isLt
  unfold place
  split <;> omega

end Sieve
end Clock

end Kummer
end FeedbackProof
end
