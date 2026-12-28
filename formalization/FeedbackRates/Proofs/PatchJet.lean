module

public import FeedbackRates.Proofs.PatchSlice

/-!
# Exact propagation of rank-one moments under logarithmic translation

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Patch
open Real (exp log)
variable {ι : Type} [Fintype ι] {n K T R : ℕ} {H B U : ℝ} {c : ι → ℝ}

variable {w : ι → Cell} {t : Fin 4 → ℝ}

open Polynomial
variable {p : ι → ℤ[X]} {α M σ D : ℝ} {j : ℕ}

def ruler (w : ι → Cell) (u j : ℕ) (i : ι) : ℤ[X] :=
  formPoly (w i 0 + w i 2*u) (w i 1 + w i 3*u) j

omit [Fintype ι] in
theorem ruler.at (w : ι → Cell) (u j : ℕ) (i : ι) (x : ℝ) :
    aeval x (ruler w u j i) = linear (w i) x u ^ j := by
  rw [ruler,formPoly.value,linear]
  push_cast
  congr 1
  ring

def length (T R : ℕ) (α : ℝ) : ℝ :=
  (T + T * (R:ℝ)) + (T + T * (R:ℝ))*(1+|α|)

omit [Fintype ι] in
theorem ruler.limit (h : ∀ i, box T (w i)) (u : Fin R)
    (q : length T R α ^ j ≤ exp U) (i : ι) :
    bounded (ruler w u.val j i) (exp U) ∧ |aeval α (ruler w u.val j i)| ≤ exp U := by
  have g (r k) : ((w i r + w i k * u.val : ℕ):ℝ) ≤ T + T * (R:ℝ) := by
    exact_mod_cast Nat.add_le_add (h i r) (Nat.mul_le_mul (h i k) u.isLt.le)
  exact formPoly.control (add_le_add (g 0 2)
    (mul_le_mul_of_nonneg_right (g 1 3) (by positivity))) q

def shift (w : ι → Cell) (c : ι → ℝ) (t : Fin 4 → ℝ) :=
  fun i => c i * exp (coordinate t (w i))

theorem moments.transport {L : ℕ} (u : t 0 ≠ 0) (y : cone t)
    (f : cost B t) (b : ∀ i, box T (w i)) (num : (Fintype.card ι:ℝ) ≤ exp H)
    (r : relation w L H c) (s : 0 ≤ σ) (g : gap (t 1/t 0) R M)
    (h : ∀ j < R, length T R (t 1/t 0) ^ j ≤ exp U)
    (o : room K T M H U B σ) (e : K+R ≤ L) : moments w (shift w c t) R := by
  intro j x z
  have g' : gap (t 1/t 0) j.val M :=
    ⟨g.1,fun p n d => g.2 p n (d.trans j.isLt.le)⟩
  have m := ruler.limit b z (h j.val j.isLt)
  have p : moments w c (K+j.val) := by
    intro a d f
    let emb (x : Fin (K+j.val)) : Fin L := ⟨x.val,by omega⟩
    exact r.2.2.2 (emb a) (emb d) (emb f)
  have v := g'.weighted_zero f b num r.2.1 r.2.2.1
    (p:=ruler w z.val j.val) (fun _ => formPoly.degree _ _ _)
    (fun i => (m i).1) (fun i => (m i).2) s o
    (fun k hk => by simp only [ruler.at]; exact p.jet y u z.val hk) x.val
  refine Eq.trans ?_ v
  unfold weighted atExp
  apply Finset.sum_congr rfl
  intro i _
  simp only [shift,ruler.at]
  ring

end LogMatrix.Patch
end FeedbackProof
end
