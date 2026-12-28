module

public import FeedbackRates.Proofs.RationalPairing
public import FeedbackRates.Proofs.CriticalSearch

/-!
# Finite certificates with exact arithmetic in variable dimensions

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Vanish
open Eff Computable LinearTest
variable {X : Type} [Primcodable X] {z : Input} {a b : Fin z.2.1} {f : X → Input}
  {i j : X → ℕ} {l v : X → Row} {w : X → Letters}

def paddedCode (z : Input) (a b : ℕ) := record 2 z.2.1 (fun i j k =>
  if a ≤ j ∧ j ≤ b ∧ a ≤ k ∧ k ≤ b then cell z i j k / cell z i b b else 0)

theorem read_padded (a b : Fin z.2.1) :
    read (paddedCode z a b) = normalizedBlock (suppliedPair z) a b := by
  apply funext
  intro (i : Fin 2)
  apply Matrix.ext
  intro (j : Fin z.2.1) (k : Fin z.2.1)
  change ((cell (paddedCode z a b) i j k:ℚ):ℝ) = _
  rw [paddedCode,cell_record (m := 2) (d := z.2.1)]
  change (↑(if a ≤ j ∧ j ≤ b ∧ a ≤ k ∧ k ≤ b then
    cell z i j k / cell z i b b else 0):ℝ) = _
  rw [normalizedBlock,Matrix.of_apply,apply_ite Rat.cast,Rat.cast_div,Rat.cast_zero]
  rfl

def pair (t : Input) (l v : Row) (w : Letters) : ℚ :=
  ∑ j ∈ Finset.range t.2.1, atQ l j *
    ∑ k ∈ Finset.range t.2.1, entryQ (matrix t w) j k * atQ v k

def row (d : ℕ) (l : Row) : Fin d → ℚ := fun j => atQ l j.val

def vec (d : ℕ) (l : Row) : Vec d := fun j => row d l j

theorem pair_eq (l v : Row) (w : Word z.1) :
    (pair z l v (spell w):ℝ) =
      dotProduct (vec z.2.1 l) ((prod (read z) w).mulVec (vec z.2.1 v)) := by
  rw [pair,← Fin.sum_univ_eq_sum_range,Rat.cast_sum,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [Rat.cast_mul,← Fin.sum_univ_eq_sum_range,Rat.cast_sum,Matrix.mulVec,dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [Rat.cast_mul,matrix_eq]; rfl

def certificate (z : Input) (a b : ℕ) (l v : Row) :=
  atQ l a = 1 ∧ atQ v b = 1 ∧
  (∀ j < z.2.1, ¬(a ≤ j ∧ j ≤ b) → atQ v j = 0) ∧
  ∀ w ∈ versions 2 z.2.1, pair (paddedCode z a b) l v w = 0

theorem certificate_iff (a b : Fin z.2.1) (l v : Row) :
    certificate z a b l v ↔
      row z.2.1 l a = 1 ∧ row z.2.1 v b = 1 ∧ Couple.supported a b (vec z.2.1 v) ∧
      ∀ w : Word 2, w.length ≤ z.2.1 →
        dotProduct (vec z.2.1 l) ((prod (normalizedBlock (suppliedPair z) a b) w).mulVec
          (vec z.2.1 v)) = 0 := by
  unfold certificate
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr
  · exact ⟨fun h i g => Rat.cast_eq_zero.mpr (h i i.isLt g),
      fun h i hi g => Rat.cast_eq_zero.mp (h ⟨i,hi⟩ g)⟩
  have t (w : Word 2) : pair (paddedCode z a b) l v (spell w) = 0 ↔
      dotProduct (vec z.2.1 l) ((prod (normalizedBlock (suppliedPair z) a b) w).mulVec
        (vec z.2.1 v)) = 0 := by
    have g := pair_eq (z := paddedCode z a b) l v w
    rw [read_padded] at g
    rw [← Rat.cast_eq_zero (α := ℝ)]
    exact iff_of_eq (congrArg (· = (0:ℝ)) g)
  constructor
  · exact fun h w u => (t w).mp (h _ ((versions_iff _ _ _).mpr ⟨w,u,rfl⟩))
  intro h w u
  obtain ⟨s,k,rfl⟩ := (versions_iff _ _ _).mp u
  exact (t s).mpr (h s k)

theorem row_surj (v : Fin d → ℚ) : ∃ w, row d w = v := by
  refine ⟨tab d (fun j => if h : j < d then v ⟨j,h⟩ else 0),?_⟩
  ext i
  simp [row,atQ,lookup i.isLt]

end Vanish
end FeedbackProof
end
