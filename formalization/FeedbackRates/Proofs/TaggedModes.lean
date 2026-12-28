module

public import FeedbackRates.Proofs.SliceHierarchy

/-!
# Distinct extra modes and zero padding preserve the two rates

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Hierarchy
open Eff Computable LinearTest
variable {X : Type} [Primcodable X] {D P S : X → Prop}

open Block
variable {p : ℕ} {A : Family 2 d}

theorem zero_pad [NeZero m] [NeZero d] (b : Bool) (B : Family m d) (p : ℕ) :
    radius b (extend B (fun _ (_ : Fin p) => 0)) = radius b B := by
  apply le_antisymm _ (main_le _ _ _)
  by_contra! h
  have g := (radius_nn _ _).trans_lt h
  apply lt_irrefl (radius b (extend B (fun _ (_ : Fin p) => 0)))
  apply (Block.test g).mpr
  intro x hx
  obtain ⟨w,n,a⟩ := (radius_lt g).mp h x hx
  refine ⟨w,n,a,fun j => ?_⟩
  cases w with
  | nil => contradiction
  | cons i w => simpa [side] using pow_pos g (i :: w).length

def clones (A : Family 2 d) (k : ℕ) := Fin.append A (fun _ : Fin k => A 1)
def label (p : ℕ) : Fin (2+k) → Vec (p+1) :=
  Fin.append (fun _ : Fin 2 => 0) (fun i : Fin k => fun _ => (i.val:ℝ)+1)
def tagged (A : Family 2 d) (k p : ℕ) := extend (clones A k) (label p)

theorem ranges (A : Family 2 d) (k p : ℕ) :
    Set.range (clones A k) ⊆ Set.range A ∧
      Set.range (extend A (fun _ (_ : Fin (p+1)) => 0)) ⊆ Set.range (tagged A k p) := by
  constructor
  · rintro _ ⟨i,rfl⟩
    induction i using Fin.addCases with
    | left i => exact ⟨i,by simp [clones]⟩
    | right i => exact ⟨1,by simp [clones]⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨Fin.castAdd k i,by simp [tagged,extend,clones,label]⟩

theorem tagged_rates [NeZero d] (A : Family 2 d) (k p : ℕ) :
    F (tagged A k p) = F A ∧ L (tagged A k p) = L A := by
  obtain ⟨a,b⟩ := ranges A k p
  have x := range_bound a
  have y := range_bound b
  exact ⟨le_antisymm (y.1.trans (zero_pad true _ _).le) (x.1.trans (main_le true _ _)),
    le_antisymm (y.2.trans (zero_pad false _ _).le) (x.2.trans (main_le false _ _))⟩

theorem tagged_inj (h : Function.Injective A) (k p : ℕ) : Function.Injective (tagged A k p) := by
  intro i j e
  have a : clones A k i = clones A k j := by
    ext r s
    unfold tagged at e
    rw [← Block.left (clones A k) (label p) i r s,← Block.left (clones A k) (label p) j r s,e]
  have x := congrArg (fun M : Mat (d+(p+1)) =>
    M (Fin.natAdd d (0 : Fin (p+1))) (Fin.natAdd d (0 : Fin (p+1)))) e
  simp only [tagged,extend,Matrix.reindex_apply,Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_natAdd,Matrix.fromBlocks_apply₂₂,Matrix.diagonal_apply,
    ite_true] at x
  clear e
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [clones,label,h.eq_iff,← Fin.ext_iff] at x a ⊢ <;> first | exact a | exact x | linarith

theorem tagged_int (h : integral A) (k p : ℕ) : integral (tagged A k p) := by
  apply integral_extend (integral_append h (fun _ => h 1))
  intro i j
  induction i using Fin.addCases <;> simp [label]

def upSlot (u : Slot 2 d) (k p : ℕ) : Slot (2+k) (d+(p+1)) :=
  (Fin.castAdd k u.1,Fin.castAdd (p+1) u.2.1,Fin.castAdd (p+1) u.2.2)

theorem tagged_put (A : Family 2 d) (u : Slot 2 d) (h : u.1 = 0) (t : ℝ) (k p : ℕ) :
    tagged (put A u t) k p = put (tagged A k p) (upSlot u k p) t := by
  have a : put A u t 1 = A 1 := by ext i j; simp [put,Prod.ext_iff,h]
  unfold tagged clones
  rw [a,put_append,put_extend]
  rfl

end Hierarchy
end FeedbackProof
end
