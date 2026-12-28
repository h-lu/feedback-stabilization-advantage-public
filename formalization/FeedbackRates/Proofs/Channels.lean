module

public import FeedbackRates.Proofs.SimpleTensor
public import FeedbackRates.Proofs.PlanarBundle

/-!
# Event and planar instructions on a uniform six-dimensional block

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Stack
variable {S I J : Type} {n h t p l : ℕ}

namespace Bundle

open Hist
variable {γ : ℝ} (B : Bundle m h γ) (K : Kit h)

abbrev Axis (k : ℕ) := Fin (2*k+1)

def residue (j : ℕ) : Fin (2*(B.p+1)) := ⟨j % (2*(B.p+1)),Nat.mod_lt _ (by omega)⟩

def event (e : ℕ) : B.Instr → Mat 3
  | .inl i => K.alphabet (K.M e) i
  | .inr _ => 1

def plane (j : ℕ) : B.Instr → Mat 2
  | .inl _ => 1
  | .inr (u,i) => if j % 2 = 1 ∧ B.residue j = u then B.D i else 1

def block (z : Axis k → ℕ) (j : Axis k) (i : B.Instr) : Mat (3*2) :=
  tensor (B.event K (z j) i) (B.plane j.val i)

theorem on_simple (z : Axis k → ℕ) (j : Axis k) (x : Vec 3) (y : Vec 2) (w : List B.Instr) :
    (play (B.block K z j) w).mulVec (simple x y) =
      simple ((play (B.event K (z j)) w).mulVec x)
        ((play (B.plane j.val) w).mulVec y) := by
  induction w generalizing x y with
  | nil => simp [play]
  | cons i w ih => rw [play,play,play,← Matrix.mulVec_mulVec,block,tensor_act,ih,
      Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]

theorem event_word (e : ℕ) (v : List B.Instr) :
    ∃ w : Word (h+1), play (B.event K e) v = prod (K.alphabet (K.M e)) w := by
  induction v with
  | nil => exact ⟨[],rfl⟩
  | cons i v ih =>
    obtain ⟨w,g⟩ := ih
    cases i with
    | inl i => exact ⟨i::w,by rw [play,g,prod_cons];rfl⟩
    | inr _ => exact ⟨w,by rw [play,g,event,Matrix.mul_one]⟩

theorem plane_word (j : ℕ) (v : List B.Instr) :
    ∃ w : Word B.n, play (B.plane j) v = prod B.D w := by
  induction v with
  | nil => exact ⟨[],rfl⟩
  | cons i v ih =>
    obtain ⟨w,g⟩ := ih
    cases i with
    | inl i => exact ⟨w,by rw [play,g,plane,Matrix.mul_one]⟩
    | inr i =>
      obtain ⟨u,i⟩ := i
      rw [play,g,plane]
      split
      · exact ⟨i::w,by rw [prod_cons]⟩
      exact ⟨w,Matrix.mul_one _⟩

theorem event_survives (rep : K.represents (fun e _ => halt e))
    {e : ℕ} (a : ¬ halt e) (v : List B.Instr) :
    1 ≤ ‖(play (B.event K e) v).mulVec K.u‖ := by
  obtain ⟨w,g⟩ := B.event_word K e v
  have b : ∀ i, K.alphabet (K.M e) i = 1 ∨ K.alphabet (K.M e) i = K.projection ∨
      ∃ j, K.alphabet (K.M e) i = K.M e j := by
    intro i
    induction i using Fin.lastCases with
    | last => exact Or.inr (Or.inl (Fin.snoc_last _ _))
    | cast j => exact Or.inr (Or.inr ⟨j,Fin.snoc_castSucc _ _ _⟩)
  rw [g]
  exact le_of_not_gt (fun l => K.alive ((K.event rep).2 a) b w
    (small_lattice (lattice_prod (K.alphabet_int (K.integral_M e)) K.iu w) l))

theorem plane_survives (j : ℕ) (v : List B.Instr) :
    ∃ y : Vec 2, ‖y‖ = 1 ∧ 1 ≤ ‖(play (B.plane j) v).mulVec y‖ := by
  obtain ⟨w,g⟩ := B.plane_word j v
  obtain ⟨x,a,b⟩ := (pi_norm.op_max (prod B.D w)).1
  rw [g]
  exact ⟨x,a,(B.floor w).trans b.le⟩

theorem plane_even {j : ℕ} (h : j % 2 = 0) (v : List B.Instr) :
    play (B.plane j) v = 1 := by
  induction v with
  | nil => rfl
  | cons i v ih => cases i <;> simp [play,ih,plane,h]

end Bundle

end Stack
end FeedbackProof
end
