module

public import FeedbackRates.Proofs.RotorOrient

/-!
# Displacement on short rotations and grouping of the columns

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

structure Layout (N n b d : ℕ) where
  row : Fin N → Fin N
  col : Fin N → Fin N
  inj : Function.Injective col
  color : Fin N → ↥(interval d)
  offset : Fin N → Fin N → ℤ
  mem : ∀ i j, offset i j ∈ interval b
  equal : ∀ i j l, color j = color l → offset i j = offset i l
  balance : ∀ i j, ((col j).val:ℤ) - (row i).val =
    (j.val:ℤ) - i.val + n * offset i j

def straight (N n b : ℕ) : Layout N n b 1 where
  row := id
  col := id
  inj := Function.injective_id
  color := fun _ => ⟨0,by simp [interval]⟩
  offset := fun _ _ => 0
  mem := fun _ _ => by simp [interval]
  equal := fun _ _ _ _ => rfl
  balance := fun _ _ => by simp

theorem layout_exists (v : N = n*b) (w : b = m*d) (pn : 0 < n) (pb : 0 < b)
    (u : 1 ≡ c.val [MOD n*m]) (f : Function.Bijective (fun j => c*j))
    {h : Fin N} {l : Fin b} (ah : h.val = n*l.val) (ep : p ∣ m) :
    ∃ F : Layout N n b d, F.row = (fun i => c*i) ∧ F.col = (fun j => c*j+h) ∧
      ((¬ (p:ℤ) ∣ l.val) → ∀ i j, ¬ (p:ℤ) ∣ F.offset i j) := by
  have pm : 0 < m := Nat.pos_of_ne_zero (by intro a; rw [a,Nat.zero_mul] at w; omega)
  have key : N = n*m*d := by rw [v,w,Nat.mul_assoc]
  let : NeZero N := ⟨(v.symm ▸ Nat.mul_pos pn pb).ne'⟩
  let C : Fin N → ↥(interval d) := fun j =>
    ⟨turn c h j (n*m),turn_mem key (Nat.mul_pos pn pm) u h j⟩
  let W (i j : Fin N) : ℤ := (l.val:ℤ)+m*((C j).val-turn c 0 i (n*m))
  have s (i j : Fin N) : ((c*j+h).val:ℤ) - (c*i).val =
      (j.val:ℤ) - i.val + n*W i j := by
    have a := turn_eq key u 0 i
    rw [add_zero,Fin.val_zero,Nat.cast_zero,add_zero,Nat.cast_mul] at a
    have e := turn_eq key u h j
    rw [ah,Nat.cast_mul,Nat.cast_mul] at e
    rw [a,e]
    dsimp [W,C]
    ring
  have z (i j : Fin N) : W i j ∈ interval b := by
    have t := s i j
    have k := (c*j+h).isLt
    have a := (c*i).isLt
    have k' : (0:ℤ) ≤ (c*j+h).val := by positivity
    have a' : (0:ℤ) ≤ (c*i).val := by positivity
    apply in_interval v pn <;> omega
  refine ⟨⟨fun i => c*i,fun j => c*j+h, fun _ _ e => f.1 (add_right_cancel e),C,W,z,
    fun i j l a => by dsimp [W]; rw [a],s⟩,rfl,rfl,fun r i j t => r ?_⟩
  have y : (p:ℤ) ∣ m := by exact_mod_cast ep
  exact (dvd_add_left (dvd_mul_of_dvd_left y ((C j).val - turn c 0 i (n*m)))).mp t

def Layout.bad (F : Layout N n b d) (δ : ℝ) :=
  Finset.univ.filter fun j => F.col j ∈ boundary N δ

theorem Layout.card_bad (F : Layout N n b d) (δ : ℝ) :
    (F.bad δ).card ≤ 2*⌈δ*N⌉₊ :=
  (Finset.card_le_card_of_injOn F.col (fun _ h => (Finset.mem_filter.mp h).2)
    F.inj.injOn).trans (count _ _)

def center (t : ℝ) (l : ℤ) := (l:ℂ) + (t:ℂ)/theta

theorem Layout.coord (F : Layout N n b d) (x : ℝ) (i j : Fin N) :
    ((F.col j).val:ℂ) + ((n:ℝ)*x:ℝ)/theta =
      ((j.val:ℂ) + (F.row i).val - i.val) + (n:ℂ)*center x (F.offset i j) := by
  have h := congrArg (fun z : ℤ => (z:ℂ)) (F.balance i j)
  unfold center
  push_cast at h ⊢
  linear_combination h

end Kummer.Clock.Rotor
end FeedbackProof
end
