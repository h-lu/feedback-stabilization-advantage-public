module

public import FeedbackRates.Proofs.DividedDivisibility

/-!
# Bounding coefficients in both bidegrees at once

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

namespace Contact
open Polynomial
variable {L J e j k r u y : ℕ} {α M σ W V ρ A E : ℝ} {a : ι → ℤ}

namespace Divided
variable {p G D : ℕ}

def boxBound (P : Plane) (j : ℕ) (M : ℝ) :=
  ∀ u v : ℕ, |(part P u v:ℝ)| ≤ M ∧ (j < u ∨ j < v → part P u v = 0)

variable {P Q : Plane}

theorem boxBound.add (h : boxBound P j M) (k : boxBound Q j E) : boxBound (P+Q) j (M+E) := by
  intro u v
  have t : part (P+Q) u v = part P u v + part Q u v := by simp [part]
  rw [t,Int.cast_add]
  exact ⟨(abs_add_le ..).trans (add_le_add (h u v).1 (k u v).1),fun a => by
    rw [(h u v).2 a,(k u v).2 a,zero_add]⟩

theorem boxBound.scalar (h : boxBound P j M) (k : n ≤ T) :
    boxBound (P*n) j (M*T) := by
  intro u v
  have t : part (P*n) u v = part P u v * n := by
    rw [part,coeff_mul_natCast,coeff_mul_natCast,part]
  rw [t,Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast]
  exact ⟨mul_le_mul (h u v).1 (Nat.cast_le.mpr k) (by positivity)
    ((abs_nonneg _).trans (h u v).1),fun a => by rw [(h u v).2 a,zero_mul]⟩

theorem boxBound.raise (h : boxBound P j M) : boxBound P (j+1) M :=
  fun u v => ⟨(h u v).1,fun a => (h u v).2 (by omega)⟩

theorem boxBound.shift (h : boxBound P j M) (v : Plane) (e : v = fst ∨ v = snd) :
    boxBound (P*v) (j+1) M := by
  have b := (abs_nonneg _).trans (h 0 0).1
  intro u y
  rcases e with rfl | rfl
  · cases u with
    | zero => simpa only [part,fst,coeff_mul_C,coeff_mul_X_zero,Int.cast_zero,
        abs_zero,implies_true,and_true] using b
    | succ u =>
      rw [part,fst,coeff_mul_C,coeff_mul_X]
      exact ⟨(h u y).1,fun m => (h u y).2 (by omega)⟩
  cases y with
  | zero => simpa only [part,snd,coeff_mul_X_zero,coeff_zero,Int.cast_zero,
      abs_zero,implies_true,and_true] using b
  | succ y =>
    rw [part,snd,coeff_mul_X]
    exact ⟨(h u y).1,fun m => (h u y).2 (by omega)⟩

theorem boxBound.twice (h : boxBound P j M) : boxBound (P*fst*snd) (j+1) M := by
  have b := (abs_nonneg _).trans (h 0 0).1
  intro u v
  rw [part,snd,fst]
  cases v with
  | zero => simp only [coeff_mul_X_zero,coeff_zero,Int.cast_zero,abs_zero,
      b,implies_true,and_self]
  | succ v =>
    rw [coeff_mul_X,coeff_mul_C]
    cases u with
    | zero => simp only [coeff_mul_X_zero,Int.cast_zero,abs_zero,b,implies_true,and_self]
    | succ u =>
      rw [coeff_mul_X]
      exact ⟨(h u v).1,fun m => (h u v).2 (by omega)⟩

theorem boxBound.more (h : boxBound P j M) {b : Cell} (u : box T b) :
    boxBound (P * lin b fst snd) (j+1) (M*(4*T)) := by
  convert ((h.scalar (u 0)).raise.add ((h.scalar (u 1)).shift fst (Or.inl rfl))).add
    (((h.scalar (u 2)).shift snd (Or.inr rfl)).add (h.scalar (u 3)).twice) using 1
  · unfold lin
    ring
  ring
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
