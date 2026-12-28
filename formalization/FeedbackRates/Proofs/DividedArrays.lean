module

public import FeedbackRates.Proofs.DividedBinomials

/-!
# Integral arrays of linear depth in both directions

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

open Real (sqrt)
variable {g C : ℕ}

def permitted (T C n : ℕ) (a : Grid T → ℤ) :=
  a ≠ 0 ∧ (∀ i, (a i).natAbs ≤ 4^(4*T)) ∧
    ∀ e < 4*n+1, cancellations (cells T) (C*T+4*n) (times (cells T) a e)

variable {a : Grid T → ℤ}

theorem test_integral :
    (∀ e < R, cancellations (cells T) L (times (cells T) a e)) ↔
      depth (cells T) (fun i => (a i:ℝ)) L R := by
  unfold depth
  exact forall_congr' fun e => forall_congr' fun _ => by
    rw [cancellations.real]
    simp only [moments,times,weight,Int.cast_mul,Int.cast_pow,Int.cast_natCast]

theorem permitted.bound (h : permitted T C n a) (i : Grid T) :
    |(a i:ℝ)| ≤ exp (8*T) := by
  have u := (two_bounds (4*T)).2
  push_cast at u
  rw [← mul_assoc] at u
  norm_num at u
  apply le_trans _ u
  rw [← Int.cast_abs,← Nat.cast_natAbs]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using Nat.cast_le (α:=ℝ) |>.mpr (h.2.1 i)

theorem nonempty (v : 24576*C^5 < g) (l : 9 ≤ C) (z : 0 < n) (s : T = g^2*n) :
    ∃ a, permitted T C n a := by
  have q : 0 < g := by omega
  have e : 0 < T := by rw [s]; positivity
  obtain ⟨a,m,y,d⟩ := select v (by omega) z s
  refine ⟨a,m,fun i => ?_,test_integral.mpr ?_⟩
  · have b := (two_bounds (4*T)).1
    rw [Nat.cast_mul,Nat.cast_ofNat] at b
    have v' := (y i).trans b
    rw [← Int.cast_abs,← Nat.cast_natAbs] at v'
    exact_mod_cast v'
  apply restrict (rectangle (e:=4*n) (j:=C*T+4*n) d ?_) (Nat.le_succ _) le_rfl
  have u : n ≤ T := s ▸ Nat.le_mul_of_pos_left n (by positivity : 0 < g^2)
  have b := Nat.mul_le_mul_right T l
  rw [show g^2*(4*n) = 4*T by rw [s]; ring]
  linarith
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
