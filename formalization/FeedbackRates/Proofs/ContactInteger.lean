module

public import FeedbackRates.Proofs.ContactReconstruction

/-!
# Tests with integer input arrays and rational output sums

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


open LogTest
variable {q : Query} {d : Point n → ℤ}

def times (w : ι → Cell) (d : ι → ℤ) (e : ℕ) (i : ι) := d i * (w i 3:ℤ)^e

def admissible (n : ℕ) (d : Point n → ℤ) :=
  d ≠ 0 ∧ (∀ i, (d i).natAbs ≤ 4^(side n)) ∧
    ∀ e < 2*thin n, cancellations (lattice n) (high n) (times (lattice n) d e)

theorem admissible.real (h : admissible n d) :
    valid n (fun i => (d i:ℝ)) := by
  refine ⟨?_,fun i => Zval.cast _,?_,fun e l => ?_⟩
  · intro f
    exact h.1 (funext fun i => Int.cast_eq_zero.mp (show (d i:ℝ) = 0 from congrFun f i))
  · intro i
    have b := (two_bounds (side n)).2
    apply le_trans _ b
    rw [← Int.cast_abs,← Nat.cast_natAbs]
    exact_mod_cast h.2.1 i
  simpa [moments,times,weight] using cancellations.real.mp (h.2.2 e l)

theorem integral (p : 61441 ≤ n) : ∃ d, admissible n d := by
  obtain ⟨c,e,z,l,r⟩ := arrays p
  unfold Zval at z
  choose d v using z
  have y : c = fun i => (d i:ℝ) := funext v
  rw [y] at e r l
  refine ⟨d,?_,?_,fun k h => cancellations.real.mpr ?_⟩
  · intro f
    exact e (funext fun i => by simp [f])
  · intro i
    have b := (l i).trans (two_bounds (side n)).1
    rw [← Int.cast_abs,← Nat.cast_natAbs] at b
    exact_mod_cast b
  simpa [moments,times,weight] using r k h

def accepts (q : Query) (n : ℕ) (d : Point n → ℤ) (L R : ℕ) :=
  ∀ e < R, reads q (lattice n) (times (lattice n) d e) L

def measured (q : Query) (n : ℕ) (L R : ℕ) :=
  ∀ d, admissible n d → accepts q n d L R

theorem computational (h : queryData q) :
    accepts q n d L R ↔
      depth (lattice n) (shift (lattice n) (fun i => (d i:ℝ)) (table q)) L R := by
  unfold accepts depth
  refine forall_congr' fun e => forall_congr' fun _ => ?_
  rw [reads.real,tests]
  simp [moments,times,weight,shift,table.eval h,mul_right_comm]

theorem rejected (h : queryData q) (b : admissible n d) :
    ¬ accepts q n d (3*side n) (side n) := by
  intro e
  have m := reconstruct ((computational h).mp e)
  apply b.1
  funext i
  have y := congrFun m i
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp y).resolve_right (Real.exp_pos _).ne')

end Contact
end LogMatrix.Patch
end FeedbackProof
end
