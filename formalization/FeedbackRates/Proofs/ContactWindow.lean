module

public import FeedbackRates.Proofs.ContactGrowth

/-!
# A common radius and error budget on a sequence of good levels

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


open Spectrum

theorem enough (p : 0 < A) (h : 1 ≤ n)
    (a : 128*(10+2*B)+1 < A)
    (e : 10 + (1+exp (A^2))*B ≤ A*n) :
    charge (level A p n) (order n) (3*side n) (side n) (side n*B) (A^2) <
      A^2 * ((n*side n:ℕ):ℝ) := by
  have y : 0 < (n:ℝ) := by exact_mod_cast h
  have l := levels h
  have f : (order n:ℝ) ≤ side n := by exact_mod_cast l.2.2.1
  have g : 0 < (side n:ℝ) := by exact_mod_cast l.2.2.2.2
  have c : (n:ℝ)^7*(order n:ℝ) = n*side n := by unfold order side; push_cast; ring
  have d := mul_lt_mul_of_pos_right a (show 0 < A*n*(side n:ℝ) by positivity)
  have u := mul_le_mul_of_nonneg_right e g.le
  have m := mul_le_mul_of_nonneg_left f (show 0 ≤ A*n by positivity)
  simp only [charge,level,Nat.cast_mul]
  linarith only [d,u,m,f,congrArg (A * ·) c]

def rises (t : Fin 4 → ℝ) (n : ℕ) :=
  ∀ c : Point n → ℝ, valid n c →
    depth (lattice n) (shift (lattice n) c t) (order n) (thin n)

theorem large (p : 0 < A) (costs : cost B t)
    (u0 : t 0 ≠ 0) (g : cone t)
    (a : 128*(10+2*B)+1 < A)
    (ok : Level.good 128 (level A p n) (t 1/t 0))
    (o : 61441 ≤ n) (width' : 2+|t 1/t 0| ≤ n)
    (e : 10 + (1+exp (A^2))*B ≤ A*n) :
    rises t n := by
  intro c h
  have u : 1 ≤ n := by omega
  have nc : (Fintype.card (Point n):ℝ) ≤ exp (3*side n) := by
    refine (heights u).1.trans (Real.exp_le_exp.mpr ?_)
    linarith only [fits o,Nat.cast_nonneg (α:=ℝ) (side n)]
  exact shifted h.2.2.2 u0 g (sufficient_length u) nc h.2.2.1 h.2.1
    (fun _ => weights o) costs (inside n) (fun _ => width o width') (sq_nonneg A)
    ok (by change 0 < A*n; positivity) (accuracy p n) le_rfl (enough p u a e)

theorem unbounded (costs : cost B t) (u0 : t 0 ≠ 0) (g : cone t)
    (k : Transcendental ℚ (t 1/t 0)) :
    ∃ᶠ n in atTop, rises t n := by
  let A := 128*(10+2*B)+2
  have a : 128*(10+2*B)+1 < A := by unfold A; linarith
  have p : 0 < A := by linarith [costs.1]
  have y : Tendsto (fun n : ℕ => A*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop p
  apply (good p k).mp
  filter_upwards [eventually_ge_atTop 61441,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2+|t 1/t 0|)),
    y.eventually (eventually_ge_atTop (10 + (1+exp (A^2))*B))] with n o v e b
  exact large p costs u0 g a b o v e

end Contact
end LogMatrix.Patch
end FeedbackProof
end
