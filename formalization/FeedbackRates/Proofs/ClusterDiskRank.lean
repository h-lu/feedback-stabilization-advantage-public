module

public import FeedbackRates.Proofs.ClusterEntries

/-!
# A rank estimate whose relative error is independent of matrix dimensions

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Spectrum
open Real (exp log)
open Polynomial
variable {D n m : ℕ} {p q : ℤ[X]} {P Q : ℂ[X]} {z w : ℂ} {A B H M d x : ℝ}

namespace Cluster
variable {K E : ℝ} {a b : ℂ} {s : Multiset ℂ}

open Matrix Level
open Kummer.Estimate (approximates expense)
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {r : ℝ} {l : Level} {T : Matrix ι κ ℤ[X]}

def budget (r : ℝ) (l : Level) (D N : ℕ) (B : ℝ) :=
  let Y := B + log (2*(N+1:ℝ))
  Y + r * (l.degree*Y + 2*l.height*D)

theorem budget_nonneg (u : 2 ≤ r) (l : Level) (D N : ℕ) (b : 0 ≤ B) :
    0 ≤ budget r l D N B := by
  have h := l.nonneg
  have a := h.trans l.larger
  have k : 0 ≤ log (2*(N+1:ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  unfold budget
  positivity

theorem rank_on_disk (u : 2 ≤ r) (g : good r l x) (k : 0 < l.degree) (b : 0 ≤ B)
    (t : ∀ i j, (T i j).natDegree ≤ D)
    (h : ∀ w : ℂ, ‖w‖ ≤ 1 → ∀ i j, ‖value T w i j‖ ≤ exp B)
    (v : ∀ w : ℂ, ‖w-x‖ ≤ exp (-radius l) → approximates (value T w) B (radius l) n)
    (z : ℂ) :
    ((value T z).rank - (n:ℝ))*radius l ≤
      (value T z).rank * budget r l D (value T z).rank B := by
  let N := (value T z).rank
  have j := radius_pos k
  rcases le_total N n with y|y
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast y)) j.le).trans
      (mul_nonneg (Nat.cast_nonneg _) (budget_nonneg u _ _ _ b))
  obtain ⟨i,f,a⟩ := nonzero_minor T z
  have d : ((T.submatrix i f).det.natDegree:ℝ) ≤ (N:ℝ)*D := by
    have e := det_degree (T.submatrix i f) (D:=D) (fun _ _ => t _ _)
    rw [Fintype.card_fin] at e
    exact_mod_cast e
  have m : ∀ w : ℂ, ‖w‖ ≤ 1 →
      ‖(overC (T.submatrix i f).det).eval w‖ ≤ exp (expense N B) := by
    intro w p
    rw [value_det]
    have e : ∀ a b, ‖value (T.submatrix i f) w a b‖ ≤ exp B := fun _ _ => h w p _ _
    have q := Kummer.Estimate.det_coarse e
    rwa [Fintype.card_fin] at q
  have p : ∀ w : ℂ, ‖w-x‖ ≤ exp (-radius l) →
      ‖(overC (T.submatrix i f).det).eval w‖ ≤ exp (-((↑(N-n))*radius l - expense N B)) := by
    intro w p
    have e := Kummer.Estimate.minor_defect i f (v w p) (d:=N-n) (by change n+(N-n) ≤ N; omega)
    have a := e.det_bound j.le
    rw [Fintype.card_fin] at a
    rw [neg_sub,value_det]
    exact a
  have o := obstacle u g k a d m p
  rw [Nat.cast_sub y] at o
  unfold expense at o
  change ((N:ℝ)-n)*radius l ≤ N * budget r l D N B
  unfold budget
  linarith only [o]

end Cluster

end Spectrum
end LogMatrix
end FeedbackProof
end
