module

public import FeedbackRates.Proofs.OrbitDiskCoordinates

/-!
# The usable precision of a finite test at one orientation and one system of shifts

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer.OrbitDisk
open Matrix Estimate Polynomial LogMatrix Spectrum
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} {D N n m : ℕ} {B H K Y E x r : ℝ}
variable {L : Subgroup G} {g : G} {p q : A[X]} {z w : ℂ} {l : Level}


open LogMatrix.GlobalJet (trunc trunc_tail)
variable {μ : Type} [Fintype μ] {U V σ R : ℝ} {j b : ℕ}
variable {F : μ → Matrix ι κ A[X]} {c : μ → A} {t : μ → ℂ}
open Patch (Cell)
variable [Fintype ι] [Fintype κ]
variable {a : μ → Cell} {u : μ → ℤ} {W : ℕ}
open GlobalJet (Label Choice branch reads lifts nodes)
variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] [NeZero b]
  {Q : Shape ρ} {f : ρ → ℝ} {y : ρ → A} {ζ : A} {ℓ : μ → Fin b} {v : μ → ρ → ℕ}
  {ε : Label ρ b} {h : Choice μ} {C₀ : ℕ}

def allowed (F : μ → Matrix ι κ A[X]) (a : μ → Cell) (Q : Shape ρ)
    (ℓ : μ → Fin b) (ε : Label ρ b) (D : ℕ) (h : Choice μ) :=
  GlobalJet.lifts (chart Q a) ℓ ε h.lift h.height ∧ limits F a h.lift D h.order h.bound

def cap (m D j : ℕ) := 64*m^2*D*(D+j)

def points (m D j U : ℕ) (h : Choice μ) := min (cap m D j) (h.bonus U - h.charge U)

omit [Fintype μ] in
theorem cap_bound (m D j U : ℕ) (h : Choice μ) :
    (points m D j U h:ℝ) ≤ Cluster.accuracy m D j :=
  (Nat.cast_le.mpr (min_le_left _ _)).trans_eq (by unfold cap Cluster.accuracy; push_cast; rfl)

omit [Fintype μ] in
theorem points_le {U : ℕ} (p : 0 < points m D j U h) :
    (points m D j U h:ℝ) ≤ (h.exponent:ℝ)*h.order + U -
      exp h.exponent * (U+8*(h.height:ℝ)) := by
  have l := (min_le_right (cap m D j) (h.bonus U - h.charge U))
  have y := lt_of_lt_of_le p l
  have w : h.charge U ≤ h.bonus U := by omega
  refine ((Nat.cast_le (α:=ℝ)).mpr l).trans ?_
  rw [Nat.cast_sub w]
  unfold Choice.charge Choice.bonus
  push_cast
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_right (Patch.two_bounds h.exponent).1
    (by positivity))

theorem usable (w : ∀ i, controlled (F i) D H)
    (p : marked b f y) (c : Estimate.cost f C₀) (e : (ζ:ℂ) = primitive b)
    (t : f Q.a ≠ 0) (z : Q.quad f = 0) (d' : ∀ i j, chart Q a i j ≤ d*b)
    (h' : allowed F a Q ℓ ε D h) (u : reads ζ y g ε) (i : 0 < points m D j (d*C₀) h) :
    admissible F g (nodes ζ y (chart Q a) ℓ) (ratio Q f) (d*C₀:ℕ)
      (points m D j (d*C₀) h) h.bound := by
  refine ⟨fun i => branch b (pairing b f (chart Q a i)) (h.lift i), h.order,
    ((d*C₀:ℕ):ℝ)+8*(h.height:ℝ), h.exponent,?_,?_,Nat.cast_nonneg _,points_le i,?_⟩
  · intro l
    rw [GlobalJet.read_node e p u]
    exact (GlobalJet.branch_exp _ (h'.1 l).2).symm
  · intro l
    exact GlobalJet.branch_size (by rw [Nat.cast_mul]; exact pair_bound (NeZero.pos b) c (d' l))
      (h'.1 l).1
  rw [coordinate a h.lift t z]
  exact interpolated w h'.2 _ _ _ _ _
end Kummer.OrbitDisk
end FeedbackProof
end
