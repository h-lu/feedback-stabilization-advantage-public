module

public import FeedbackRates.Proofs.OrbitDiskTotals

/-!
# An integer budget for the test on a logarithmic table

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


def small (F : Matrix ι κ A[X]) (D h : ℕ) :=
  (∀ i j, entire (F i j)) ∧ (∀ i j, (F i j).natDegree ≤ D) ∧
    ∀ (g : G) i j k, ‖included g ((F i j).coeff k)‖ ≤ 2^h

def fits (C₀ m D j V H U N : ℕ) :=
  2*(N+1) ≤ 2^m ∧ V+2*U+H+D*(3+C₀)+2+m ≤ D+j

theorem binary (h : ℕ) : (2:ℝ)^h ≤ exp h := by
  rw [show (h:ℝ) = h*1 by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _

omit [Fintype ι] [Fintype κ] in
theorem small.control {Z : Matrix ι κ A[X]} {L : ℕ} (v : small Z D L) :
    controlled Z D L :=
  ⟨v.1,v.2.1,fun _ _ _ _ => (v.2.2 _ _ _ _).trans (binary _)⟩

theorem positive (x : ℝ) (V U H D : ℕ) : 0 ≤ bill x V U H D := by
  unfold bill heightCost Cluster.charge
  positivity

theorem fits.bound {V U H : ℕ}
    (v : fits C₀ m D j V H U N) (q : |x| ≤ C₀) :
    Cluster.score (bill x V U H D) N ≤ D+(j:ℝ) := by
  have l : log (2*(N+1:ℝ)) ≤ m :=
    (Real.log_le_iff_le_exp (by positivity)).mpr
      ((show 2*((N:ℝ)+1) ≤ 2^m by exact_mod_cast v.1).trans (binary _))
  have s := (Nat.cast_le (α:=ℝ)).mpr v.2
  push_cast at s
  unfold Cluster.score bill heightCost Cluster.charge
  linarith only [s,l,mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) D)]

def outputRank (F : μ → Matrix ι κ A[X]) (c : μ → A) (k : ℕ) :=
  (combine F 1 k (included 1 ∘ c)).rank

def testsAt (Q : Shape ρ) (C₀ m D j : ℕ) (ζ : A) (y : ρ → A) (b : ℕ) [NeZero b] :=
  ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : μ → Cell)
    (ℓ : μ → Fin b) (F : μ → Matrix ι κ A[X]) (plans : Label ρ b → Choice μ)
    (d V H R k : ℕ), let N := outputRank F (nodes ζ y (chart Q a) ℓ) k
    (∀ i l, chart Q a i l ≤ d*b) → Fintype.card μ ≤ 2^V →
    (∀ i, small (F i) D H) → (∀ i, allowed F a Q ℓ i D (plans i)) →
    fits C₀ R D j V H (d*C₀) N → obeys plans m D j (d*C₀) N

theorem tested (t : f Q.a ≠ 0) (z : Q.quad f = 0)
    (pm : 0 < m) (u : valid (ratio Q f) m D j)
    (c : Estimate.cost f C₀) (p : marked b f y) (e : (ζ:ℂ) = primitive b)
    {ψ : (ρ → Fin b) → G} (o : Transfer.Batch b y ψ) (q : |ratio Q f| ≤ C₀) :
    testsAt Q C₀ m D j ζ y b := by
  intro ι κ μ _ _ _ a ℓ F plans d V H R k N l h y' t' v
  exact total t z pm u c p e o l
    ((show (Fintype.card μ:ℝ) ≤ 2^V by exact_mod_cast h).trans (binary _))
    (fun i => (y' i).control) t' 1 k (positive _ _ _ _ _) (v.bound q)
end Kummer.OrbitDisk
end FeedbackProof
end
