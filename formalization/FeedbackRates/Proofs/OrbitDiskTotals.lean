module

public import FeedbackRates.Proofs.OrbitDiskBranch

/-!
# Combining the rank savings across independent labels as an integer inequality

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


variable {plans : Label ρ b → Choice μ}

def obeys (plans : Label ρ b → Choice μ) (m D j U N : ℕ) :=
  m * ∑ i, (N-(plans i).bound)*points m D j U (plans i) ≤
    Fintype.card (Label ρ b)*N*cap m D j

omit [Fintype μ] [NeZero b] in
theorem integral_total {U : ℕ} (pm : 0 < m) (e : Equiv.Perm (Label ρ b))
    (h : ∑ i, (↑(N-(plans (e i)).bound):ℝ) * points m D j U (plans (e i)) ≤
      Fintype.card (Label ρ b) * (N:ℝ) * ((m:ℝ)⁻¹ * Cluster.accuracy m D j)) :
    obeys plans m D j U N := by
  rw [mul_left_comm,← div_eq_inv_mul,le_div_iff₀ (by positivity : 0 < (m:ℝ))] at h
  unfold obeys cap
  rw [mul_comm m,← Equiv.sum_comp e (fun a => (N-(plans a).bound)*points m D j U (plans a))]
  unfold Cluster.accuracy at h
  exact_mod_cast h

theorem total (t : f Q.a ≠ 0) (z : Q.quad f = 0)
    (pm : 0 < m) (u : valid (ratio Q f) m D j)
    (c : Estimate.cost f C₀) (p : marked b f y) (e : (ζ:ℂ) = primitive b)
    {ψ : (ρ → Fin b) → G} (o : Transfer.Batch b y ψ)
    (a' : ∀ i l, chart Q a i l ≤ d*b)
    (v : (Fintype.card μ:ℝ) ≤ exp V) (w : ∀ i, controlled (F i) D H)
    (h : ∀ i, allowed F a Q ℓ i D (plans i))
    (i : G) (Y : ℂ) :
    let N := (combine F i Y (included i ∘ nodes ζ y (chart Q a) ℓ)).rank
    let B := bill (ratio Q f) V (d*C₀:ℕ) H D
    0 ≤ B → Cluster.score B N ≤ D+(j:ℝ) → obeys plans m D j (d*C₀) N := by
  intro N B B0 f'
  have z' := Facing.primitive_at (NeZero.pos b) e
  obtain ⟨φ,m'⟩ := GlobalJet.orbit z' o
  obtain ⟨k,k',l,r⟩ := GlobalJet.common (v:=chart Q a) p z' c a' ℓ
  rw [← Nat.cast_mul] at l
  have size' (g i) : ‖included g (nodes ζ y (chart Q a) ℓ i)‖ ≤ exp (↑(d*C₀):ℝ) := by
    rw [Nat.cast_mul]
    exact weight a' p c z' ℓ g i
  obtain ⟨g,t'⟩ := compare u w r k' l v size' B0 φ i Y f'
  obtain ⟨E,j'⟩ := m' g
  refine integral_total pm E (t' (fun i => (plans (E i)).bound)
    (fun i => points m D j (d*C₀) (plans (E i))) (fun _ => Nat.cast_nonneg _)
    (fun _ => cap_bound _ _ _ _ _) ?_)
  intro i y
  exact usable w p c e t z a' (h _) (j' i) (Nat.cast_pos.mp y)
end Kummer.OrbitDisk
end FeedbackProof
end
