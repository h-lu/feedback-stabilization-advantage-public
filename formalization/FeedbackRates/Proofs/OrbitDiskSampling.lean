module

public import FeedbackRates.Proofs.OrbitDiskInteger

/-!
# Specializing a common ratio together with the two base logarithms and the period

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

theorem on_line (h : ∀ i, controlled (F i) D H) (g : G) (n : ℕ)
    (f : ℂ → μ → ℂ) (p : ℂ → ℂ)
    (e : ∀ z i, f z i = f 0 i+(f 1 i-f 0 i)*z)
    (v : ∀ z, p z = p 0+(p 1-p 0)*z)
    (z : ℂ) (l : ∀ k : ℕ, k ≤ Fintype.card κ * (n+D) →
      (approx F g (p k) n (f k)).rank ≤ W) :
    (approx F g (p z) n (f z)).rank ≤ W := by
  obtain ⟨k,y,t⟩ := sample_line F h g n (p 0) (p 1-p 0) (f 0)
    (fun i => f 1 i-f 0 i) z
  rw [← v,← v,← funext (e z),← funext (e k)] at t
  exact t.trans (l k y)

theorem interpolated (h : ∀ i, controlled (F i) D H) (e : limits F a u D n W)
    (g : G) (x y z v : ℂ) : (approx F g x n (linear a u x y z v)).rank ≤ W := by
  apply on_line h g n (fun w => linear a u x y z w) (fun _ => x)
    (by intros; unfold linear; ring) (by intros; ring) v
  intro V hv
  apply on_line h g n (fun w => linear a u x y w V) (fun _ => x)
    (by intros; unfold linear; ring) (by intros; ring) z
  intro Z hz
  apply on_line h g n (fun w => linear a u x w Z V) (fun _ => x)
    (by intros; unfold linear; ring) (by intros; ring) y
  intro Y hy
  apply on_line h g n (fun w => linear a u w Y Z V) (fun w => w)
    (by intros; unfold linear; ring) (by intros; ring) x
  intro X hx
  exact all_samples e g hx hy hz hv
end Kummer.OrbitDisk
end FeedbackProof
end
