module

public import FeedbackRates.Proofs.SieveOrbit

/-!
# Shattering radical restrictions on arbitrary finite-index cosets

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Clock
open Matrix Estimate Window Window.Fourier
variable {B K Y R δ σ ρ : ℝ} {u v : ℂ}

namespace Sieve
open Polynomial
variable {a b L p : ℕ} {ι : Type} [Fintype ι] {α β : ℂ}

variable {S : Set (Fin N)} {M U W : Matrix (Fin N) (Fin N) ℂ}
  {ε η : ℝ} {g : G} {c : Fin N} {h : ι → Fin N}
variable {r : ι → A} {t : ι → ℝ} {l : ι → Fin b} {q : Shape ι}
variable {τ : Type} [Fintype τ] {P : τ → Piece} {J : Set (ι → Fin b)}
variable {E : ℝ} {e : ι → Bool} {Z : Matrix (Fin N) (Fin N) A}
variable {H : Subgroup G} {f : G}

def separates (F : Orbit H D b N r) (m : ℕ) (η σ : ℝ) :=
  ∀ (f : G) (J : Set (Grid ι D b)),
    ∃ Z : Matrix (Fin N) (Fin N) A, controlled Z (η*N) ∧
      (∀ i, pattern (conjugate Z (F.sample i * f)) (allowance N m) (exp (-(σ*N))) (i ∈ J)) ∧
      (∀ i, i ∉ J → N ≤ Z.rank + allowance N m)

omit [Fintype ι] in
theorem on_orbit (d : 0 < n) (p : 0 < b) (u : marked b t r)
    (w : ∀ J : Set (ι → Fin b), realizes t J m (n*b) η σ)
    (F : Orbit H D b (n*b) r) : separates F m η σ := by
  intro f J
  obtain ⟨z,o,a⟩ := primitive_lift (Nat.mul_pos d p)
  obtain ⟨c,x,_⟩ := label_exists (Nat.mul_pos d p) o f
  choose L l using fun i => pick p u (F.sample i * f)
  have e (i) : L i ∈ L '' J ↔ i ∈ J := by
    refine ⟨fun ⟨j,y,h⟩ => ?_,fun y => ⟨i,y,rfl⟩⟩
    exact (orbit_unique F u f (h ▸ l j) (l i)) ▸ y
  obtain ⟨Z,v,y⟩ := w (L '' J) z o r u c
  have g (i) := y _ (orbit_face F a x i) _ (l i)
  simp only [e] at g
  refine ⟨Z,v,g,fun i j => ?_⟩
  have k := (g i).exact (Real.exp_pos _).le j
  rwa [conjugate_rank] at k

theorem shatter (q : Shape ι) (h : covers q) (a : ∀ i, rationalExp (t i))
    (u : LinearIndependent ℚ t) (d : q.quad t = 0) (m : ℕ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ H : Subgroup G, H.FiniteIndex →
      ∃ D : ℕ, 0 < D ∧ ∀ η : ℝ, 0 < η → ∀ᶠ b : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
        ∃ (r : ι → A) (F : Orbit H D b (n*b) r), marked b t r ∧ separates F m η σ := by
  obtain ⟨s,k,w⟩ := arbitrary q h a u d m
  refine ⟨s,k,fun H i => ?_⟩
  obtain ⟨D,p,v⟩ := stable a u H
  refine ⟨D,p,fun η ε => ?_⟩
  filter_upwards [eventually_gt_atTop 0,w η ε] with b j y
  filter_upwards [eventually_gt_atTop 0,y] with n g x
  obtain ⟨r,m⟩ := marking j a
  obtain ⟨F⟩ := orbit_at g j p m a (H:=H) (v (Nat.mul_pos g j))
  exact ⟨r,F,m,on_orbit g j m x F⟩

end Sieve
end Clock

end Kummer
end FeedbackProof
end
