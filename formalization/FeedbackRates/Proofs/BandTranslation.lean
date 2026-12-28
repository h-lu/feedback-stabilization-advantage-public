module

public import FeedbackRates.Proofs.BandDirection

/-!
# Short polynomial readouts at a prescribed Kummer translation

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

namespace Band
open Matrix Estimate
variable {X τ υ : Type} {H L : Subgroup G} {B K Y R C δ σ : ℝ}

variable [Fintype ι] {a : ι → ℤ} {s : Finset X} {w : X → ι → ℤ}

variable [DecidableEq ι] {q : Shape ι} {Δ : Type} [Fintype Δ]

variable [DecidableEq Δ] [Fintype τ] {I J : τ → Type}
  [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]

def tensor (q : Shape ι) (r : ι → A) (x : Δ → Grid n) := ∏ j, powers r (symbol q (x j))

def errorSize (ι Δ : Type) [Fintype ι] [Fintype Δ] [DecidableEq Δ] (n m : ℕ) :=
  2*(Fintype.card ι * (Fintype.card (Δ → Grid n):ℝ) / (m:ℝ)^2)

def bounds (q : Shape ι) (t : ι → ℝ) (r : ι → A) (k m : ℕ)
    (h : ι → ℕ) (g : G) (Z : Probe (Δ → Grid n) κ υ) [Fintype υ] :=
  (1-1/(m:ℝ))*((Z.apply (tensor q r)).rank:ℝ) ≤
    (Z.view g (model q t k h)).rank + errorSize ι Δ n m

theorem translates {h : ι → ℕ} [H.FiniteIndex] (c : realizes H n r h)
    {Z : (i : τ) → Probe (Δ → Grid n) (I i) (J i)}
    (p : 0 < n) (pm : 0 < m) (e : marked n t r) (b : height t C) (u : LinearIndependent ℚ t)
    (y : q.quad t = 0) (l : ∀ i, (Z i).bounded B) (v : 0 ≤ B)
    (d : degree (lock H n r) (Fintype.card τ) (4*n) m B C * Window.width (Fintype.card Δ) ≤ k) :
    ∃ g : G, g ∈ H ∧ sends n r h g ∧ ∀ i, bounds q t r k m h g (Z i) := by
  let : NeZero n := ⟨p.ne'⟩
  have := (lock_index H e).1
  obtain ⟨a,f⟩ := packet c
  obtain ⟨g,hg,j⟩ := products a p (by positivity : 0 < 4*n) pm e b
    (fun _ => grid_balanced q n) l v d
  obtain ⟨m,g'⟩ := f g hg
  refine ⟨g,m,g',fun i => ?_⟩
  have o := j i
  rw [factor y u e g'] at o
  exact o

theorem many [H.FiniteIndex] (q : Shape ι) (u : LinearIndependent ℚ t)
    (v : ∀ i, rationalExp (t i)) (y : q.quad t = 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ n m M : ℕ, 0 < n → 0 < m → ∀ B : ℝ, 0 ≤ B →
      ∀ δ : ℝ, 0 < δ → ∃ r : ι → A, marked n t r ∧
        ∀ᶠ d : ℕ in atTop, ∃ k : ℕ, (k:ℝ) ≤ δ*d ∧
          ∀ {I J : Fin M → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)],
          ∀ Z : (i : Fin M) → Probe (Fin d → Grid n) (I i) (J i), (∀ i, (Z i).bounded B) →
          ∀ h : ι → ℕ, ∃ g : G, g ∈ H ∧ sends n r (fun i => D*h i) g ∧
            ∀ i, bounds q t r k m (fun i => D*h i) g (Z i) := by
  obtain ⟨D,p,s⟩ := stable v u H
  obtain ⟨C,b⟩ := exists_height v
  refine ⟨D,p,fun n m M i j B w δ o => ?_⟩
  obtain ⟨r,e⟩ := marking i v
  refine ⟨r,e,?_⟩
  filter_upwards [degree_sublinear (lock H n r) M (4*n) m B C o] with d a
  obtain ⟨k,k₁,k₂⟩ := a
  refine ⟨k,k₂,?_⟩
  intro I J _ _ Z l h
  exact translates (s i e h) i j e b u y l w (by simpa using k₁)

end Band

end Kummer
end FeedbackProof
end
