module

public import FeedbackRates.Proofs.FiberTolerance

/-!
# Uniform asymptotic estimates and change of the sampling parameter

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

namespace Transfer
open Matrix Estimate Clock
variable {Ω : Type} {B Y K δ ε : ℝ}


abbrev Family (Ω : Type) := ∀ n : ℕ, Ω → Sq ℂ n
abbrev Data := ∀ n : ℕ, Sq A n
abbrev observed (a : ∀ _ : ℕ, Ω → G) (Z : Data) : Family Ω :=
  fun n u => conjugate (Z n) (a n u)
def ordinary : ∀ _ : ℕ, G → G := fun _ g => g

def mild (X : Family Ω) :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ n : ℕ in atTop, ∀ ω, limitOn (X n ω) (exp (L*n))

def priced (Z : Data) :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ n : ℕ in atTop, controlled (Z n) (L*n)

def negligible (X : Family Ω) :=
  ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ ω, atCost B ε (X n ω)

variable {X U V W : Family Ω} {Z T : Data} {a : ∀ _ : ℕ, Ω → G}

theorem mild.sub (v : mild U) (w : mild V) : mild (U-V) := by
  obtain ⟨B,b,h⟩ := v
  obtain ⟨K,k,g⟩ := w
  refine ⟨max B K + 1,by positivity,?_⟩
  filter_upwards [h,g,eventually_gt_atTop 0] with n y f p
  exact fun ω => ((y ω).sub (f ω)).mono (sum_bound p B K)

theorem mild.mul (v : mild U) (w : mild V) : mild (U*V) := by
  obtain ⟨B,b,h⟩ := v
  obtain ⟨K,k,g⟩ := w
  refine ⟨B+K+1,by positivity,?_⟩
  filter_upwards [h,g] with n y f
  exact fun ω => ((y ω).mul (f ω) (by positivity)).mono (times_bound n B K)

theorem priced.observed (h : priced Z) (a : ∀ _ : ℕ, Ω → G) : mild (observed a Z) := by
  obtain ⟨B,b,p⟩ := h
  refine ⟨B,b,?_⟩
  filter_upwards [p] with n w
  exact fun ω => w.2 (a n ω)

theorem priced.mul (v : priced Z) (w : priced T) : priced (Z*T) := by
  obtain ⟨B,b,h⟩ := v
  obtain ⟨K,k,g⟩ := w
  refine ⟨B+K+1,by positivity,?_⟩
  filter_upwards [h,g] with n y f
  exact priced_mul y f

theorem priced.sub (v : priced Z) (w : priced T) : priced (Z-T) := by
  obtain ⟨B,b,h⟩ := v
  obtain ⟨K,k,g⟩ := w
  refine ⟨B+K+1,by positivity,?_⟩
  filter_upwards [h,g,eventually_gt_atTop 0] with n y f p
  exact priced_sub p b k y f

theorem negligible.zero : negligible (0 : Family Ω) :=
  fun _ _ _ h => Eventually.of_forall fun _ _ => atCost.zero h.le

theorem negligible.neg (u : negligible U) : negligible (-U) := by
  intro B b ε e
  filter_upwards [u B b ε e] with n l
  exact fun ω => (l ω).neg

theorem negligible.add (u : negligible U) (v : negligible V) : negligible (U+V) := by
  intro B b ε e
  filter_upwards [eventually_gt_atTop 0,u (B+1) (by positivity) (ε/2) (by positivity),
    v (B+1) (by positivity) (ε/2) (by positivity)] with n p l r
  intro ω
  exact ((l ω).add p (r ω)).mono le_rfl (by linarith)

theorem negligible.sub (u : negligible U) (v : negligible V) : negligible (U-V) := by
  rw [sub_eq_add_neg]
  exact u.add v.neg

theorem negligible.mul_left (u : negligible U) (v : mild V) : negligible (V*U) := by
  intro B b ε e
  obtain ⟨K,k,j⟩ := v
  filter_upwards [j,u (B+K+1) (by positivity) ε e] with n p l
  exact fun ω => (l ω).mul_left (p ω)

theorem negligible.mul_right (u : negligible U) (v : mild V) : negligible (U*V) := by
  intro B b ε e
  obtain ⟨K,k,j⟩ := v
  filter_upwards [j,u (B+K+1) (by positivity) ε e] with n p l
  exact fun ω => (l ω).mul_right (p ω)

theorem negligible.restrict (u : negligible U) {Ω' : Type} (π : ∀ _ : ℕ, Ω' → Ω) :
    negligible (fun n w => U n (π n w)) := by
  intro B b ε e
  filter_upwards [u B b ε e] with n l
  exact fun ω => l (π n ω)

end Transfer
end Kummer
end FeedbackProof
end
