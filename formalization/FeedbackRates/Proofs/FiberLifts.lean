module

public import FeedbackRates.Proofs.FiberFamilies

/-!
# Algebraic representatives for expressions in noncommuting matrices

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

variable {X U V W : Family Ω} {Z T : Data} {a : ∀ _ : ℕ, Ω → G}

structure Lift (a : ∀ _ : ℕ, Ω → G) (Z : Data) (X : Family Ω) : Prop where
  price : priced Z
  grow : mild X
  near : negligible (observed a Z - X)

theorem observed_sub (a : ∀ _ : ℕ, Ω → G) (Z T : Data) :
    observed a (Z-T) = observed a Z - observed a T := by
  funext n ω
  simp only [observed,Pi.sub_apply,conjugate,Matrix.map_sub _ (map_sub _)]

theorem observed_mul (a : ∀ _ : ℕ, Ω → G) (Z T : Data) :
    observed a (Z*T) = observed a Z * observed a T := by
  funext n ω
  simp only [observed,Pi.mul_apply,conjugate,Matrix.map_mul]

theorem Lift.of_price (p : priced Z) (a : ∀ _ : ℕ, Ω → G) :
    Lift a Z (observed a Z) := ⟨p,p.observed a,by rw [sub_self]; exact negligible.zero⟩

theorem Lift.sub (v : Lift a Z U) (w : Lift a T V) : Lift a (Z-T) (U-V) := by
  refine ⟨v.price.sub w.price,v.grow.sub w.grow,?_⟩
  rw [observed_sub,sub_sub_sub_comm]
  exact v.near.sub w.near

theorem Lift.mul (v : Lift a Z U) (w : Lift a T V) : Lift a (Z*T) (U*V) := by
  refine ⟨v.price.mul w.price,v.grow.mul w.grow,?_⟩
  rw [observed_mul,show observed a Z * observed a T - U*V =
        (observed a Z - U)*observed a T + U*(observed a T - V)
      by rw [sub_mul,mul_sub,sub_add_sub_cancel]]
  exact (v.near.mul_right (w.price.observed a)).add (w.near.mul_left v.grow)

theorem Lift.add (v : Lift a Z U) (w : Lift a T V) : Lift a (Z+T) (U+V) := by
  simpa using v.sub ((w.sub w).sub w)

theorem Lift.congr (v : Lift a Z U) (e : ∀ᶠ n : ℕ in atTop, ∀ ω, U n ω = V n ω) :
    Lift a Z V := by
  refine ⟨v.price,?_,?_⟩
  · obtain ⟨K,k,p⟩ := v.grow
    refine ⟨K,k,?_⟩
    filter_upwards [p,e] with _ p j
    exact fun ω => j ω ▸ p ω
  intro B b ε q
  filter_upwards [v.near B b ε q,e] with _ i j
  intro ω
  simp only [Pi.sub_apply,← j]
  exact i ω

theorem Lift.restrict (v : Lift a Z U) {Ω' : Type} (π : ∀ _ : ℕ, Ω' → Ω) :
    Lift (fun n w => a n (π n w)) Z (fun n w => U n (π n w)) := by
  refine ⟨v.price,?_,v.near.restrict π⟩
  obtain ⟨K,k,y⟩ := v.grow
  refine ⟨K,k,?_⟩
  filter_upwards [y] with n p
  exact fun w => p (π n w)

/-- Expressions can include any sequences of algebraic matrices of bounded
exponential growth as constants. Fixed depth does not bound the size of a matrix. -/
inductive Expr (ι : Type)
  | fixed (Z : Data)
  | atom (i : ι)
  | mul (P Q : Expr ι)
  | add (P Q : Expr ι)
  | sub (P Q : Expr ι)

namespace Expr
def eval {α : Type} [Add α] [Sub α] [Mul α] (C : Data → α) (X : ι → α) :
    Expr ι → α
  | fixed Z => C Z
  | atom i => X i
  | mul P Q => eval C X P * eval C X Q
  | add P Q => eval C X P + eval C X Q
  | sub P Q => eval C X P - eval C X Q

def ready (D : Data → Prop) : Expr ι → Prop
  | fixed Z => D Z
  | atom _ => True
  | mul P Q | add P Q | sub P Q => ready D P ∧ ready D Q

theorem interpret {R : ι → Data} {Y : ι → Family Ω} (u : ∀ i, Lift a (R i) (Y i))
    {C : Data → Family Ω} {D : Data → Prop}
    (w : ∀ Z, D Z → Lift a Z (C Z)) (P : Expr ι) (v : P.ready D) :
    Lift a (P.eval id R) (P.eval C Y) := by
  induction P with
  | fixed Z => exact w Z v
  | atom i => exact u i
  | add P Q p q => exact (p v.1).add (q v.2)
  | sub P Q p q => exact (p v.1).sub (q v.2)
  | mul P Q p q => exact (p v.1).mul (q v.2)
end Expr

end Transfer
end Kummer
end FeedbackProof
end
