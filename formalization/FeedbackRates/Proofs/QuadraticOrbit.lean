module

public import FeedbackRates.Proofs.KummerFinite

/-!
# Translations of the two quadratic forms in the exceptional logarithm test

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

variable {R : Type} [CommRing R]

/-- Repetition of the last two slots covers the geometric progression. -/
structure Shape (ι : Type) where
  a : ι
  b : ι
  c : ι
  d : ι
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d

def grid : Shape (Fin 4) := ⟨0,3,1,2,by decide,by decide,by decide,by decide,by decide⟩
def chain : Shape (Fin 3) := ⟨0,2,1,1,by decide,by decide,by decide,by decide,by decide⟩

abbrev Slot (ι : Type) := Option (Option ι)
abbrev Coords (ι R : Type) := Slot ι → R

namespace Shape

variable (q : Shape ι)

def quad (x : ι → R) := x q.a*x q.b - x q.c*x q.d

def cross (x y : ι → R) :=
  x q.a*y q.b + x q.b*y q.a - x q.c*y q.d - x q.d*y q.c

theorem quad_scale (c : R) (x : ι → R) :
    q.quad (fun i => c*x i) = c^2 * q.quad x := by
  unfold quad
  ring

theorem quad_add (x y : ι → R) :
    q.quad (x+y) = q.quad x + q.cross x y + q.quad y := by
  simp only [quad,cross,Pi.add_apply]
  ring

theorem cross_add (x y w : ι → R) :
    q.cross (x+y) w = q.cross x w + q.cross y w := by
  simp only [cross,Pi.add_apply]
  ring

variable [DecidableEq ι]

def grad (x : ι → R) : ι → R := fun i =>
  (if i = q.b then x q.a else 0) + (if i = q.a then x q.b else 0) -
  (if i = q.d then x q.c else 0) - (if i = q.c then x q.d else 0)

theorem grad_add (x y : ι → R) (i : ι) :
    q.grad (x+y) i = q.grad x i + q.grad y i := by
  simp only [grad,Pi.add_apply,ite_add_zero]
  split_ifs <;> ring

variable [Fintype ι]

theorem grad_cross (x y : ι → R) : ∑ i, q.grad x i * y i = q.cross x y := by
  simp [grad,cross,sub_mul,add_mul,ite_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]

def value (u : Coords ι R) (x : ι → R) :=
  u none + (∑ i, u (some (some i)) * x i) + u (some none) * q.quad x

def act (x : ι → R) (u : Coords ι R) : Coords ι R
  | none => q.value u x
  | some none => u (some none)
  | some (some i) => u (some (some i)) + u (some none)*q.grad x i

theorem eval_act (x y : ι → R) (u : Coords ι R) :
    q.value (q.act x u) y = q.value u (x+y) := by
  simp only [value,act,quad_add,Pi.add_apply,mul_add,add_mul,mul_assoc,Finset.sum_add_distrib,
    ← Finset.mul_sum,grad_cross]
  ring

theorem act_add (x y : ι → R) (u : Coords ι R) :
    q.act y (q.act x u) = q.act (x+y) u := by
  ext i
  rcases i with _|(_|i)
  · exact q.eval_act _ _ _
  · rfl
  simp only [act,grad_add]
  ring

theorem act_zero (u : Coords ι R) : q.act 0 u = u := by
  ext i
  rcases i with _|(_|i) <;> simp [act,value,grad,quad]

def top : Coords ι R := fun i => if i = some none then 1 else 0

theorem eval_top (x : ι → R) : q.value top x = q.quad x := by simp [top,value]

end Shape

end Kummer
end FeedbackProof
end
