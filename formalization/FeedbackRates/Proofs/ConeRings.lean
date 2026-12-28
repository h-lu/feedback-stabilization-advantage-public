module

public import FeedbackRates.Proofs.Model
public import Mathlib.Algebra.MonoidAlgebra.Support

/-!
# Two nested bivariate polynomial rings for the irrational endpoint

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cone
open AddMonoidAlgebra
open scoped Pointwise

abbrev Point := ℕ × ℕ
abbrev Ring2 (R : Type) [CommRing R] := AddMonoidAlgebra R Point
abbrev Coef := Ring2 ℚ
abbrev Poly := Ring2 Coef
abbrev Side (D : ℕ) := Fin (D+1)
abbrev Box (D : ℕ) := Side D × Side D
abbrev Slot (D : ℕ) := Box D × Side D
abbrev Pattern (D : ℕ) := Slot D → Coef

variable {R : Type} [CommRing R] {ι : Type} {i j k : Point} {n N D : ℕ}

def xy (i : Box D) : Point := (i.1.val,i.2.val)

theorem xy_inj : Function.Injective (@xy D) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem inside (i : Box D) : xy i ≤ (D,D) :=
  ⟨Nat.le_of_lt_succ i.1.isLt,Nat.le_of_lt_succ i.2.isLt⟩

theorem lift_box (h : i ≤ (D,D)) : ∃ j : Box D, xy j = i :=
  ⟨(⟨_,Nat.lt_succ_of_le h.1⟩,⟨_,Nat.lt_succ_of_le h.2⟩),rfl⟩

def deg (p : Ring2 R) (D : ℕ) := ∀ i ∈ p.coeff.support, i ≤ (D,D)

def expand (P : Pattern D) (F : Poly) :=
  ∑ t, single (xy t.1) (P t) * F^t.2.val

def small (P : Pattern D) := ∀ t, deg (P t) D

theorem coeff_sum_at (s : Finset ι) (p : ι → Ring2 R) (i : Point) :
    (∑ j ∈ s, p j).coeff i = ∑ j ∈ s, (p j).coeff i := by
  rw [coeff_sum,Finsupp.finsetSum_apply]

theorem full (p : Ring2 R) :
    ∑ i ∈ p.coeff.support, single i (p.coeff i) = p := sum_coeff_single p

theorem atom_support {x : R} (h : j ∈ (single i x).coeff.support) : i = j := by
  rw [Finsupp.mem_support_iff,coeff_single,Finsupp.single_apply] at h
  by_contra e
  exact h (ite_eq_right e)

theorem one_eq : (1 : Ring2 R) = single 0 1 := rfl

theorem sum_support {s : Finset ι} {p : ι → Ring2 R}
    (h : i ∈ (∑ j ∈ s, p j).coeff.support) :
    ∃ j ∈ s, i ∈ (p j).coeff.support := by
  by_contra! e
  exact Finsupp.mem_support_iff.mp h (by
    rw [coeff_sum_at]
    exact Finset.sum_eq_zero fun j hj => Finsupp.notMem_support_iff.mp (e j hj))

theorem mul_support {p q : Ring2 R} (h : i ∈ (p*q).coeff.support) :
    ∃ j ∈ p.coeff.support, ∃ k ∈ q.coeff.support, j+k=i :=
  Finset.mem_add.mp (support_coeff_mul_subset _ _ h)

theorem coeff_mul_at (p q : Ring2 R) (i : Point) :
    (p*q).coeff i = ∑ j ∈ p.coeff.support, ∑ k ∈ q.coeff.support,
      if j+k=i then p.coeff j*q.coeff k else 0 :=
  coeff_mul p q i

theorem mul_index {p q : Ring2 R} (a : i ∈ p.coeff.support) (b : j ∈ q.coeff.support)
    (h : ∀ u ∈ p.coeff.support, ∀ v ∈ q.coeff.support, u+v=i+j → u=i) :
    (p*q).coeff (i+j) = p.coeff i*q.coeff j := by
  rw [coeff_mul_at,Finset.sum_eq_single_of_mem i a]
  · rw [Finset.sum_eq_single_of_mem j b]
    · simp
    exact fun v _ ne => ite_eq_right (fun g => ne (add_left_cancel g))
  intro u hu ne
  exact Finset.sum_eq_zero fun v hv => ite_eq_right (fun g => ne (h u hu v hv g))

def mono (x y : ℝ) (i : Point) := x^i.1 * y^i.2

def pointMap (x y : ℝ) : Multiplicative Point →* ℝ where
  toFun i := mono x y i.toAdd
  map_one' := by simp [mono]
  map_mul' i j := by simp [mono,pow_add]; ring

def eval (f : R →+* ℝ) (x y : ℝ) : Ring2 R →+* ℝ :=
  liftNCRingHom f (pointMap x y) (fun _ _ => Commute.all _ _)

abbrev value (u v : ℝ) : Coef →+* ℝ := eval (Rat.castHom ℝ) u v
abbrev evaluate (x y u v : ℝ) : Poly →+* ℝ := eval (value u v) x y

@[simp] theorem eval_atom (f : R →+* ℝ) (x y : ℝ) (i : Point) (a : R) :
    eval f x y (single i a) = f a * mono x y i :=
  liftNCRingHom_single _ _ _ _ _

theorem eval_sum (f : R →+* ℝ) (x y : ℝ) (p : Ring2 R) :
    eval f x y p = ∑ i ∈ p.coeff.support, f (p.coeff i) * mono x y i := by
  conv => lhs; arg 2; rw [← full p]
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => eval_atom ..

def output (P : Pattern D) (x y u v w : ℝ) :=
  ∑ t, value u v (P t) * mono x y (xy t.1) * w^t.2.val

theorem expand_output (P : Pattern D) (F : Poly) (x y u v : ℝ) :
    evaluate x y u v (expand P F) = output P x y u v (evaluate x y u v F) := by
  simp only [expand,output,map_sum,map_mul,map_pow,evaluate,eval_atom]

end Cone
end FeedbackProof
end
