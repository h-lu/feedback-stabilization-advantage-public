module

public import FeedbackRates.Proofs.ConeLattice

/-!
# Periodic lower and upper anchors, with strict exclusion of the rational ray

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
variable {R : Type} [CommRing R] {ι : Type} {i j k : Point} {n N D : ℕ}

open Real (exp log)
variable {a b r s x y σ τ ε c u v H : ℝ} {A B : Beam} {p q l : ℕ}

namespace Beam

def index (A : Beam) (σ : ℝ) (n : ℕ) : ℕ :=
  if σ = 1 then ⌊(n:ℝ)*A.slope⌋₊ else ⌈(n:ℝ)*A.slope⌉₊-1

theorem slope_nn (A : Beam) : 0 ≤ A.slope :=
  div_nonneg (Nat.cast_nonneg _) A.positive.le

theorem q_mul (A : Beam) : A.q*A.slope = (A.p:ℝ) :=
  mul_div_cancel₀ _ A.positive.ne'

theorem index_le (A : Beam) (σ : ℝ) (l : n ≤ A.q) : A.index σ n ≤ A.p := by
  have w : (n:ℝ)*A.slope ≤ A.p := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l)
    A.slope_nn).trans_eq A.q_mul
  unfold index
  split
  · exact Nat.cast_le.mp ((Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) A.slope_nn)).trans w)
  exact (Nat.sub_le _ _).trans (Nat.ceil_le.mpr w)

end Beam

theorem coord_eq (A : Beam) (σ : ℝ) (n k : ℕ) :
    coord σ A (n,k) = σ * (A.q*((k:ℝ)-n*A.slope)) := by
  rw [coord,mul_sub (A.q:ℝ),mul_left_comm (A.q:ℝ) (n:ℝ),A.q_mul,mul_comm (n:ℝ)]

theorem off_zero (A : Beam) (x σ : ℝ) (k : ℕ) : ¬ wedge x σ A (0,k) := by
  rintro ⟨g,h⟩
  simp only [coord,off,Nat.cast_zero,zero_mul,mul_zero,sub_zero,zero_sub,mul_neg,neg_pos] at g h
  rw [mul_left_comm] at g
  exact g.not_ge (mul_nonpos_of_nonneg_of_nonpos A.positive.le h.le)

namespace Frame
variable (h : Frame x σ A B)
include h

theorem ordered :
    (σ = 1 ∧ A.slope < x) ∨ (σ = -1 ∧ x < A.slope) := by
  have e := h.left
  rcases h.sign with t|t
  · rw [t,one_mul,Beam.err,sub_pos] at e
    exact Or.inl ⟨t,(div_lt_iff₀' A.positive).mpr e⟩
  rw [t,neg_one_mul,neg_pos,Beam.err,sub_neg] at e
  exact Or.inr ⟨t,(lt_div_iff₀' A.positive).mpr e⟩

theorem index_period (p : 0 < x) (g : 0 < n) :
    A.index σ (n+A.q) = A.index σ n + A.p := by
  simp only [Beam.index,Nat.cast_add,add_mul,A.q_mul]
  rcases h.ordered with ⟨e,_⟩|⟨e,l⟩
  · simp [e,Nat.floor_add_natCast (mul_nonneg (Nat.cast_nonneg n) A.slope_nn)]
  have f := mul_pos (Nat.cast_pos.mpr g : (0:ℝ) < n) (p.trans l)
  rw [ite_eq_right (show σ ≠ 1 by norm_num [e]),ite_eq_right (show σ ≠ 1 by norm_num [e]),
    Nat.ceil_add_natCast f.le]
  have := Nat.ceil_pos.mpr f
  omega

theorem lower (p : 0 < x) (u : Irrational x) (g : 0 < n) (e : σ = 1) :
    A.index σ n ≤ ⌊(n:ℝ)*x⌋₊ ∧ ∀ k : ℕ, wedge x σ A (n,k) ↔
      k ∈ Finset.Ioc (A.index σ n) ⌊(n:ℝ)*x⌋₊ := by
  have t := h.ordered.resolve_right (by norm_num [e])
  have a := mul_nonneg (Nat.cast_nonneg n) A.slope_nn
  have b := mul_nonneg (Nat.cast_nonneg n) p.le
  rw [Beam.index,ite_eq_left e]
  refine ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left t.2.le (Nat.cast_nonneg _)),fun k => ?_⟩
  rw [wedge,coord_eq,e,one_mul,one_mul,off,Finset.mem_Ioc,Nat.floor_lt a,
    Nat.le_floor_iff b,mul_pos_iff_of_pos_left A.positive,sub_pos,sub_pos]
  exact and_congr_right' ⟨fun h => h.le, fun h => h.lt_of_ne ((u.natCast_mul g.ne').ne_nat k).symm⟩

theorem upper (p : 0 < x) (g : 0 < n) (e : σ = -1) :
    ⌊(n:ℝ)*x⌋₊ ≤ A.index σ n ∧ ∀ k : ℕ, wedge x σ A (n,k) ↔
      k ∈ Finset.Ioc ⌊(n:ℝ)*x⌋₊ (A.index σ n) := by
  have t := h.ordered.resolve_left (by norm_num [e])
  have f := mul_pos (Nat.cast_pos.mpr g : (0:ℝ) < n) (p.trans t.2)
  have a := Nat.ceil_pos.mpr f
  have b := mul_nonneg (Nat.cast_nonneg n) p.le
  rw [Beam.index,ite_eq_right (show σ ≠ 1 by norm_num [e])]
  have z (k : ℕ) : k ≤ ⌈(n:ℝ)*A.slope⌉₊-1 ↔ (k:ℝ) < n*A.slope := by
    rw [← Nat.lt_ceil]; omega
  refine ⟨(z _).mpr ((Nat.floor_le b).trans_lt
    (mul_lt_mul_of_pos_left t.2 (Nat.cast_pos.mpr g))), fun k => ?_⟩
  rw [wedge,coord_eq,e,neg_one_mul,neg_one_mul,off,Finset.mem_Ioc,Nat.floor_lt b,
    z,neg_pos,neg_pos,sub_neg,and_comm]
  exact and_congr_right' ⟨fun h => sub_neg.mp (neg_of_mul_neg_right h A.positive.le),
    fun h => mul_neg_of_pos_of_neg A.positive (sub_neg.mpr h)⟩

end Frame

end Cone
end FeedbackProof
end
