module

public import FeedbackRates.Proofs.RationalPowers

/-!
# Integer exponent certificates on the graph of a power map

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
open Real (exp log)
variable {ι κ : Type} {n m r N L D : ℕ} {x y a b H B : ℝ}

variable {α β : ℝ} {X Y Z U V W : ℚ}

def relation (X Y Z : ℚ) (k p q l m : ℕ) :=
  Z^k * X^p * Y^l = X^q * Y^m

def witness (X U Y V Z W : ℚ) :=
  ∃ k p q l m : ℕ, 0 < k ∧ relation X Y Z k p q l m ∧ relation U V W k p q l m

theorem relation_log (x : 1 < X) (y : 1 < Y) (z : 1 < Z) (k p q l m : ℕ) :
    relation X Y Z k p q l m ↔
      (k:ℝ) * log Z = ((q:ℝ)-p)*log X + ((m:ℝ)-l)*log Y := by
  have a : (0:ℝ) < X := by exact_mod_cast zero_lt_one.trans x
  have b : (0:ℝ) < Y := by exact_mod_cast zero_lt_one.trans y
  have c : (0:ℝ) < Z := by exact_mod_cast zero_lt_one.trans z
  have h : relation X Y Z k p q l m ↔
      (Z:ℝ)^k * (X:ℝ)^p * (Y:ℝ)^l = (X:ℝ)^q * (Y:ℝ)^m := by
    unfold relation
    norm_cast
  rw [h,← Real.log_injOn_pos.eq_iff (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity)),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  constructor <;> intro <;> linarith

theorem clear (a b : ℚ) :
    ∃ k p q l m : ℕ, 0 < k ∧ (k:ℝ)*a = (q:ℝ)-p ∧ (k:ℝ)*b = (m:ℝ)-l := by
  have r (i : ℤ) : (i:ℝ) = i.toNat - ((-i).toNat:ℝ) := by
    exact_mod_cast (Int.toNat_sub_toNat_neg i).symm
  let u : ℤ := a.num*b.den
  let v : ℤ := b.num*a.den
  refine ⟨a.den*b.den,(-u).toNat,u.toNat,(-v).toNat,v.toNat,
    Nat.mul_pos a.den_pos b.den_pos,?_,?_⟩
  · rw [← r u,Rat.cast_def]
    have g : (0:ℝ) < a.den := by exact_mod_cast a.den_pos
    unfold u
    push_cast
    field_simp
  rw [← r v,Rat.cast_def]
  have g : (0:ℝ) < b.den := by exact_mod_cast b.den_pos
  unfold v
  push_cast
  field_simp

theorem valid (e : onLine α X U) (f : onLine α Y V) (z : 1 < Z) (w : 1 < W)
    (d : witness X U Y V Z W) : onLine α Z W := by
  obtain ⟨k,p,q,l,m,hk,h,g⟩ := d
  rw [relation_log e.1 f.1 z] at h
  rw [relation_log e.2.1 f.2.1 w,e.2.2,f.2.2] at g
  refine ⟨z,w,mul_left_cancel₀ (Nat.cast_ne_zero (R := ℝ) |>.mpr hk.ne') ?_⟩
  rw [mul_left_comm,h,g]
  ring

theorem complete (e : onLine α X U) (f : onLine α Y V)
    (g : onLine α Z W) (d : ∃ a b : ℚ, log Z = a*log X + b*log Y) :
    witness X U Y V Z W := by
  obtain ⟨a,b,r⟩ := d
  obtain ⟨k,p,q,l,m,y,h,o⟩ := clear a b
  refine ⟨k,p,q,l,m,y,?_,?_⟩
  · rw [relation_log e.1 f.1 g.1,r,← h,← o]
    ring
  rw [relation_log e.2.1 f.2.1 g.2.1,e.2.2,f.2.2,g.2.2,r,← h,← o]
  ring

end LogMatrix
end FeedbackProof
end
