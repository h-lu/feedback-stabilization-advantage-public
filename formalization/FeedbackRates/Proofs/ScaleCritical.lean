module

public import FeedbackRates.Proofs.ScaleLower

/-!
# Critical factors persist across comparable scales

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Spectrum
open Real (exp log)
open Polynomial
variable {D n m : ℕ} {p q : ℤ[X]} {P Q : ℂ[X]} {z w : ℂ} {A B H M d x : ℝ}

structure Level where
  degree : ℝ
  height : ℝ
  nonneg : 0 ≤ degree
  larger : degree ≤ height

namespace Level
variable {s t : Level} {C : ℝ}

def accepts (s : Level) (p : ℤ[X]) := (p.natDegree:ℝ) ≤ s.degree ∧ Spectrum.height p ≤ s.height

def limit (C : ℝ) (s : Level) (p : ℤ[X]) :=
  C * (s.degree * Spectrum.height p + 2*s.height*p.natDegree)

theorem limit.mul (s : Level) (C : ℝ) (e : p ≠ 0) (f : q ≠ 0) :
    limit C s (p*q) = limit C s p + limit C s q := by
  unfold limit
  rw [height_mul e f,natDegree_mul e f,Nat.cast_add]
  ring

theorem accepts.reduce (e : p ≠ 0) (f : q ≠ 0) (h : s.accepts (p*q)) :
    s.accepts p ∧ s.accepts q := by
  rw [accepts,height_mul e f,natDegree_mul e f,Nat.cast_add] at h
  have a := height_nonneg e
  have b := height_nonneg f
  exact ⟨⟨by linarith [Nat.cast_nonneg (α:=ℝ) q.natDegree],by linarith⟩,
    ⟨by linarith [Nat.cast_nonneg (α:=ℝ) p.natDegree],by linarith⟩⟩

def dominated (C : ℝ) (s t : Level) :=
  t.degree ≤ C * s.degree ∧ t.height ≤ C * s.height

theorem dominated.price_le (h : dominated C s t) (e : p ≠ 0) (f : t.accepts q) :
    price q p ≤ limit C s p := by
  have a := f.1.trans h.1
  have b := f.2.trans h.2
  have y := (f.1.trans t.larger).trans h.2
  have pn := Nat.cast_nonneg (α:=ℝ) p.natDegree
  have l := height_nonneg e
  unfold price limit
  linarith only [mul_le_mul_of_nonneg_right a l,mul_le_mul_of_nonneg_right y pn,
    mul_le_mul_of_nonneg_left b pn]

structure Critical (C : ℝ) (s : Level) (x : ℝ) (p : ℤ[X]) : Prop where
  irreducible : Irreducible p
  positive : 0 < p.natDegree
  size : s.accepts p
  small : |aeval x p| < exp (-limit C s p)

theorem Critical.next (a : Critical C s x p) (b : Critical C t x q)
    (u : dominated C s t) (v : dominated C t s) : Associated p q := by
  apply a.irreducible.associated_of_dvd b.irreducible
  by_contra e
  have l := u.price_le a.irreducible.ne_zero b.size
  have r := v.price_le b.irreducible.ne_zero a.size
  rcases dichotomy a.irreducible.ne_zero b.irreducible.ne_zero a.positive.ne'
    (resultant_nonzero a.irreducible a.positive.ne' e) x with y|y
  · exact b.small.not_ge ((Real.exp_le_exp.mpr (neg_le_neg r)).trans y)
  exact a.small.not_ge ((Real.exp_le_exp.mpr (neg_le_neg l)).trans y)

end Level

end Spectrum
end LogMatrix
end FeedbackProof
end
