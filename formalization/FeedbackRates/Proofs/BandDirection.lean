module

public import FeedbackRates.Proofs.BandGrid
public import FeedbackRates.Proofs.KummerTowers

/-!
# The logarithmic direction and the prescribed arithmetic translation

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

theorem resolve (y : q.quad t = 0) (k : t q.a ≠ 0) (x : Grid n) :
    value n t (symbol q x) = first q t x.1 * second q t x.2 := by
  have h : t q.b = t q.c*t q.d/t q.a :=
    (eq_div_iff k).mpr ((mul_comm _ _).trans (sub_eq_zero.mp y))
  simp only [value,symbol,term,Int.cast_add,Int.cast_ite,Int.cast_zero,Int.cast_mul,
    Int.cast_natCast,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  rw [first,second,Shape.args,h]
  field_simp
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem first_injective (q : Shape ι) (h : LinearIndependent ℚ t) :
    Function.Injective (first (n:=n) q t) := by
  have a (i : Fin n) : (signed i:ℝ) = 2*i.val+1-(n:ℝ) := by
    have t : signed i = 2*(i.val:ℤ)+1-(n:ℤ) := by
      rw [signed,Fin.val_rev]
      omega
    exact_mod_cast t
  intro i j e
  apply q.vals_injective h
  rw [first,first,a,a,a,a] at e
  unfold Shape.vals
  linarith only [e]

def label (n : ℕ) (h : ι → ℕ) (a : ι → ℤ) :=
  ∏ i, (primitive n ^ h i) ^ a i

omit [DecidableEq ι] in
theorem prescribed {h : ι → ℕ} {g : G} (e : marked n t r) (v : sends n r h g)
    (a : ι → ℤ) : root r g a = label n h a := by
  refine Finset.prod_congr rfl fun i _ => ?_
  change ((g (r i):ℂ)/(r i:ℂ))^(a i) = _
  have y : (r i:ℂ) ≠ 0 := by rw [(e i).2]; simp
  rw [v.2,mul_div_cancel_right₀ _ y]

def core (q : Shape ι) (t : ι → ℝ) (x : Δ → Grid n) :=
  ∑ j, first q t (x j).1 * second q t (x j).2

def model (q : Shape ι) (t : ι → ℝ) (k : ℕ) (h : ι → ℕ) (x : Δ → Grid n) :=
  label n h (total (symbol q) x) * (trunc k (core q t x) : ℂ)

theorem factor {h : ι → ℕ} {g : G} (y : q.quad t = 0) (u : LinearIndependent ℚ t)
    (e : marked n t r) (v : sends n r h g) (k : ℕ) :
    observed (Δ:=Δ) n t r (symbol q (n:=n)) k g = model q t k h := by
  funext x
  simp only [observed,prescribed e v,resolve y (u.ne_zero _),model,core]

end Band

end Kummer
end FeedbackProof
end
