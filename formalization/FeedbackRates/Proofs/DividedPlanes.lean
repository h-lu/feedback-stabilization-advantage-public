module

public import FeedbackRates.Proofs.DividedRegion

/-!
# Testing a bivariate integer polynomial by its real evaluations

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Patch
open Real (exp log)
variable {ι : Type} [Fintype ι] {n K T R : ℕ} {H B U : ℝ} {c : ι → ℝ}

variable {w : ι → Cell} {t : Fin 4 → ℝ}

namespace Contact
open Polynomial
variable {L J e j k r u y : ℕ} {α M σ W V ρ A E : ℝ} {a : ι → ℤ}

namespace Divided
variable {p G D : ℕ}

def observe (x y : ℝ) : Plane →+* ℝ :=
  eval₂RingHom (eval₂RingHom (Int.castRingHom ℝ) x) y

theorem observes (x y : ℝ) : observe x y fst = x ∧ observe x y snd = y := by
  simp only [observe,fst,snd,coe_eval₂RingHom,eval₂_C,eval₂_X,and_self]

theorem lin_map (a : Cell) (u v : Plane) (x y : ℝ) :
    observe x y (lin a u v) = linear a (observe x y u) (observe x y v) := by
  simp only [lin,linear,map_natCast,map_add,map_mul]

theorem null {P : Plane} (h : ∀ x y : ℝ, observe x y P = 0) : P = 0 := by
  have a (x : ℝ) : P.map (eval₂RingHom (Int.castRingHom ℝ) x) = 0 := by
    apply Polynomial.funext
    intro y
    simpa only [observe,coe_eval₂RingHom,eval₂_eq_eval_map,eval_zero] using h x y
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro u
  have b : (P.coeff u).map (Int.castRingHom ℝ) = 0 := by
    apply Polynomial.funext
    intro x
    have v := congrArg (fun Q : ℝ[X] => Q.coeff u) (a x)
    simpa only [coeff_map,coe_eval₂RingHom,eval₂_eq_eval_map,coeff_zero,eval_zero] using v
  rw [coeff_zero]
  exact Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
    (b.trans (Polynomial.map_zero _).symm)

def term (b : Cell) (j e : ℕ) : Plane := lin b fst snd ^ j * (b 3:Plane)^e

def total (w : ι → Cell) (a : ι → ℤ) (j e : ℕ) : Plane :=
  ∑ i, (a i:Plane) * term (w i) j e

theorem read_total (w : ι → Cell) (a : ι → ℤ) (j e : ℕ) (x y : ℝ) :
    observe x y (total w a j e) =
      ∑ i, weight w (fun l => (a l:ℝ)) e i * linear (w i) x y ^ j := by
  rw [total,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [weight,term,map_mul,map_intCast,map_pow,map_natCast,lin_map,
    (observes x y).1,(observes x y).2]
  ring

theorem knocked (g : 0 < G) (h : below w (fun i => (a i:ℝ)) G (j+G*e))
    (v : G+1 < p) {d r s : ℕ} (m : 0 < r+s) (k : d+p*r = j) (l : u+p*s = e) :
    ∑ i, (a i:Plane) * lin (w i) (fst^p) (snd^p) ^ r * lin (w i) fst snd ^ d *
      (w i 3:Plane)^(u+s) = 0 := by
  apply null
  intro x y
  simp only [map_sum,map_mul,map_pow,map_intCast,map_natCast,lin_map,
    (observes x y).1,(observes x y).2]
  exact mixed_zero h (cheaper v g m k l) _ _ _ _
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
