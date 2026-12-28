module

public import FeedbackRates.Proofs.DividedSupport

/-!
# Integer coefficient constraints ordered by their weighted degree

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

open Real (sqrt)

theorem term_box {b : Cell} (h : box T b) (j e : ℕ) :
    boxBound (term b j e) j (((4:ℝ)*T)^j*T^e) := by
  have p : boxBound (1:Plane) 0 1 := by
    intro u v
    by_cases a : v = 0
    · by_cases d : u = 0 <;> simp [part,coeff_one,a,d]
    simp [part,coeff_one,a]
  have r : boxBound (lin b fst snd ^ j) j (((4:ℝ)*T)^j) := by
    induction j with
    | zero => simpa using p
    | succ j ih => rw [pow_succ,pow_succ]; exact ih.more h
  induction e with
  | zero => simpa [term] using r
  | succ e ih =>
    rw [term,pow_succ,pow_succ _ e,← mul_assoc,← mul_assoc]
    exact ih.scalar (h 3)

theorem expression (w : ι → Cell) (a : ι → ℤ) (j e u v : ℕ) :
    part (total w a j e) u v = ∑ i, a i * part (term (w i) j e) u v := by
  simp only [total,part,finsetSum_coeff,coeff_intCast_mul,Int.cast_id]

def near (w : ι → Cell) (a : ι → ℤ) (G L R : ℕ) :=
  ∀ e < R, ∀ j < L, ∀ u < L, ∀ v < L,
    |(part (total w a j e) u v:ℝ)| < divisor (G+1) j e

theorem layer (g : 0 < G) (b : ∀ i, box T (w i)) (h : near w a G L R)
    (z : below w (fun i => (a i:ℝ)) G (j+G*e)) (l : j < L) (m : e < R) :
    total w a j e = 0 := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro v
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro u
  rw [coeff_zero,coeff_zero]
  change part (total w a j e) u v = 0
  by_cases c : u < L ∧ v < L
  · exact layer_zero g z u v (h e m j l u c.1 v c.2)
  rw [expression]
  exact Finset.sum_eq_zero fun i _ => by rw [((term_box (b i) j e) u v).2 (by omega),mul_zero]

theorem exact_region (g : 0 < G) (b : ∀ i, box T (w i)) (h : near w a G L R)
    (l : K ≤ L) (m : K ≤ G*R) : below w (fun i => (a i:ℝ)) G K := by
  induction K with
  | zero => intro j e q; omega
  | succ n ih =>
    have p := ih (by omega) (by omega)
    intro j e q x y
    by_cases d : j+G*e < n
    · exact p j e d x y
    rw [← read_total]
    have u : j+G*e = n := by omega
    have v : e < R := by
      by_contra! a'
      have := Nat.mul_le_mul_left G a'
      omega
    rw [layer g b h (by rwa [u]) (by omega) v,map_zero]
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
