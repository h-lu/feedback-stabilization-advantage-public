module

public import FeedbackRates.Proofs.DividedBudget
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Frobenius congruences for integral linear forms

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

variable {S : Type} [CommRing S]

def lin (b : Cell) (x y : S) : S :=
  b 0 + b 1 * x + (b 2 + b 3 * x)*y

theorem combine {x y u v : S} (hp : p.Prime) (h : (p:S) ∣ x^p-u)
    (k : (p:S) ∣ y^p-v) : (p:S) ∣ (x+y)^p-(u+v) := by
  rw [add_pow_prime_eq hp,add_sub_right_comm,add_sub_add_comm]
  exact dvd_add (dvd_add h k) (((dvd_mul_right (p:S) x).mul_right y).mul_right _)

theorem scale {x u : S} (y : S) (h : (p:S) ∣ x^p-u) :
    (p:S) ∣ (x*y)^p-u*y^p := by
  rw [mul_pow,← sub_mul]
  exact h.mul_right _

theorem ferried (hp : p.Prime) (k : ℕ) : (p:S) ∣ (k:S)^p-k := by
  obtain ⟨z,v⟩ := Int.prime_dvd_pow_self_sub hp k
  have a := congrArg (Int.cast (R:=S)) v
  exact ⟨(z:S),by simpa only [Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_pow] using a⟩

theorem frob (hp : p.Prime) (b : Cell) (x y : S) :
    (p:S) ∣ lin b x y ^ p - lin b (x^p) (y^p) :=
  combine hp (combine hp (ferried hp _) (scale x (ferried hp _)))
    (scale y (combine hp (ferried hp _) (scale x (ferried hp _))))

abbrev Plane := Polynomial (Polynomial ℤ)

def fst : Plane := C X
def snd : Plane := X

def part (P : Plane) (a b : ℕ) := (P.coeff b).coeff a

theorem part_dvd {P : Plane} (h : (n:Plane) ∣ P) (u v : ℕ) : (n:ℤ) ∣ part P u v := by
  obtain ⟨B,rfl⟩ := h
  rw [part,coeff_natCast_mul,coeff_natCast_mul]
  exact dvd_mul_right ..
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
