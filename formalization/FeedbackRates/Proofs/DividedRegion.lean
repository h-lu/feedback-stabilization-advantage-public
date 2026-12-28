module

public import FeedbackRates.Proofs.DividedRemoval

/-!
# Weighted orders and arbitrary multipliers in a second direction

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

def below (w : ι → Cell) (c : ι → ℝ) (G N : ℕ) :=
  ∀ j e : ℕ, j+G*e < N → ∀ x y : ℝ,
    ∑ i, weight w c e i * linear (w i) x y ^ j = 0

theorem rectangle (h : below w c G K)
    (m : j+G*e < K) : depth w c (j+1) (e+1) := by
  intro v u a x y
  have d := Nat.mul_le_mul_left G (Nat.le_of_lt_succ u)
  exact h a.val v (by have := a.isLt; omega) x.val y.val

theorem times_coord (h : below w c G K) (d : Fin 4) :
    below w (fun i => c i * (w i d:ℝ)) G (K-(G+1)) := by
  intro j e v x y
  have z := rectangle h (j:=j+1) (e:=e+1) (by rw [Nat.mul_succ]; omega)
  exact (direction z d e (Nat.lt_succ_self _)).real (Nat.lt_succ_self _) x y

theorem times_linear (h : below w c G K) (s t : ℝ) :
    below w (fun i => c i * linear (w i) s t) G (K-(G+1)) := by
  intro j e v x y
  let f (d : Fin 4) (i : ι) :=
    weight w (fun l => c l * (w l d:ℝ)) e i * linear (w i) x y ^ j
  have a (d : Fin 4) : ∑ i, f d i = 0 := times_coord h d j e v x y
  calc
    _ = (∑ i, f 0 i) + (∑ i, f 1 i)*s + ((∑ i, f 2 i) + (∑ i, f 3 i)*s)*t := by
      simp only [Finset.sum_mul,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [f,weight,linear]
      ring
    _ = 0 := by rw [a,a,a,a]; ring

theorem mixed_zero (h : below w c G K) (v : j+G*e+(G+1)*r < K)
    (s t x y : ℝ) :
    ∑ i, c i * linear (w i) s t ^ r * linear (w i) x y ^ j * (w i 3:ℝ)^e = 0 := by
  induction r generalizing c K with
  | zero =>
    simpa only [weight,pow_zero,mul_one,mul_right_comm] using h j e (by simpa using v) x y
  | succ r ih =>
    rw [Nat.mul_succ] at v
    refine Eq.trans ?_ (ih (times_linear h s t) (by omega))
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

theorem cheaper (v : G+1 < p) (b : 0 < G) {d r s : ℕ} (m : 0 < r+s)
    (k : d+p*r = j) (l : u+p*s = e) :
    d+G*(u+s)+(G+1)*r < j+G*e := by
  rw [← k,← l]
  have y : G < G*p := by
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < p by omega) b
  rw [Nat.mul_add,Nat.mul_add G u (p*s),← Nat.mul_assoc G]
  by_cases z : 0 < r
  · have := Nat.mul_lt_mul_of_pos_right v z
    have := Nat.mul_le_mul_right s y.le
    omega
  have := Nat.mul_lt_mul_of_pos_right y (by omega : 0 < s)
  have := Nat.mul_le_mul_right r v.le
  omega
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
