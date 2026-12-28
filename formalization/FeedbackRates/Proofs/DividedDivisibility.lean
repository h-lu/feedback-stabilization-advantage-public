module

public import FeedbackRates.Proofs.DividedPlanes

/-!
# Divisibility in the first potentially nonzero layer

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

theorem prime_part (g : 0 < G) (h : below w (fun i => (a i:ℝ)) G (j+G*e))
    (hp : p.Prime) (v : G+1 < p) :
    (p:Plane)^(j/p+e/p) ∣ total w a j e := by
  let x := fun i => lin (w i) fst snd
  let z := fun i => lin (w i) (fst^p) (snd^p)
  let y := fun i => (w i 3:Plane)
  have r := remove_both (p:=p) (j:=j%p) (e:=e%p) (K:=j/p) (L:=e/p)
    (fun i => (a i:Plane)) x z y (fun _ _ _ _ m k l => knocked g h v m
      (k.trans (Nat.mod_add_div ..)) (l.trans (Nat.mod_add_div ..)))
  simp only [Nat.mod_add_div,mul_assoc] at r
  rw [total]
  unfold term
  rw [← r,pow_add]
  apply Finset.dvd_sum
  intro i _
  rw [← mul_assoc ((x i ^ p - z i)^(j/p)),← mul_assoc,← mul_assoc,← mul_assoc]
  exact mul_dvd_mul ((pow_dvd_pow_of_dvd (frob hp (w i) fst snd) _).mul_left _ |>.mul_right _)
    (pow_dvd_pow_of_dvd (ferried hp (w i 3)) _)

theorem large_factor (g : 0 < G) (h : below w (fun i => (a i:ℝ)) G (j+G*e))
    (u v : ℕ) : (divisor (G+1) j e:ℤ) ∣ part (total w a j e) u v := by
  apply aggregate
  intro p hp m
  have k := prime_part g h hp m
  rw [← Nat.cast_pow] at k
  simpa only [Nat.cast_pow] using part_dvd k u v

theorem layer_zero (g : 0 < G) (h : below w (fun i => (a i:ℝ)) G (j+G*e))
    (u v : ℕ)
    (q : |(part (total w a j e) u v:ℝ)| < divisor (G+1) j e) :
    part (total w a j e) u v = 0 := by
  by_contra b
  have r := Int.natCast_dvd.mp (large_factor g h u v)
  have l := Nat.le_of_dvd (Int.natAbs_pos.mpr b) r
  rw [← Int.cast_abs,← Nat.cast_natAbs] at q
  exact q.not_ge (Nat.cast_le.mpr l)
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
