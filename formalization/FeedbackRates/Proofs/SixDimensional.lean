module

public import FeedbackRates.Proofs.ClausSlots
public import FeedbackRates.Proofs.ClearSlots

/-!
# Completeness for rational and integral six-dimensional families

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Claus
open Hist Pivot
variable (K : Kit k) (e : ℕ) (w : Word k)

open Eff

theorem rationals (s : K.represents (fun e _ => halt e)) :
    slotComplete (A K) (left k) (right k) false :=
  slot_param (by omega) (by decide) (rat_A K) (fun _ => (updates K _ _).1)
    1 (fun x y => by rw [Rat.cast_one]; exact (updates K x y).2.2) (exact_one K) (exact_two K)
    (exact_one K).parameter (exact_two K).parameter (fun e => direct_gain K e s)

variable {D : ℕ}

theorem scaled (p : 1 < D) (x y : ℝ) :
    let C := fill ((D:ℝ) • A K) (left k) (right k) x y
    Function.Injective C ∧ positiveTri C ∧ L C = D := by
  have h : 0 < (D:ℝ) := by positivity
  dsimp only
  rw [fill_scaled _ _ _ h]
  obtain ⟨i,a,t⟩ := updates K (x/D) (y/D)
  exact ⟨inject_scale i h,positive_scale a h,by rw [(common_scale _ h).2,t,mul_one]⟩

theorem integers (s : K.represents (fun e _ => halt e)) (p : 1 < D)
    (g : integral ((D:ℝ) • A K)) : slotComplete ((D:ℝ) • A K) (left k) (right k) true := by
  have h : 0 < (D:ℝ) := by positivity
  have i : Zval ((D:ℝ)*coef K) := by
    rw [← entry]
    exact g (beta k) 0 5
  have ec : Exact (fun _ : ℕ => (D:ℝ)) := Exact.nat (Computable.const D)
  refine slot_all (by omega) (by decide) (int_rat g) (fun _ => (scaled K p _ _).1)
    D (fun x y => by rw [Rat.cast_natCast]; exact (scaled K p x y).2.2)
    (ec.mul (exact_one K)) (ec.mul (exact_two K)) ?_ ?_ ?_ true
  · intro n
    rw [one,← mul_assoc]
    exact i.mul ((Zval.nat _).pow 2)
  · intro n
    rw [two,← mul_assoc]
    exact i.mul (Zval.nat _)
  intro n
  rw [fill_scale,(common_scale _ h).1,(common_scale _ h).2,mul_lt_mul_iff_right₀ h,
    direct_gain _ _ s]

end Claus

open Claus Hist

theorem prove_sixDimensional :
  ∃ (m D : ℕ) (A : Family m 6) (u v : Slot m 6),
    2 ≤ m ∧ 1 < D ∧ rational A ∧ positiveTri A ∧ L A = 1 ∧
    allowedSlots u v ∧ u.2.2 = v.2.2 ∧
    (∀ x y : ℚ, Function.Injective (fill A u v x y) ∧
      positiveTri (fill A u v x y) ∧ L (fill A u v x y) = 1) ∧
    slotComplete A u v false ∧
    let B := fun i => (D : ℝ) • A i
    integral B ∧ positiveTri B ∧ L B = D ∧ slotComplete B u v true ∧
      (∀ x y : ℤ, integral (fill B u v x y) ∧ positiveTri (fill B u v x y) ∧
        L (fill B u v x y) = D) := by
  obtain ⟨k,K,s⟩ := event_kit
  obtain ⟨D,p,b⟩ := clear_entries (rat_A K)
  have h : 0 < (D:ℝ) := by positivity
  have z : positiveTri (A K) := good K (at5 0 0)
  have a : L (A K) = 1 := rate K (at5 0 0)
  refine ⟨k+2,D,A K,left k,right k,by omega,p,rat_A K,z,a,allowed _,rfl,
    fun x y => updates K x y,rationals K s,b,positive_scale z h,?_,integers K s p b,?_⟩
  · exact ((common_scale _ h).2.trans (by rw [a,mul_one]))
  intro x y
  exact ⟨integral_put (integral_put b _ (Zval.cast x)) _ (Zval.cast y),(scaled K p x y).2⟩

end FeedbackProof
end
