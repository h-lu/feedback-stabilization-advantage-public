module

public import FeedbackRates.Proofs.RotorTranslate

/-!
# Bounding the number of offsets on a cyclotomic rotation

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer.Clock.Rotor
open Matrix Estimate Window Window.Fourier Sieve
open Real (exp log)
open Polynomial LogMatrix
open scoped BigOperators
variable {ι κ : Type} {N n k m L b p d a : ℕ} {B K Y R δ σ ρ ε E : ℝ}
variable {z : A} {r : ι → A} {t : ι → ℝ} {g : G} {c : Fin N}

theorem orientation (pn : 0 < N) (pd : 0 < d) (v : N = m*d)
    (a : (z:ℂ) = primitive N) (f : faces N z g c)
    (e : g z ^ d = z ^ d) : 1 ≡ c.val [MOD m] := by
  have t : primitive N ^ d = primitive N ^ (c.val*d) := by
    rw [pow_mul,← show included g z = _ from f,inc_apply,← a,← IntermediateField.coe_pow,
      ← IntermediateField.coe_pow,e]
  have u (l : ℕ) : primitive N ^ (l%N) = primitive N ^ l := by
    simpa only [← (is_primitive pn).eq_orderOf] using pow_mod_orderOf (primitive N) l
  have w : d ≡ c.val*d [MOD N] :=
    (is_primitive pn).pow_inj (Nat.mod_lt _ pn) (Nat.mod_lt _ pn) (by rwa [u,u])
  apply Nat.ModEq.mul_right_cancel' pd.ne'
  rwa [one_mul,← v]

theorem tag_moved {l : ι → Fin b} (pb : 0 < b) (a : p ∣ b) (f : tag r g l) (i : ι)
    (v : g (r i ^ (b/p)) ≠ r i ^ (b/p)) : ¬ (p:ℤ) ∣ (l i).val := by
  intro e
  have h : p ∣ (l i).val := by exact_mod_cast e
  have t : b ∣ (l i).val*(b/p) := by
    simpa only [Nat.mul_div_cancel' a] using Nat.mul_dvd_mul h (dvd_refl (b/p))
  apply v
  apply Subtype.ext
  rw [map_pow,IntermediateField.coe_pow,IntermediateField.coe_pow,← inc_apply,f,
    mul_pow,← pow_mul, ((is_primitive pb).pow_eq_one_iff_dvd _).mpr t,one_mul]

def turn (c h j : Fin N) (m : ℕ) : ℤ :=
  (((c*j+h).val:ℤ) - ((j.val:ℤ) + h.val)) / m

theorem turn_eq (v : N = m*d) (e : 1 ≡ c.val [MOD m]) (h j : Fin N) :
    ((c*j+h).val:ℤ) = (j.val:ℤ) + h.val + m*turn c h j m := by
  have u : m ∣ N := ⟨_,v⟩
  have f : j.val + h.val ≡ (c*j+h).val [MOD m] := by
    rw [Fin.val_add,Fin.val_mul]
    have g := (e.mul_right j.val)
    rw [one_mul] at g
    exact ((g.trans ((Nat.mod_modEq _ _).of_dvd u).symm).add_right h.val).trans
      ((Nat.mod_modEq _ _).of_dvd u).symm
  rw [Nat.modEq_iff_dvd,Nat.cast_add] at f
  rw [turn,Int.mul_ediv_cancel' f,add_sub_cancel]

theorem interval_card (b : ℕ) : (interval b).card = 4*b+1 := by
  rw [interval,Int.card_Icc]
  omega

theorem in_interval (v : N = m*d) {x : ℤ} (pm : 0 < m)
    (h : -(2:ℤ)*N ≤ m*x) (k : (m:ℤ)*x ≤ 2*N) : x ∈ interval d := by
  have r : (0:ℤ) < m := by omega
  rw [interval,Finset.mem_Icc,← mul_le_mul_iff_right₀ r,← mul_le_mul_iff_right₀ r
    (b:=x)]
  rw [v,Nat.cast_mul] at h k
  constructor <;> linarith

theorem turn_mem (v : N = m*d) (pm : 0 < m) (e : 1 ≡ c.val [MOD m]) (h j : Fin N) :
    turn c h j m ∈ interval d := by
  have t := turn_eq v e h j
  have r := (c*j+h).isLt
  have r' : (0:ℤ) ≤ (c*j+h).val := by positivity
  apply in_interval v pm <;> omega

end Kummer.Clock.Rotor
end FeedbackProof
end
