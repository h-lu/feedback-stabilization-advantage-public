module

public import FeedbackRates.Proofs.HermiteHeight

/-!
# Linear bounds for fixed products and integer combinations

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Hermite
open Real (exp log)
open Matrix
variable {ι κ : Type} {J K L N n m r i j k : ℕ} {x y s a b α β H B σ : ℝ}

open Spectrum Spectrum.Cluster Polynomial
variable {f : Frame r x} {P Q : Block r} {z t : ℂ} {D : ℕ}

def price (f : Frame r x) (D : ℕ) (H : ℝ) (z : ℂ) :=
  ∃ P : Block r, acts f P z ∧ Cluster.short P D H

theorem price.grow (p : price f i H z) (e : i ≤ j) (b : H ≤ B) : price f j B z := by
  obtain ⟨P,a,h⟩ := p
  exact ⟨_,a,weaken h e b⟩

theorem price.product (p : price f i H z) (q : price f j B t) :
    price f (i+j) ((r:ℝ)+((i+j:ℕ):ℝ)+(H+B)) (z*t) := by
  obtain ⟨P,a,h⟩ := p
  obtain ⟨Q,b,g⟩ := q
  exact ⟨_,a.mul b,short_prod h g⟩

theorem price.plus (p : price f D H z) (q : price f D B t) :
    price f D (max H B + 1) (z+t) := by
  obtain ⟨P,a,h⟩ := p
  obtain ⟨Q,b,g⟩ := q
  exact ⟨_,a.add b,short_sum h g⟩

theorem price.scale (p : price f D H z) {v : ℤ} (s : |(v:ℝ)| ≤ exp B) :
    price f D (B+H) ((v:ℂ)*z) := by
  obtain ⟨P,a,h⟩ := p
  exact ⟨_,a.times v,short_times h s⟩

theorem price.natural (p : price f D H z) (b : (i:ℝ) ≤ B) :
    price f D (B+H) ((i:ℂ)*z) := by
  have a : |((i:ℤ):ℝ)| ≤ exp B := by
    rw [Int.cast_natCast,Nat.abs_cast]
    linarith only [b,Real.add_one_le_exp B]
  simpa only [Int.cast_natCast] using p.scale a

theorem price.one (f : Frame r x) : price f 0 0 1 := by
  refine ⟨1,by simpa using acts.scalar f 1,fun i j => ?_,fun i j k => ?_⟩
  · by_cases h : i = j <;> simp [Matrix.one_apply,h]
  by_cases h : i = j <;> by_cases v : k = 0 <;> simp [Matrix.one_apply,h,v,coeff_one]

theorem price.product_le (p : price f D H z) (q : price f (i*D) (B*H) t) (h : 1 ≤ H) :
    price f ((i+1)*D) ((((r:ℝ)+(((i+1)*D:ℕ)))+1+B)*H) (z*t) := by
  have u := p.product q
  rw [show D+i*D = (i+1)*D by ring] at u
  refine u.grow le_rfl ?_
  linarith only [le_mul_of_one_le_right (show 0 ≤ (r:ℝ)+(((i+1)*D:ℕ)) by positivity) h]
end Hermite
end LogMatrix
end FeedbackProof
end
