module

public import FeedbackRates.Proofs.SieveProbes

/-!
# Fixed radical order and the shift on a longer cycle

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

namespace Clock
open Matrix Estimate Window Window.Fourier
variable {B K Y R δ σ ρ : ℝ} {u v : ℂ}

namespace Sieve
open Polynomial
variable {a b L p : ℕ} {ι : Type} [Fintype ι] {α β : ℂ}

variable {S : Set (Fin N)} {M U W : Matrix (Fin N) (Fin N) ℂ}
  {ε η : ℝ} {g : G} {c : Fin N} {h : ι → Fin N}
variable {r : ι → A} {t : ι → ℝ} {l : ι → Fin b} {q : Shape ι}

def scale (n : ℕ) (t : ι → ℝ) (i : ι) := n*t i

def move (d : 0 < n) (v : N = n*b) (l : ι → Fin b) (i : ι) : Fin N :=
  ⟨n*(l i).val,by rw [v]; exact Nat.mul_lt_mul_of_pos_left (l i).isLt d⟩

def tag (r : ι → A) (g : G) (l : ι → Fin b) :=
  ∀ i, included g (r i) = primitive b ^ (l i).val * (r i:ℂ)

omit [Fintype ι] in
theorem pick (p : 0 < b) (u : marked b t r) (g : G) : ∃ l : ι → Fin b, tag r g l :=
  Classical.axiomOfChoice fun i => translate_exists p (u i).1 g

omit [Fintype ι] in
theorem longer (d : 0 < n) (v : N = n*b) (u : marked b t r) :
    marked N (scale n t) r := by
  intro i
  obtain ⟨⟨w,e,a,f⟩,m⟩ := u i
  refine ⟨⟨w,e,a^n,?_⟩,?_⟩
  · rw [v,Nat.mul_comm, pow_mul,f,Rat.cast_pow]
  rw [m,scale,v,Nat.cast_mul,mul_div_mul_left _ _ (by positivity)]

omit [Fintype ι] in
theorem labeling (d : 0 < n) (v : N = n*b) (p : 0 < N) (a : (z:ℂ) = primitive N)
    (e : faces N z g c) (u : tag r g l) : Labels N z r g c (move d v l) := by
  obtain ⟨c',f,m⟩ := label_exists p a g
  have y : c = c' := Fin.ext ((is_primitive p).pow_inj c.isLt c'.isLt (e.symm.trans f))
  subst c'
  refine ⟨e,m,fun i => ?_⟩
  have w : primitive b = primitive N^n := by
    rw [primitive,primitive,← Complex.exp_nat_mul,v,Nat.cast_mul]
    congr 1
    symm
    rw [← mul_div_assoc,mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr d.ne')]
  rw [u,w,← pow_mul]
  rfl

omit [Fintype ι] in
theorem tag_zero (p : 0 < b) (u : marked b t r) (f : tag r g l) (i : ι) :
    g (r i) = r i ↔ (l i).val = 0 := by
  have h : (r i:ℂ) ≠ 0 := fun e => (u i).1.1 (Subtype.ext e)
  rw [← (algebraicClosure ℚ ℂ).val.injective.eq_iff]
  change included g (r i) = (r i:ℂ) ↔ _
  rw [f,mul_eq_right₀ h]
  exact ⟨fun e => (is_primitive p).pow_inj (l i).isLt p (by rwa [pow_zero]),
    fun e => by rw [e,pow_zero]⟩

def wrap (c : Fin N) (h : ι → Fin N) (j : Fin N) (i : ι) : Bool :=
  decide (N ≤ (c*j).val + (h i).val)

def place (l : ι → Fin b) (e : ι → Bool) (i : ι) : ℤ :=
  (l i).val - if e i then (b:ℤ) else 0

omit [Fintype ι] in
theorem placed (d : 0 < n) (v : N = n*b) (c j : Fin N) (l : ι → Fin b)
    {e : ι → Bool} (a : wrap c (move d v l) j = e) (i : ι) :
    ((c*j+move d v l i).val:ℂ) + ((scale n t i:ℝ):ℂ)/theta =
      digit c j + n*(lifted t (place l e) i) := by
  rw [← a,Fin.val_add_eq_ite,scale,digit,lifted,Pi.add_apply,normalized,place,wrap]
  simp only [decide_eq_true_eq]
  split
  next y =>
    rw [Nat.cast_sub y,Nat.cast_add]
    simp only [move, Nat.cast_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Int.cast_sub,
      Int.cast_natCast]
    rw [show (N:ℂ) = (n:ℂ)*b by exact_mod_cast v]
    ring
  simp only [move, Nat.cast_add,Nat.cast_mul, Complex.ofReal_mul, Complex.ofReal_natCast,sub_zero,
    Int.cast_natCast]
  ring

end Sieve
end Clock

end Kummer
end FeedbackProof
end
