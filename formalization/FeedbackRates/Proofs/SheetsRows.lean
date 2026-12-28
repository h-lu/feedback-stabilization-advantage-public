module

public import FeedbackRates.Proofs.SheetsHeight

/-!
# Combining moment equations and rational measurements with the same short array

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

namespace Sheets
open LogMatrix.Patch
variable {ρ : Type} [Fintype ι] {b T U C L K : ℕ} {H B Y : ℝ}
variable {c : ι → ℤ} {w : ι → Cell} {t : Fin 4 → ℝ}

open LogMatrix.Patch.Contact
open Contact.Divided
open Contact.Divided.Refined (ratio ratio_pos digits_positive digits_one)
variable [Fintype ρ] {f : ρ → ℝ} {q : ρ → ℚ} {r : ρ → A}
variable {E : Fin 4 → ρ → ℕ} {v : ι → ρ → ℕ}
variable {l : Cell} {R : Cell → ℚ} {F : κ → Cell → ℚ}

def kills (N C n : ℕ) (R : Cell → ℚ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {w : ι → Cell} {c : ι → ℤ},
    (∀ i, box (side N C n) (w i)) → Fintype.card ι ≤ (side N C n)^4 →
    admissible w (side N C n) (unitSide C n) C n c →
    ∑ i, c i * R (w i) = 0

def momentRow (e j x y : ℕ) (a : Cell) : ℚ :=
  (a 3:ℚ)^e * (Patch.sample a x y:ℚ)^j

theorem moment_row (e : ℕ) (a : e ≤ 4*n)
    (j x y : Fin (12*C*side N C n+4*n)) :
    kills N C n (momentRow e j x y) := by
  intro ι _ w c _ _ s
  have u := congrArg (fun t : ℤ => (t:ℚ)) (s.2.2 e (by omega) j x y)
  simpa only [times,momentRow,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    Int.cast_zero,mul_assoc] using u

def jet (l : Cell) (R : Cell → ℚ) (a : Cell) : ℚ := choose4 a l * R a

theorem jet_read (v : 0 < b) (k : b ≤ N) (h : N ≤ C) (z : 0 < n)
    (u : ∀ j, exp (f j) = q j) (a : affordable E q N C) (g : cone (transform E f))
    (p : transform E f 0 ≠ 0) (x : Divided.width l ≤ 4*n)
    (o : ∀ {ι : Type} [Fintype ι] {w : ι → Cell} {c : ι → ℤ}
      {r : ρ → A}, marked b f r → sample w c (change E r) = 0 →
      ∑ i, c i * R (w i) = 0) : kills N C n (jet l R) := by
  intro ι _ w c y s e
  have j := (dimensions (v.trans_le k) h z).2.1
  obtain ⟨r,m⟩ := marking v (t:=f) (fun i => ⟨_,u i⟩)
  have d := propagate v k rfl z j e y s (mark_change m E)
    (cost_of_charge (rational_transform E u)) (pay a) g p x
  simpa only [coeff,Int.cast_mul,Int.cast_natCast,mul_assoc,jet] using o m d

def traceRow (E : Fin 4 → ρ → ℕ) (q : ρ → ℚ) (b : ℕ) (u : ρ → ℕ) (l : Cell) :=
  jet l (fun a => test q b u (powers E a))

theorem trace_row (v : 0 < b) (k : b ≤ N) (h : N ≤ C) (z : 0 < n)
    (u : ∀ j, exp (f j) = q j) (a : affordable E q N C) (g : cone (transform E f))
    (p : transform E f 0 ≠ 0) (x : Divided.width l ≤ 4*n) (d : ρ → ℕ) :
    kills N C n (traceRow E q b d l) := by
  apply jet_read v k h z u a g p x
  intro ι _ w c r m e
  exact filter_sum v m u (v:=fun i => powers E (w i))
    (by simpa only [sample,relation,combine] using e) d

variable [DecidableEq ρ] [NeZero b]

def splitRow (E : Fin 4 → ρ → ℕ) (q : ρ → ℚ) (b : ℕ) [NeZero b]
    (d : ρ → Fin b) (l : Cell) :=
  jet l (fun a => cut b q d (powers E a))

theorem split_row (v : 0 < b) (k : b ≤ N) (h : N ≤ C) (z : 0 < n)
    (u : ∀ j, exp (f j) = q j) (a : affordable E q N C) (g : cone (transform E f))
    (p : transform E f 0 ≠ 0) (x : Divided.width l ≤ 4*n) (d : ρ → Fin b)
    (y : ∀ {r : ρ → A}, marked b f r → moves r b) :
    kills N C n (splitRow E q b d l) := by
  apply jet_read v k h z u a g p x
  intro ι _ w c r m e
  exact read_cut v m (y m) u e d

end Sheets
end Kummer
end FeedbackProof
end
