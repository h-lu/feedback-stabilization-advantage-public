module

public import FeedbackRates.Proofs.SheetsTrace
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# An exact rational filter for positive radicals of arbitrary order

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

variable {S : Subgroup G} [Fintype (G ⧸ S)] {z : A}

def candidate (b : ℕ) (q : ℚ) : ℚ :=
  (Nat.nthRoot b q.num.natAbs:ℚ) / Nat.nthRoot b q.den

def rootValue (b : ℕ) (q : ℚ) : ℚ :=
  if candidate b q ^ b = q then candidate b q else 0

theorem evaluates (v : 0 < b) {q : ℚ} (s : 0 ≤ q) : rootValue b (q^b) = q := by
  have k : candidate b (q^b) = q := by
    rw [candidate,Rat.num_pow,Rat.den_pow,Int.natAbs_pow,Nat.nthRoot_pow v.ne',
      Nat.nthRoot_pow v.ne',← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr s),
      Rat.num_div_den]
  rw [rootValue,k,ite_eq_left rfl]

theorem recognize (v : 0 < b) {q : ℚ} (s : 0 ≤ q) (a : 0 ≤ x)
    (e : (z:ℂ) = x) (h : z^b = ((q:A)^b)) : z = q := by
  have t : x^b = (q:ℝ)^b := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow,Complex.ofReal_pow,← e,Complex.ofReal_ratCast]
    simpa using congrArg (fun y : A => (y:ℂ)) h
  have k := (pow_left_inj₀ a (show (0:ℝ) ≤ q by exact_mod_cast s) v.ne').mp t
  apply Subtype.ext
  simp [e,k]

theorem filter_total (v : 0 < b) {q : ℚ} (a : 0 ≤ x)
    (e : (z:ℂ) = x) (h : z^b = q) (u : Kummer.pure b z)
    (p : ∀ g ∈ S, g z = z) :
    total S z = (Fintype.card (G ⧸ S):A) * rootValue b q := by
  by_cases l : constant z
  · obtain ⟨y,rfl⟩ := l
    have k : (y:ℝ) = x := Complex.ofReal_injective (by simpa using e)
    have j : 0 ≤ y := Rat.cast_nonneg (K:=ℝ) |>.mp (k.symm ▸ a)
    have r : q = y^b := Rat.cast_injective (α:=A) (by rw [Rat.cast_pow,h])
    rw [r,evaluates v j,rational_total]
  have o : total S z = 0 := by
    by_contra m
    exact l (rational_of_total v u p m)
  rw [o,rootValue,ite_eq_right]
  · simp
  intro i
  exact l ⟨candidate b q,recognize v (by unfold candidate; positivity) a e
    (by rw [← Rat.cast_pow,i,h])⟩

end Sheets
end Kummer
end FeedbackProof
end
