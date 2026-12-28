module

public import FeedbackRates.Proofs.FiniteRelations

/-!
# Rational certificates for membership in a fixed logarithmic span

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
open Real (exp log)
variable {ι κ : Type} {n m r N L D : ℕ} {x y a b H B : ℝ}

variable {α β : ℝ} {X Y Z U V W : ℚ}

open Eff Computable LogTest
variable {T L : Type} [Primcodable T] {P : T → Prop}

variable {f : Fin n → ℚ} {q : ℚ}

abbrev Decomp (n : ℕ) := ℕ × (Fin n → ℕ) × (Fin n → ℕ)

def coord (d : Decomp n) (i : Fin n) : ℚ := ((d.2.1 i:ℚ) - d.2.2 i) / d.1

def expresses (f : Fin n → ℚ) (q : ℚ) (d : Decomp n) :=
  0 < d.1 ∧ q^d.1 = ∏ i, (f i)^(d.2.1 i) / (f i)^(d.2.2 i)

theorem candidates (v : Fin n → ℚ) : ∃ d : Decomp n, 0 < d.1 ∧ coord d = v := by
  let k := ∏ i, (v i).den
  have p : 0 < k := Finset.prod_pos fun i _ => (v i).den_pos
  choose r e using fun i => (show (v i).den ∣ k from
    Finset.dvd_prod_of_mem (fun j => (v j).den) (Finset.mem_univ i))
  let t (i : Fin n) : ℤ := (v i).num*r i
  refine ⟨(k,fun i => (t i).toNat,fun i => (-(t i)).toNat),p,?_⟩
  ext i
  change (((t i).toNat:ℚ) - ((-t i).toNat:ℚ)) / k = v i
  have u : (((t i).toNat:ℚ) - ((-t i).toNat:ℚ)) = t i := by
    exact_mod_cast Int.toNat_sub_toNat_neg (t i)
  rw [u,div_eq_iff (Nat.cast_ne_zero.mpr p.ne'),e i]
  unfold t
  push_cast
  rw [← mul_assoc,Rat.mul_den_eq_num]

theorem describe (p : ∀ i, 0 < f i) (r : 0 < q) (d : Decomp n) (h : 0 < d.1) :
    expresses f q d ↔ ∑ i, (coord d i:ℝ) * log (f i) = log q := by
  have r' : (0:ℝ) < q := by exact_mod_cast r
  have g (i) : (0:ℝ) < f i := by exact_mod_cast p i
  have l (i) : 0 < (f i:ℝ)^(d.2.1 i)/(f i:ℝ)^(d.2.2 i) :=
    div_pos (pow_pos (g i) _) (pow_pos (g i) _)
  rw [expresses,and_iff_right h,← Rat.cast_injective (α := ℝ) |>.eq_iff,Rat.cast_prod,Rat.cast_pow]
  simp only [Rat.cast_div,Rat.cast_pow]
  rw [← Real.log_injOn_pos.eq_iff (mem_Ioi.mpr (pow_pos r' _))
    (mem_Ioi.mpr (Finset.prod_pos fun i _ => l i)),Real.log_pow,Real.log_prod fun i _ => (l i).ne',
    eq_comm]
  have b : (d.1:ℝ) ≠ 0 := by exact_mod_cast h.ne'
  have s (i) : log ((f i:ℝ) ^ d.2.1 i / (f i:ℝ) ^ d.2.2 i) =
      d.1 * ((coord d i:ℝ) * log (f i)) := by
    rw [Real.log_div (pow_ne_zero _ (g i).ne') (pow_ne_zero _ (g i).ne'),Real.log_pow,
      Real.log_pow,coord]
    push_cast
    field_simp
  simp_rw [s]
  rw [← Finset.mul_sum,mul_right_inj' b]

theorem describe_iff (p : ∀ i, 0 < f i) (r : 0 < q) :
    log q ∈ Submodule.span ℚ (range fun i => log (f i)) ↔ ∃ d, expresses f q d := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  simp only [Rat.smul_def]
  constructor
  · rintro ⟨v,u⟩
    obtain ⟨d,b,w⟩ := candidates v
    exact ⟨d,(describe p r d b).mpr (by rwa [w])⟩
  rintro ⟨d,k⟩
  exact ⟨coord d,(describe p r d k.1).mp k⟩

end LogMatrix
end FeedbackProof
end
