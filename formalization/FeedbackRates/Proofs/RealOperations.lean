module

public import FeedbackRates.Proofs.ComputableLog

/-!
# Arithmetic of reals given by uniform strict comparisons

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Eff
open Computable Encodable
open Real (log exp)
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {D p q : X → Prop} {a b : X → ℚ} {v w : X → ℝ}

theorem Both.congr {E : X → Prop} (h : Both D v) (e : ∀ x, E x → D x)
    (b : ∀ x, E x → v x = w x) : Both E w :=
  ⟨Semi.congr h.1 (fun _ => e _) (fun x hx => by rw [b _ hx]),
   Semi.congr h.2 (fun _ => e _) (fun x hx => by rw [b _ hx])⟩

theorem Both.restrict {E : X → Prop} (h : Both D v) (e : ∀ x, E x → D x) :
    Both E v := h.congr e (fun _ _ => rfl)

theorem Both.neg (h : Both D v) : Both D fun x => -v x := by
  have c : Computable fun t : X × ℚ => -t.2 := qNeg snd
  exact ⟨(h.2.atQ (R := fun t : X × ℚ => D t.1) fst (fun _ => id) c).iff
      (fun _ _ => by rw [Rat.cast_neg]; constructor <;> intro <;> linarith),
    (h.1.atQ (R := fun t : X × ℚ => D t.1) fst (fun _ => id) c).iff
      (fun _ _ => by rw [Rat.cast_neg]; constructor <;> intro <;> linarith)⟩

theorem Lower.add (h : Lower D v) (k : Lower D w) : Lower D fun x => v x + w x := by
  have c := qSub (snd.comp (fst (α := X × ℚ) (β := ℚ))) snd
  have b := (h.atQ (R := fun t : (X × ℚ) × ℚ => D t.1.1) (fst.comp fst) (fun _ => id) c).and
    (k.atQ (fst.comp fst) (fun _ => id) snd)
  apply (semi_Q (D := fun t : X × ℚ => D t.1)
    (r := fun x q => ((x.2-q:ℚ):ℝ) < v x.1 ∧ (q:ℝ) < w x.1) b).iff
  intro x _
  push_cast
  constructor
  · rintro ⟨q,u,t⟩; linarith
  intro lt
  obtain ⟨q,u,t⟩ := exists_rat_btwn (show (x.2:ℝ)-v x.1 < w x.1 by linarith)
  exact ⟨q,by linarith,t⟩

theorem Upper.add (h : Upper D v) (k : Upper D w) : Upper D fun x => v x + w x := by
  have c := qSub (snd.comp (fst (α := X × ℚ) (β := ℚ))) snd
  have b := (h.atQ (R := fun t : (X × ℚ) × ℚ => D t.1.1) (fst.comp fst) (fun _ => id) c).and
    (k.atQ (fst.comp fst) (fun _ => id) snd)
  apply (semi_Q (D := fun t : X × ℚ => D t.1)
    (r := fun x q => v x.1 < ((x.2-q:ℚ):ℝ) ∧ w x.1 < (q:ℝ)) b).iff
  intro x _
  push_cast
  constructor
  · rintro ⟨q,u,t⟩; linarith
  intro lt
  obtain ⟨q,u,t⟩ := exists_rat_btwn (show w x.1 < (x.2:ℝ)-v x.1 by linarith)
  exact ⟨q,by linarith,u⟩

theorem Both.add (h : Both D v) (k : Both D w) : Both D fun x => v x + w x :=
  ⟨h.1.add k.1,h.2.add k.2⟩

theorem Both.sub (h : Both D v) (k : Both D w) : Both D fun x => v x - w x := h.add k.neg

theorem Both.max (h : Both D v) (k : Both D w) : Both D fun x => max (v x) (w x) :=
  ⟨(Semi.or h.1 k.1).iff fun _ _ => lt_max_iff.symm,
   (Semi.and h.2 k.2).iff fun _ _ => max_lt_iff.symm⟩

theorem Both.min (h : Both D v) (k : Both D w) : Both D fun x => min (v x) (w x) :=
  ⟨(Semi.and h.1 k.1).iff fun _ _ => lt_min_iff.symm,
   (Semi.or h.2 k.2).iff fun _ _ => min_lt_iff.symm⟩

theorem Both.abs (h : Both D v) : Both D fun x => |v x| := by
  simp only [abs_eq_max_neg]
  exact h.max h.neg

theorem Both.zero : Both D (fun _ => 0) := by simpa using rational_both (D := D) (const 0)
theorem Both.one : Both D (fun _ => 1) := by simpa using rational_both (D := D) (const 1)

theorem Both.exponential (h : Both D v) : Both D (fun x => exp (v x)) := by
  have g : Both (fun x : X × ℚ => D x.1 ∧ 0 < x.2) (fun x => log x.2) :=
    (rational_both snd).logarithm (fun _ p => Rat.cast_pos.mpr p.2)
  have d := h.comp (R := fun x : X × ℚ => D x.1 ∧ 0 < x.2) fst (fun _ b => b.1)
  have l : Semi (fun x : X × ℚ => D x.1) (fun x => 0 < x.2) :=
    semi_of_comp (qLt (const 0) snd)
  have e : Semi (fun x : X × ℚ => D x.1) (fun x => x.2 ≤ 0) :=
    semi_of_comp (qLe snd (const 0))
  constructor
  · apply (e.or (l.guarded (compare g.2 d.1))).iff
    intro x _
    rcases le_or_gt x.2 0 with z|p
    · exact iff_of_true (Or.inl z) (lt_of_le_of_lt (by exact_mod_cast z) (Real.exp_pos _))
    rw [or_iff_right p.not_ge,and_iff_right p,Real.log_lt_iff_lt_exp (Rat.cast_pos.mpr p)]
  apply (l.guarded (compare d.2 g.1)).iff
  intro x _
  by_cases p : 0 < x.2
  · rw [and_iff_right p,Real.lt_log_iff_exp_lt (Rat.cast_pos.mpr p)]
  exact iff_of_false (fun h => p h.1) (fun h => p (Rat.cast_pos.mp ((Real.exp_pos _).trans h)))


theorem Both.sqrt (h : Both D v) : Both D (fun x => Real.sqrt (v x)) := by
  let R (x : X × ℚ) := D x.1
  have l : Semi R (fun x => x.2 < 0) := semi_of_comp (qLt snd (const 0))
  have u : Semi R (fun x => 0 < x.2) := semi_of_comp (qLt (const 0) snd)
  have b : Computable fun x : X × ℚ => x.2 ^ 2 := qPow snd (const 2)
  constructor
  · apply (l.or (h.1.atQ fst (fun _ => id) b)).iff
    intro x _
    rw [Rat.cast_pow]
    rcases lt_or_ge x.2 0 with z|p
    · exact iff_of_true (Or.inl z) (lt_of_lt_of_le (by exact_mod_cast z) (Real.sqrt_nonneg _))
    rw [or_iff_right p.not_gt,Real.lt_sqrt (by exact_mod_cast p : (0:ℝ) ≤ x.2)]
  apply (u.and (h.2.atQ fst (fun _ => id) b)).iff
  intro x _
  rw [Rat.cast_pow]
  by_cases p : 0 < x.2
  · rw [and_iff_right p,Real.sqrt_lt' (by exact_mod_cast p : (0:ℝ) < x.2)]
  exact iff_of_false (fun b => p b.1) (fun l => p (Rat.cast_pos.mp ((Real.sqrt_nonneg _).trans_lt l)))

theorem Both.square (h : Both D v) : Both D fun x => v x ^ 2 := by
  let R (x : X × ℚ) := D x.1
  have r : Both R (fun x => Real.sqrt x.2) := (rational_both snd).sqrt
  have l : Semi R (fun x => x.2 < 0) := semi_of_comp (qLt snd (const 0))
  have a := h.abs.comp (R := R) fst (fun _ => id)
  constructor
  · apply (l.or (compare r.2 a.1)).iff
    intro x _
    rcases lt_or_ge x.2 0 with z|p
    · exact iff_of_true (Or.inl z) (lt_of_lt_of_le (by exact_mod_cast z) (sq_nonneg _))
    rw [or_iff_right p.not_gt,Real.sqrt_lt (by exact_mod_cast p : (0:ℝ) ≤ x.2) (abs_nonneg _),sq_abs]
  exact (compare a.2 r.1).iff fun _ _ => by rw [Real.lt_sqrt (abs_nonneg _),sq_abs]

theorem Both.quarter (h : Both D v) : Both D fun x => v x / 4 := by
  have c : Computable fun t : X × ℚ => t.2 * 4 := qMul snd (const 4)
  exact ⟨(h.1.atQ (R := fun t : X × ℚ => D t.1) fst (fun _ => id) c).iff
      (fun _ _ => by push_cast; constructor <;> intro <;> linarith),
    (h.2.atQ (R := fun t : X × ℚ => D t.1) fst (fun _ => id) c).iff
      (fun _ _ => by push_cast; constructor <;> intro <;> linarith)⟩

theorem Both.mul (h : Both D v) (k : Both D w) : Both D fun x => v x * w x :=
  ((h.add k).square.sub (h.sub k).square).quarter.congr (fun _ => id) (fun _ _ => by ring)

theorem Both.div (h : Both D v) (k : Both D w) (b : ∀ x, D x → 0 < w x) :
    Both D fun x => v x / w x := by
  let R (x : X × ℚ) := D x.1
  have t := (rational_both (D := R) snd).mul (k.comp fst (fun _ => id))
  have a := h.comp (R := R) fst (fun _ => id)
  exact ⟨(compare t.2 a.1).iff fun _ p => (lt_div_iff₀ (b _ p)).symm,
    (compare a.2 t.1).iff fun _ p => (div_lt_iff₀ (b _ p)).symm⟩

end Eff
end FeedbackProof
end
