module

public import FeedbackRates.Proofs.StackRecords

/-!
# Realizing finite nested enumerable events on a fixed grid slice

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Stack
variable {S I J : Type} {n h t p l : ℕ}

open Bundle Hist Eff

/-- The reductions may feed an arbitrary finite table of enumerable events
to the same rational family. The rate formulas apply when the true events
form an initial segment. -/
def Sim (D : Input → Prop) (a γ : ℚ) (k : ℕ) : Prop :=
  ∀ E : Axis k → ℕ → Prop, (∀ j, REPred (E j)) →
    ∃ f : ℕ → Input, Computable f ∧ ∀ x i, i ≤ 2*k →
      (∀ j : Axis k, E j x ↔ j.val < i) → D (f x) ∧ respond a γ k i (f x)

variable {a b γ : ℚ} {z : Input} {i : ℕ}

theorem response (h : respond a γ k i z) :
    F (read z) = level a γ k (i+1) ∧ L (read z) = level a γ k i := by
  simpa [respond,level] using h

theorem strict_response (pa : 0 < a) (g : 1 < γ) (h : respond a γ k i z) (l : i ≤ 2*k) :
    strict z ↔ i%2 = 1 := by
  rw [strict,(response h).1,(response h).2]
  by_cases p : i%2 = 0
  · simp [level_even p,p]
  have n : i%2 = 1 := by omega
  have pg : 1 < (γ:ℝ) := by exact_mod_cast g
  exact iff_of_true ((lt_mul_of_one_lt_right
    (level_pos (by exact_mod_cast pa : 0 < (a:ℝ)) pg k (i+1)) pg).trans_eq (level_odd l n)) n

theorem promised (pa : 0 < a) (g : 1 < γ) (u : levelCount a b γ k)
    (s : shape m d z) (h : respond a γ k i z) (l : i ≤ 2*k) :
    separated m a b γ z := by
  have pg : 1 < (γ:ℝ) := by exact_mod_cast g
  have p : 0 < (a:ℝ) := by exact_mod_cast pa
  refine ⟨s.1,s.2.1,?_,?_,?_,?_⟩ <;>
    simp only [equal,(response h).1,(response h).2]
  · exact le_mul_of_one_le_right p.le (one_le_pow₀ pg.le)
  · exact level_anti p pg _ (by omega)
  · exact (level_anti (i := 0) p pg k (Nat.zero_le i)).trans
      (by simpa [level] using (Rat.cast_le (K := ℝ)).mpr u.1)
  by_cases n : i%2 = 0
  · exact Or.inl (level_even n)
  exact Or.inr (by rw [mul_comm,level_odd l (by omega)])

namespace Bundle

variable [NeZero m] (B : Bundle m h (γ:ℝ)) (K : Kit h)
  (U : Reader m B.State B.Instr)

omit [NeZero m] in
theorem all_entries (a : ℚ) (p : ℕ) {z : ℕ → Axis k → ℕ} (c : ∀ j, Computable fun x => z x j) :
    fixedEntries (fun x => B.padded K U a p (z x)) := by
  apply pad_exact
  apply U.lift_exact (A := fun x => B.block K (z x)) _ (B.exact_block K c)
  intro j
  exact ⟨a*γ^(k-j.val/2),by simp [level]⟩

theorem simulate (rep : K.represents (fun e _ => halt e)) (r : U.Good B.l)
    (pa : 0 < a) (g : 1 < γ) (u : levelCount a b γ k) (p : ℕ) :
    ∃ A : Family m (B.dim k+p), rational A ∧ Sim (gridSlice A 0 a b γ k) a γ k := by
  let y (_ : Axis k) := (0:ℕ)
  have p₀ : 0 < (a:ℝ) := by exact_mod_cast pa
  have g₀ : 1 < (γ:ℝ) := by exact_mod_cast g
  refine ⟨B.padded K U a p y,from_exact (B.all_entries K U a p
    (z := fun _ => y) (fun _ => Computable.const _)) 0,?_⟩
  intro E e
  choose v c hv using fun j => halt_hard (E j) (e j)
  let t (x : ℕ) (j : Axis k) := v j x
  obtain ⟨f,cf,w⟩ := record_fixed (NeZero.pos m) (Nat.add_pos_left (NeZero.pos (B.dim k)) p)
    (B.all_entries K U a p (z := t) c)
  refine ⟨f,cf,fun x i l z => ?_⟩
  have e' (j : Axis k) : halt (t x j) ↔ j.val < i := (hv j x).2.symm.trans (z j)
  have present := w x (B.padded_inj K U _ p₀ g₀ r _ _)
  obtain ⟨f₀,l₀⟩ := same_rates present
  obtain ⟨f₁,l₁⟩ := B.family_eq K U a p (t x)
  have h : respond a γ k i (f x) := by
    constructor
    · push_cast
      exact (f₀.trans f₁).trans (B.exact_feedback K U r p₀ g₀ rep l e')
    push_cast
    exact (l₀.trans l₁).trans (B.exact_open K U r p₀ g₀ rep l e')
  have s := same_shape present
  refine ⟨⟨promised pa g u s h l,s,?_,⟨_,Nat.sub_le _ _,h.1⟩,⟨_,Nat.sub_le _ _,h.2⟩⟩,h⟩
  intro j n b c
  exact (present.2.2.2 j b c).trans
    (by rw [B.padded_fixed K U a r p (t x) y j n])

end Bundle

end Stack
end FeedbackProof
end
