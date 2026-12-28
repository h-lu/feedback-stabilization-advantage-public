module

public import FeedbackRates.Proofs.Runs

/-!
# Exact counts at maximal alternating length and realization of all tuples

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Subseq
open List
variable {u v w ξ : Word 2} {a b i j n : ℕ}

@[simp] theorem C_zero (w : Word 2) : C 0 w = 1 := by simp [C]

theorem C_skip (k n : ℕ) (w : Word 2) : C k (replicate n 0 ++ w) = C k w := by
  cases k with
  | zero => simp
  | succ k => rw [C,C,alt_succ,skip_front _ _ (by decide)]

theorem double_skip (i : Fin k) (n : ℕ) (w : Word 2) :
    doubled i (replicate n 0 ++ w) = doubled i w := by
  obtain ⟨t,e⟩ := extra_head i
  change multiplicity (extra i) _ = multiplicity (extra i) _
  rw [e,skip_front _ _ (by decide)]

def represented (w : Word 2) (z : Fin k → ℕ) : Prop :=
  ∀ i, 2*doubled i w = C k w * z i

theorem add_run {z : Fin (k+1) → ℕ} (h : clear k w)
    (r : represented w (fun i : Fin k => z i.succ)) (b : ℕ) :
    represented (runs b (z 0 + 1) w) z := by
  intro i
  induction i using Fin.cases with
  | zero => exact doubled_first h _ _
  | succ i =>
    rw [doubled_later h,C_value h,mul_left_comm 2 b,mul_left_comm 2 (z 0+1),r]
    ring

theorem decode (l : 0 < C k w) (s : C (k+1) w = 0) :
    ∃ z : Fin k → ℕ, represented w z := by
  induction k generalizing w with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨n,b,a,v,rfl,t⟩ := decompose l
    rw [C_skip] at l s
    rw [C_runs] at s
    have e : C (k+1) v = 0 := by
      by_contra! ne
      have p := Nat.mul_pos (Nat.succ_pos b) (Nat.add_pos_right
        (multiplicity (0 :: alternating (k+1)) v)
        (Nat.mul_pos (Nat.succ_pos a) (Nat.pos_of_ne_zero ne)))
      exact (Nat.add_pos_right _ p).ne' s
    have c := initial_clear e t
    rw [C_value c] at l
    have z : 0 < C k v := by
      by_contra! q
      simp [Nat.eq_zero_of_le_zero q] at l
    obtain ⟨x,u⟩ := ih z e
    let y : Fin (k+1) → ℕ := Fin.cons a x
    have d : represented (runs (b+1) (a+1) v) y := by
      have r : represented v (fun i : Fin k => y i.succ) := by simpa [y]
      simpa [y] using add_run (z := y) c r (b+1)
    exact ⟨y,fun i => by rw [double_skip,C_skip,d]⟩

theorem encode (z : Fin k → ℕ) :
    ∃ w, 0 < C k w ∧ clear k w ∧ represented w z := by
  induction k with
  | zero => exact ⟨[],by simp,by simp [clear],fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨v,l,c,g⟩ := ih (fun i => z i.succ)
    refine ⟨runs 1 (z 0+1) v,?_,initial_clear (C_stop c _ _) (Or.inr ⟨_,rfl⟩),
      add_run c g _⟩
    rw [C_value c]
    exact Nat.mul_pos one_pos (Nat.mul_pos (Nat.succ_pos _) l)

theorem abundant (k : ℕ) : ∃ w, 0 < C k w ∧ 0 < C (k+1) w := by
  refine ⟨alternating (k+1),present.mpr ?_,present.mpr (Sublist.refl _)⟩
  rw [alt_end]
  exact sublist_append_left _ _

theorem C_pad (k n j : ℕ) (w : Word 2) : C k (pad n w j) = C k w := by
  cases k with
  | zero => simp
  | succ k =>
    rw [pad,append_assoc,C_skip,C,C,alt_end]
    change multiplicity (alternating k ++ ([1] ++ [0])) _ =
      multiplicity (alternating k ++ ([1] ++ [0])) _
    rw [← append_assoc,skip_back _ _ (by decide)]

theorem doubled_pad (i : Fin k) (n j : ℕ) (w : Word 2) :
    doubled i (pad n w j) = doubled i w := by
  rw [pad,append_assoc,double_skip]
  obtain ⟨t,e⟩ := extra_tail i
  change multiplicity (extra i) _ = multiplicity (extra i) _
  rw [e,skip_back _ _ (by decide)]

theorem homogenized_pad (p : MvPolynomial (Fin k) ℤ) (n j : ℕ) (w : Word 2) :
    homogenized p (pad n w j) = homogenized p w := by
  have e : multiplicity (alternating k) (pad n w j) = multiplicity (alternating k) w :=
    C_pad k n j w
  simp only [homogenized,e,doubled_pad]

theorem test_pad (p : MvPolynomial (Fin (k+1)) ℤ) (e : ℕ) (n j : ℕ) (w : Word 2) :
    wordTest p e (pad n w j) = wordTest p e w := by
  have h (d : ℕ) : multiplicity (alternating d) (pad n w j) = multiplicity (alternating d) w :=
    C_pad d n j w
  simp only [wordTest,h,doubled_pad,homogenized_pad]

end Subseq
end FeedbackProof
end
