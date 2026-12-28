module

public import FeedbackRates.Proofs.GroupAction

/-!
# Parsing every word ending at a one into periodically extended groups

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Mech
open Real (log exp)
variable {a b r s c d' u v x y : ℝ} {i j l n p q : ℕ}

variable {Z Y : ℕ → ℕ} {f g : ℕ → ℝ}

theorem same_groups (h : ∀ j ≤ i, Z j = Y j) : groups Z i = groups Y i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [groups,ih (fun j t => h j (by omega)),groups,count,h (i+1) le_rfl,h i (by omega),count]

theorem split_last (f : ℕ → ℕ) (m : Monotone f) (p : f 0 = 0) (i n : ℕ) :
    ∃ Z, Monotone Z ∧ Z 0 = 0 ∧
      groups Z (i+1) = groups f i ++ List.replicate n 0 ++ [1] := by
  let Z (j : ℕ) := if j ≤ i then f j else f i + n
  have a : ∀ j ≤ i, Z j = f j := fun j t => ite_eq_left t
  refine ⟨Z,?_,(a _ (Nat.zero_le _)).trans p,?_⟩
  · intro j k t
    by_cases h : k ≤ i
    · rw [a k h,a j (t.trans h)]
      exact m t
    simp only [Z,ite_eq_right h]
    split
    · exact (m (by assumption)).trans (Nat.le_add_right _ _)
    exact le_rfl
  rw [groups,same_groups a,count,a i le_rfl]
  simp [Z]

theorem decompose (w : Word 2) :
    ∃ Z i n, Monotone Z ∧ Z 0 = 0 ∧ w = groups Z i ++ List.replicate n 0 := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨fun _ => 0,0,0,monotone_const,rfl,rfl⟩
  | append_singleton w j ih =>
    obtain ⟨Z,i,n,m,p,rfl⟩ := ih
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact ⟨Z,i,n+1,m,p,by rw [List.replicate_succ',List.append_assoc]⟩
    obtain ⟨Y,l,h,e⟩ := split_last _ m p i n
    exact ⟨Y,i+1,0,l,h,by simp only [e,List.replicate_zero,List.append_nil]⟩

def extendZ (Z : ℕ → ℕ) (q i : ℕ) := Z (i%q) + (i/q)*Z q

theorem extendZ_cycle (l : 0 < q) (m : Monotone Z) (e : Z 0 = 0) :
    Cycle (Z q) q (extendZ Z q) := by
  refine ⟨l,by simp [extendZ,e],?_,?_⟩
  · intro i j h
    have t := Nat.div_le_div_right (c := q) h
    unfold extendZ
    rcases t.eq_or_lt with t|t
    · rw [t]
      have u := Nat.div_add_mod i q
      rw [t] at u
      exact Nat.add_le_add_right (m (by have := Nat.div_add_mod j q; omega)) _
    have u := Nat.mul_le_mul_right (Z q) (show i/q+1 ≤ j/q from t)
    rw [Nat.add_mul,one_mul] at u
    have a := m (Nat.mod_lt i l).le
    omega
  intro i
  simp [extendZ,Nat.add_div_right _ l,add_mul,add_assoc]

theorem cyclic (w : Word 2) : ∃ Z p q, Cycle p q Z ∧ w ++ [1] = groups Z q := by
  obtain ⟨Y,i,n,m,p,rfl⟩ := decompose w
  obtain ⟨Z,g,e,t⟩ := split_last _ m p i n
  let q := i+1
  have l : 0 < q := Nat.succ_pos _
  refine ⟨_,_,_,extendZ_cycle l g e,t.symm.trans (same_groups ?_)⟩
  intro j h
  change j ≤ q at h
  rcases h.eq_or_lt with rfl|h
  · simp [extendZ,Nat.div_self l,e]
  simp [extendZ,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]

theorem parse {w : Word 2} (e : ∃ d, w = d ++ [1]) :
    ∃ Z, Cycle (w.count 0) (w.count 1) Z ∧ w = groups Z (w.count 1) := by
  obtain ⟨d,rfl⟩ := e
  obtain ⟨Z,p,q,t,k⟩ := cyclic d
  rw [k,(groups_count t q).1,(groups_count t q).2,t.last]
  exact ⟨Z,t,rfl⟩

end Mech
end FeedbackProof
end
