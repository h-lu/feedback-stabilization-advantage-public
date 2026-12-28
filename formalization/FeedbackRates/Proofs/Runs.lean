module

public import FeedbackRates.Proofs.SubsequenceCounts

/-!
# Extracting one positive pair of runs from a maximal alternating pattern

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

def C (k : ℕ) (w : Word 2) := multiplicity (alternating k) w
def clear (k : ℕ) (w : Word 2) := multiplicity (0 :: alternating k) w = 0
def runs (b a : ℕ) (w : Word 2) := replicate b (1 : Fin 2) ++ (replicate a 0 ++ w)

theorem count_zeros (k a : ℕ) (w : Word 2) :
    multiplicity (0 :: alternating k) (replicate a 0 ++ w) =
      multiplicity (0 :: alternating k) w + a*C k w := by
  apply take_front
  intro n
  cases k with
  | zero => simp
  | succ k => rw [alt_succ]; exact skip_front _ _ (by decide) _ _ _

theorem count_runs (u w : Word 2) (a b : ℕ) :
    multiplicity (1 :: 0 :: u) (runs b a w) =
      multiplicity (1 :: 0 :: u) w +
        b * multiplicity (0 :: u) (replicate a 0 ++ w) := by
  rw [runs,take_front 1 _ _ _ (fun _ => skip_front _ _ (by decide) _ _ _),
    skip_front _ _ (by decide)]

theorem C_runs (k a b : ℕ) (w : Word 2) :
    C (k+1) (runs b a w) = C (k+1) w +
      b * (multiplicity (0 :: alternating k) w + a * C k w) := by
  unfold C
  rw [alt_succ,count_runs,count_zeros]
  rfl

theorem no_more (h : clear k w) : C (k+1) w = 0 := by
  rw [C,alt_succ]
  exact absent h (sublist_cons_self _ _)

theorem no_next (h : C k w = 0) : clear k w :=
  absent h (sublist_cons_self _ _)

theorem C_value (h : clear k w) (a b : ℕ) :
    C (k+1) (runs b a w) = b * (a * C k w) := by
  rw [C_runs,no_more h,h,zero_add,zero_add]

theorem C_stop (h : clear k w) (a b : ℕ) : C (k+2) (runs b a w) = 0 := by
  rw [C_value (no_next (no_more h)),no_more h,mul_zero,mul_zero]

theorem initial_clear (h : C (k+1) w = 0)
    (b : w = [] ∨ ∃ t, w = 1 :: t) : clear k w := by
  rcases b with rfl|⟨t,rfl⟩
  · simp [clear]
  rw [C,alt_succ,front,ite_eq_left rfl] at h
  rw [clear,front,ite_eq_right (by decide : (0:Fin 2) ≠ 1)]
  omega

theorem double_zero (h : clear k w) (a : ℕ) :
    2*multiplicity (0 :: 0 :: alternating k) (replicate (a+1) 0 ++ w) =
      (a+1) * C k w * a := by
  have e := absent h (sublist_cons_self 0 _)
  induction a with
  | zero =>
    rw [replicate_succ,cons_append,front,ite_eq_left rfl,count_zeros,h]
    simp [e]
  | succ a ih =>
    rw [replicate_succ,cons_append,front,ite_eq_left rfl,count_zeros,h,zero_add,
      mul_add,ih]
    ring

theorem doubled_first (h : clear k w) (a b : ℕ) :
    2*doubled (0 : Fin (k+1)) (runs b (a+1) w) =
      C (k+1) (runs b (a+1) w) * a := by
  have e := absent h (sublist_cons_self 0 _)
  have e' := absent e (sublist_cons_self 1 _)
  change 2*multiplicity (extra (0 : Fin (k+1))) _ = _
  rw [extra_zero,count_runs,e',zero_add,C_value h,mul_left_comm 2 b,double_zero h]
  ring

theorem doubled_later (h : clear k w) (i : Fin k) (a b : ℕ) :
    doubled i.succ (runs b a w) = b * (a * doubled i w) := by
  have z := absent h ((longer i).cons_cons 0)
  have e := absent z (sublist_cons_self 1 _)
  change multiplicity (extra i.succ) _ = _
  rw [extra_succ,count_runs,e,zero_add,take_front 0,z,zero_add]
  · rfl
  intro n
  obtain ⟨t,b⟩ := extra_head i
  rw [b]
  exact skip_front _ _ (by decide) _ _ _

theorem begins (x : Fin 2) (w : Word 2) :
    ∃ a u, w = replicate a x ++ u ∧ (u = [] ∨ ∃ b v, u = b::v ∧ b ≠ x) := by
  induction w with
  | nil => exact ⟨0,[],rfl,Or.inl rfl⟩
  | cons b v ih =>
    by_cases e : b = x
    · obtain ⟨a,u,rfl,h⟩ := ih
      exact ⟨a+1,u,by rw [e,replicate_succ,cons_append],h⟩
    exact ⟨0,b::v,rfl,Or.inr ⟨b,v,rfl,e⟩⟩

theorem decompose (l : 0 < C (k+1) w) :
    ∃ n b a v, w = replicate n 0 ++ runs (b+1) (a+1) v ∧
      (v = [] ∨ ∃ t, v = 1::t) := by
  obtain ⟨n,u,rfl,d⟩ := begins 0 w
  rw [C,alt_succ,skip_front _ _ (by decide)] at l
  rcases d with rfl|⟨z,t,rfl,e⟩
  · simp at l
  have f : z=1 := by fin_cases z <;> simp_all
  subst z
  obtain ⟨b,u,rfl,d⟩ := begins 1 t
  rcases d with rfl|⟨z,t,rfl,e⟩
  · rw [← cons_append,← replicate_succ,← alt_succ,← C,
      show replicate (b+1) 1 ++ [] = runs (b+1) 0 [] from rfl,C_value (by simp [clear])] at l
    simp at l
  have f : z=0 := by fin_cases z <;> simp_all
  subst z
  obtain ⟨a,v,rfl,d⟩ := begins 0 t
  refine ⟨n,b,a,v,rfl,?_⟩
  rcases d with rfl|⟨z,t,rfl,e⟩
  · exact Or.inl rfl
  exact Or.inr ⟨t,by rw [show z = 1 by fin_cases z <;> simp_all]⟩

end Subseq
end FeedbackProof
end
