module

public import FeedbackRates.Proofs.SubsequenceCounts
public import FeedbackRates.Proofs.IntegralBlocks

/-!
# Integer word polynomials via iterated right differences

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

abbrev Fun := Word 2 → ℝ

def diff (f : Fun) (i : Fin 2) : Fun := fun w => f (w ++ [i]) - f w

def degree : ℕ → Fun → Prop
  | 0,f => ∀ w, f w = 0
  | n+1,f => ∀ i, degree n (diff f i)

def Counted (f : Fun) : Prop := (∀ w, Zval (f w)) ∧ ∃ n, degree n f

variable {f g : Fun}

theorem degree_zero (n : ℕ) : degree n (fun _ => 0) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    rw [degree]
    intro i
    unfold diff
    simpa only [sub_self]

theorem degree_lift (h : degree n f) (q : n ≤ m) : degree m f := by
  induction n generalizing m f with
  | zero =>
    rw [show f = (fun _ => 0) from funext (by simpa [degree] using h)]
    exact degree_zero _
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [degree] at h ⊢
      exact fun i => ih (h i) (by omega)

theorem degree_add (u : degree n f) (v : degree n g) : degree n (fun w => f w + g w) := by
  induction n generalizing f g with
  | zero =>
    simp [degree] at *
    simp [u,v]
  | succ n ih =>
    rw [degree] at *
    intro i
    have h := ih (u i) (v i)
    convert h using 1
    ext w
    simp [diff];ring

theorem degree_mul (u : degree n f) (v : degree m g) :
    degree (n+m) (fun w => f w * g w) := by
  induction n generalizing f m g with
  | zero =>
    rw [degree] at u
    simpa only [u,zero_mul] using (degree_zero (0+m))
  | succ n ih =>
    induction m generalizing g with
    | zero =>
      rw [degree] at v
      simp only [v,mul_zero]
      exact degree_zero _
    | succ m jh =>
      have v' := v
      rw [degree] at v
      rw [Nat.add_succ,degree]
      intro i
      have b := (show ∀ i, degree n (diff f i) by simpa only [degree] using u) i
      have d := ih b v'
      have e := jh (v i)
      have h := degree_add (degree_add (degree_lift d (show n+(m+1)≤n+1+m by omega)) e)
        (degree_lift (ih b (v i)) (by omega))
      convert h using 1
      ext x
      simp [diff];ring

namespace Counted

theorem const {x : ℝ} (h : Zval x) : Counted fun _ => x :=
  ⟨fun _ => h,1,by simp [degree,diff]⟩

theorem add (a : Counted f) (b : Counted g) : Counted fun w => f w+g w := by
  obtain ⟨n,u⟩ := a.2
  obtain ⟨m,v⟩ := b.2
  exact ⟨fun w => Zval.add (a.1 w) (b.1 w),max n m,
    degree_add (degree_lift u (le_max_left _ _)) (degree_lift v (le_max_right _ _))⟩

theorem neg (a : Counted f) : Counted fun w => -f w := by
  obtain ⟨n,u⟩ := a.2
  refine ⟨fun w => Zval.neg (a.1 w),1+n,?_⟩
  simpa only [neg_one_mul] using
    degree_mul (show degree 1 (fun _ => (-1:ℝ)) by simp [degree,diff]) u

theorem sub (a : Counted f) (b : Counted g) : Counted fun w => f w-g w :=
  by simpa only [sub_eq_add_neg] using a.add b.neg

theorem mul (a : Counted f) (b : Counted g) : Counted fun w => f w*g w := by
  obtain ⟨n,u⟩ := a.2
  obtain ⟨m,v⟩ := b.2
  exact ⟨fun w => Zval.mul (a.1 w) (b.1 w),_,degree_mul u v⟩

theorem pow (a : Counted f) (n : ℕ) : Counted fun w => f w ^ n := by
  induction n with
  | zero => simpa using const Zval.one
  | succ n ih => simpa only [pow_succ] using ih.mul a

variable {α : Type}
theorem sum (s : Finset α) {v : α → Fun} (b : ∀ i, Counted (v i)) :
    Counted fun w => ∑ i ∈ s, v i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const Zval.zero
  | @insert i s e ih => simpa only [Finset.sum_insert e] using (b i).add ih

theorem prod (s : Finset α) {v : α → Fun} (b : ∀ i, Counted (v i)) :
    Counted fun w => ∏ i ∈ s, v i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const Zval.one
  | @insert i s e ih => simpa only [Finset.prod_insert e] using (b i).mul ih

theorem count (ξ : Word 2) : Counted fun w => (multiplicity ξ w : ℝ) := by
  refine ⟨fun _ => Zval.nat _,ξ.length+1,?_⟩
  induction ξ using List.reverseRecOn with
  | nil => simp [degree,diff]
  | append_singleton ξ a ih =>
    rw [degree]
    intro b
    unfold diff
    by_cases h : a=b
    · simpa [back,h] using ih
    simp only [back,ite_eq_right h,add_zero,sub_self]
    exact degree_zero _

end Counted

end Subseq
end FeedbackProof
end
