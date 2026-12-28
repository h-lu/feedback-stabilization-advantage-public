module

public import FeedbackRates.Proofs.ResidueIndicators

/-!
# Integer binomial coefficients of a total carry count in an arbitrary frame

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

namespace Window
variable {X : Type}

variable (F : Frame X) {a b : X → ℕ} {s t : X → ℤ}

def binomials (F : Frame X) (n : ℕ) (s : X → ℤ) : Prop :=
  ∀ k : ℕ, (fun x => ((n:A)^2)^k * (↑(Ring.choose (s x) k : ℤ):A)) ∈ F.ring

theorem binomials_const (n : ℕ) (c : ℤ) : binomials F n (fun _ => c) :=
  fun _ => F.const _ (((isIntegral_natCast _).pow _).pow _ |>.mul (isIntegral_intCast _))

theorem binomials_add (h : binomials F n s) (g : binomials F n t) :
    binomials F n (fun x => s x + t x) := by
  intro k
  let f := fun i : ℕ × ℕ => fun x =>
    ((n:A)^2)^i.1 * (↑(Ring.choose (s x) i.1 : ℤ):A) * (((n:A)^2)^i.2 * (↑(Ring.choose (t x) i.2 : ℤ):A))
  have e : (fun x => ((n:A)^2)^k * (↑(Ring.choose (s x + t x) k : ℤ):A)) =
      ∑ i ∈ Finset.antidiagonal k, f i := by
    funext x
    rw [Ring.add_choose_eq _ (Commute.all _ _),Int.cast_sum,Finset.mul_sum,Finset.sum_apply]
    refine Finset.sum_congr rfl fun i u => ?_
    rw [← Finset.mem_antidiagonal.mp u,pow_add,Int.cast_mul]
    unfold f
    ring
  rw [e]
  exact F.ring.sum_mem fun i _ => F.ring.mul_mem (h i.1) (g i.2)

theorem binomials_function (u : IsPrimitiveRoot z n) (p : 0 < n)
    (h : knows F z a) (g : knows F z b) (r : Fin n → Fin n → ℤ) :
    binomials F n (fun x => r (residue p a x) (residue p b x)) := by
  intro k
  cases k with
  | zero =>
    simp only [pow_zero,Ring.choose_zero_right,Int.cast_one,mul_one]
    exact F.ring.one_mem
  | succ k =>
    simp only [pow_succ ((n:A)^2),mul_assoc]
    exact F.ring.mul_mem (F.const _ (((isIntegral_natCast _).pow _).pow _))
      (double F u p h g (fun i j => (↑(Ring.choose (r i j) (k+1) : ℤ):A))
        (fun _ _ => isIntegral_intCast _))

theorem add_digit (u : IsPrimitiveRoot z n) (p : 0 < n)
    (h : knows F z a) (g : knows F z b) (l : ∀ x, a x < n)
    (d : binomials F n (fun x => (↑(b x / n):ℤ))) :
    binomials F n (fun x => (↑((a x + b x) / n):ℤ)) := by
  let k := fun (i j : Fin n) => if n ≤ i.val+j.val then (1:ℤ) else 0
  have r : (fun x => (↑((a x + b x) / n):ℤ)) =
      fun x => (↑(b x / n):ℤ) + k (residue p a x) (residue p b x) := by
    funext x
    rw [Nat.add_div p,Nat.div_eq_of_lt (l x),zero_add,Nat.cast_add]
    simp only [k,residue,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [r]
  exact binomials_add F d (binomials_function F u p h g k)

theorem carries (u : IsPrimitiveRoot z n) (p : 0 < n)
    (d : ι → X → ℕ) (h : ∀ i, knows F z (d i)) (l : ∀ i x, d i x < n)
    (I : Finset ι) :
    knows F z (fun x => ∑ i ∈ I, d i x) ∧
    binomials F n (fun x => (↑((∑ i ∈ I, d i x)/n):ℤ)) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Nat.zero_div,Nat.cast_zero]
    exact ⟨knows_zero F z,binomials_const F _ _⟩
  | @insert i I v ih =>
    simp only [Finset.sum_insert v]
    exact ⟨knows_add F (h i) ih.1,add_digit F u p (h i) ih.1 (l i) ih.2⟩

theorem offsets (u : IsPrimitiveRoot z n) (p : 0 < n)
    (d : ι → X → ℕ) (h : ∀ i, knows F z (d i)) (l : ∀ i x, d i x < n)
    (I : Finset ι) (c : ℤ) :
    binomials F n (fun x => (↑((∑ i ∈ I, d i x)/n):ℤ) + c) :=
  binomials_add F (carries F u p d h l I).2 (binomials_const F n c)

end Window

end Kummer
end FeedbackProof
end
