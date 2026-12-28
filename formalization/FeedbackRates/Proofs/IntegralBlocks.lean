module

public import FeedbackRates.Proofs.BlockAction
public import FeedbackRates.Proofs.Integral

/-!
# Closure of the integer lattice in direct sums and products

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

def Zval (x : ℝ) := ∃ n : ℤ, x = n

namespace Zval
variable {x y : ℝ}

@[simp] theorem cast (z : ℤ) : Zval z := ⟨z,rfl⟩
@[simp] theorem nat (n : ℕ) : Zval n := ⟨n,by simp⟩
@[simp] theorem zero : Zval 0 := ⟨0,by simp⟩
@[simp] theorem one : Zval 1 := ⟨1,by simp⟩
@[simp] theorem two : Zval 2 := ⟨2,by simp⟩
@[simp] theorem four : Zval 4 := ⟨4,by simp⟩

@[simp] theorem mul (a : Zval x) (b : Zval y) : Zval (x*y) := by
  obtain ⟨i,rfl⟩ := a; obtain ⟨j,rfl⟩ := b
  exact ⟨i*j,by simp⟩

@[simp] theorem add (a : Zval x) (b : Zval y) : Zval (x+y) := by
  obtain ⟨i,rfl⟩ := a; obtain ⟨j,rfl⟩ := b
  exact ⟨i+j,by simp⟩

@[simp] theorem neg (a : Zval x) : Zval (-x) := by
  obtain ⟨i,rfl⟩ := a
  exact ⟨-i,by simp⟩

@[simp] theorem pow (a : Zval x) (n : ℕ) : Zval (x^n) := by
  obtain ⟨i,rfl⟩ := a
  exact ⟨i^n,by simp⟩

@[simp] theorem ite (p : Prop) [Decidable p] (a : Zval x) (b : Zval y) :
    Zval (if p then x else y) := by split <;> assumption

theorem sum {α : Type} [Fintype α] {f : α → ℝ} (h : ∀ i, Zval (f i)) :
    Zval (∑ i, f i) := by
  unfold Zval at h
  choose z e using h
  exact ⟨∑ i, z i,by simp [e]⟩

theorem matrix {a b c : ℕ} {M : Matrix (Fin a) (Fin b) ℝ} {N : Matrix (Fin b) (Fin c) ℝ}
    (h : ∀ i j, Zval (M i j)) (g : ∀ i j, Zval (N i j)) (i j) :
    Zval ((M * N) i j) :=
  sum fun t => (h i t).mul (g t j)

end Zval

theorem integral_smul {A : Family m d} (h : integral A) {x : ℝ} (z : Zval x) :
    integral (fun i => x • A i) :=
  fun i j l => z.mul (h i j l)

theorem integral_extend {A : Family m d} (h : integral A) {r : Fin m → Vec k}
    (z : ∀ i j, Zval (r i j)) : integral (extend A r) := by
  intro i j l
  change Zval _
  induction j using Fin.addCases <;> induction l using Fin.addCases
  · rw [Block.left]; exact h _ _ _
  all_goals simp [extend,Matrix.reindex_apply,Matrix.diagonal_apply,z]

theorem integral_append {A : Family m d} {B : Family k d} (h : integral A) (g : integral B) :
    integral (Fin.append A B) := by
  intro i
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact h _
  | right i => rw [Fin.append_right]; exact g _

theorem integral_put {A : Family m d} (h : integral A) (u : Slot m d)
    {t : ℝ} (z : Zval t) : integral (put A u t) := by
  intro i j l
  exact Zval.ite _ z (h i j l)

theorem append_inj {A : Family m d} {B : Family k d}
    (h : Function.Injective A) (g : Function.Injective B)
    (a : ∀ i j, A i ≠ B j) : Function.Injective (Fin.append A B) := by
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [a,fun i j => (a i j).symm,h.eq_iff,g.eq_iff]

@[simp] theorem sep_indices (i : Fin m) (j : Fin k) : Fin.natAdd m j ≠ Fin.castAdd k i := by
  simp [Fin.ext_iff]
  omega

theorem put_extend (A : Family m d) (r : Fin m → Vec k) (u : Slot m d) (t : ℝ) :
    extend (put A u t) r = put (extend A r)
      (u.1,Fin.castAdd k u.2.1,Fin.castAdd k u.2.2) t := by
  ext i j l
  induction j using Fin.addCases <;> induction l using Fin.addCases <;>
    simp [extend,Matrix.reindex_apply,put,Prod.ext_iff]

theorem put_append (A : Family m d) (B : Family k d) (u : Slot m d) (t : ℝ) :
    Fin.append (put A u t) B = put (Fin.append A B) (Fin.castAdd k u.1,u.2) t := by
  ext i j l
  induction i using Fin.addCases <;> simp [put,Prod.ext_iff]

theorem put_smul (A : Family m d) (u : Slot m d) (s t : ℝ) :
    (fun i => s • put A u t i) = put (fun i => s • A i) u (s*t) := by
  ext i j l
  simp [put,mul_ite]

end FeedbackProof
end
