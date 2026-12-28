module

public import FeedbackRates.Proofs.Counters
public import FeedbackRates.Proofs.CutTest
public import FeedbackRates.Proofs.Stable

/-!
# Sparse output rows for the quadratic and affine tests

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

namespace Counted

theorem base (k : ℕ) : Counted fun w => (C k w:ℝ) := count _

theorem twice (i : Fin k) : Counted fun w => 2*(doubled i w:ℝ) :=
  (const Zval.two).mul (count (extra i))

theorem homogenize (p : MvPolynomial (Fin k) ℤ) : Counted (homogenized p) := by
  unfold homogenized
  apply Counted.sum
  intro t
  apply ((const (Zval.cast (p.coeff t))).mul ((base k).pow _)).mul
  exact Counted.prod _ (fun i => (twice i).pow (t i))

theorem errors (p : MvPolynomial (Fin k) ℤ) : Counted (error p) :=
  ((homogenize p).pow 2).add (((base k).pow 2).mul ((base (k+1)).pow 2))

theorem initial (p : MvPolynomial (Fin (k+1)) ℤ) : Counted fun w => 2 * wordTest p 0 w := by
  have h := ((const Zval.two).mul ((errors p).add
    ((twice (0:Fin (k+1))).pow 2))).sub ((base (k+1)).pow 2)
  convert h using 1
  ext w
  rw [test_error]
  push_cast
  ring

theorem intercept (p : MvPolynomial (Fin (k+2)) ℤ) : Counted (cutTest p 0) := by
  have h := ((((const Zval.one).add (twice (0:Fin (k+2)))).pow 2).mul
    (errors p)).sub ((base (k+2)).mul (twice (0:Fin (k+2))))
  convert h using 1
  ext w
  unfold cutTest
  ring

end Counted

open Pivot

theorem match_test (p : MvPolynomial (Fin (k+1)) ℤ) :
    ∃ d, ∃ P : Counter d, ∃ i j l : Fin d, i ≠ j ∧ j ≠ l ∧ i ≠ l ∧
      ∀ e : ℕ, ∀ w, wordTest p e w =
        dotProduct (((1/2:ℝ) • axis i + (e:ℝ) • ((-2:ℝ) • axis j)) +
          ((e:ℝ)^2) • axis l) (P.state w) := by
  obtain ⟨a,U,i,u⟩ := realize (Counted.initial p)
  obtain ⟨b,V,j,v⟩ := realize ((Counted.twice (0 : Fin (k+1))).mul (Counted.base (k+1)))
  obtain ⟨c,W,l,f⟩ := realize ((Counted.base (k+1)).pow 2)
  refine ⟨a+(b+c),U.cat (V.cat W),i.castAdd (b+c),(j.castAdd c).natAdd a,(l.natAdd b).natAdd a,
    by simp only [ne_eq, Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd];omega,by simp only [ne_eq, Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd];omega,by simp only [ne_eq, Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd];omega,fun e w => ?_⟩
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,axis_coord,Counter.cat_left,
    Counter.cat_right,u,v,f,test_error]
  push_cast
  ring

theorem match_cut (p : MvPolynomial (Fin (k+2)) ℤ) :
    ∃ d, ∃ P : Counter d, ∃ i j : Fin d, i ≠ j ∧
      ∀ t : ℝ, ∀ w, cutTest p t w = dotProduct (axis i + t • axis j) (P.state w) := by
  obtain ⟨a,U,i,u⟩ := realize (Counted.intercept p)
  obtain ⟨b,V,j,v⟩ := realize ((Counted.base (k+2)).mul
    ((Counted.base (k+2)).add (Counted.twice (1:Fin (k+2)))))
  refine ⟨a+b,U.cat V,i.castAdd b,j.natAdd a,by simp only [ne_eq, Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd];omega,fun t w => ?_⟩
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,axis_coord,Counter.cat_left,
    Counter.cat_right,u,v,cutTest]
  ring

end Subseq
end FeedbackProof
end
