module

public import FeedbackRates.Proofs.ConeRings

/-!
# Unique terms of least weight and multiplication of polynomials

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cone
open AddMonoidAlgebra
open scoped Pointwise
variable {R : Type} [CommRing R] {ι : Type} {i j k : Point} {n N D : ℕ}

def wt (x y : ℝ) : Point →+ ℝ where
  toFun i := i.1*x+i.2*y
  map_zero' := by simp
  map_add' u v := by simp; ring

theorem wt_formula (x y : ℝ) (i : Point) : wt x y i = i.1*x+i.2*y := rfl

theorem wt_inj {x : ℝ} (h : Irrational x) : Function.Injective (wt x (-1)) := by
  rintro ⟨i,j⟩ ⟨u,v⟩ e
  simp only [wt_formula] at e
  by_cases b : i = u
  · subst u
    have g : (j:ℝ) = v := by linarith
    exact Prod.ext rfl (by exact_mod_cast g)
  have a : (i:ℝ) ≠ u := by exact_mod_cast b
  exfalso
  refine h ⟨((j:ℚ)-v)/(i-u),?_⟩
  push_cast
  rw [div_eq_iff (sub_ne_zero.mpr a)]
  linarith

theorem wt_inj' {x : ℝ} (h : Irrational x) : Function.Injective (wt 1 x) := by
  rintro ⟨i,j⟩ ⟨u,v⟩ e
  apply Prod.ext
  · have y : (j,u) = (v,i) := wt_inj h (by
      simp only [wt_formula] at e ⊢; linarith)
    exact (congrArg Prod.snd y).symm
  have y : (j,u) = (v,i) := wt_inj h (by
    simp only [wt_formula] at e ⊢; linarith)
  exact congrArg Prod.fst y

structure Initial (w : Point →+ ℝ) (p : Ring2 R) (i : Point) : Prop where
  mem : i ∈ p.coeff.support
  lt : ∀ j ∈ p.coeff.support, j ≠ i → w i < w j

variable {w : Point →+ ℝ} {p q : Ring2 R}

theorem Initial.le (h : Initial w p i) (m : j ∈ p.coeff.support) : w i ≤ w j := by
  by_cases e : j = i
  · exact e.symm ▸ le_rfl
  exact (h.lt _ m e).le

theorem init_atom {a : R} (g : a ≠ 0) (w : Point →+ ℝ) (i : Point) :
    Initial w (single i a) i := by
  exact ⟨by simpa using g,fun _ m ne => False.elim (ne (atom_support m).symm)⟩

theorem Initial.mul [IsDomain R] (a : Initial w p i) (b : Initial w q j) :
    Initial w (p*q) (i+j) := by
  constructor
  · have f (u) (hu : u ∈ p.coeff.support) (v) (hv : v ∈ q.coeff.support) (eq : u+v=i+j) :
        u=i := by
      by_contra e
      have g := add_lt_add_of_lt_of_le (a.lt u hu e) (b.le hv)
      rw [← map_add,← map_add,eq] at g
      exact lt_irrefl _ g
    rw [Finsupp.mem_support_iff,mul_index a.mem b.mem f]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp a.mem) (Finsupp.mem_support_iff.mp b.mem)
  intro k m ne
  obtain ⟨u,hu,v,hv,rfl⟩ := mul_support m
  rw [map_add,map_add]
  by_cases e : u = i
  · subst u
    exact add_lt_add_of_le_of_lt le_rfl (b.lt _ hv (fun g => ne (g ▸ rfl)))
  exact add_lt_add_of_lt_of_le (a.lt _ hu e) (b.le hv)

theorem Initial.pow [IsDomain R] (a : Initial w p i) (n : ℕ) :
    Initial w (p^n) (n • i) := by
  induction n with
  | zero =>
    rw [pow_zero,zero_smul,one_eq]
    exact init_atom one_ne_zero _ _
  | succ n ih =>
    rw [pow_succ,succ_nsmul]
    exact ih.mul a

theorem init_sum [DecidableEq ι] (s : Finset ι) (f : ι → Ring2 R) {j : ι} (m : j ∈ s)
    (a : Initial w (f j) i)
    (h : ∀ t ∈ s, t ≠ j → ∀ k ∈ (f t).coeff.support, w i < w k) :
    Initial w (∑ t ∈ s, f t) i := by
  constructor
  · rw [Finsupp.mem_support_iff,coeff_sum_at,Finset.sum_eq_single_of_mem j m]
    · exact Finsupp.mem_support_iff.mp a.mem
    intro t ht e
    by_contra b
    exact lt_irrefl _ (h t ht e i (Finsupp.mem_support_iff.mpr b))
  intro k g ne
  obtain ⟨t,ht,l⟩ := sum_support g
  by_cases e : t = j
  · subst t
    exact a.lt _ l ne
  exact h _ ht e k l

end Cone
end FeedbackProof
end
