module

public import FeedbackRates.Proofs.Coupling

/-!
# Recognizing a unique critical intersection

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Tri
open Real (exp log)
variable {A : Family m d} {B : Family 2 d} {p q x t s u : ℝ} {a b j : Fin d} {w v : Word m}

theorem max_at [NeZero d] (a : Fin d) (h : ∀ j, line B j p ≤ line B a p) :
    roof B p = line B a p := (roof_le h).antisymm (below _ _ _)

theorem recognize [NeZero d] (r : regular B) (h : upper B) (ab : a < b)
    (m : p ∈ Ioo (0:ℝ) 1) (e : line B a p = line B b p)
    (s : (line B a 1 < line B a 0 ∧ line B b 0 < line B b 1) ∨
      (line B a 0 < line B a 1 ∧ line B b 1 < line B b 0))
    (g : ∀ j, j ≠ a → j ≠ b → line B j p < line B a p) :
    critical B a b ∧ optimum B p ∧ line B a p = log (L B) := by
  have k : roof B p = line B a p := by
    apply max_at
    intro j
    by_cases t : j = a
    · rw [t]
    by_cases u : j = b
    · exact u.symm ▸ e.ge
    exact (g j t u).le
  have z (q) (v : q ≠ p) : roof B p < roof B q := by
    rcases s with ⟨l,u⟩|⟨l,u⟩
    · exact sharp k.symm (e.symm.trans k.symm) l u v
    exact sharp (e.symm.trans k.symm) k.symm u l v
  have o : optimum B p := ⟨Ioo_subset_Icc_self m,fun q _ => by
    rcases eq_or_ne q p with t|t
    · rw [t]
    exact (z q t).le⟩
  refine ⟨⟨r,h,ab,p,m,o,fun q i => by_contra fun n => (z _ n).not_ge (i.2 _ o.1),?_,?_,
    k.symm,e.symm.trans k.symm,fun j x y => (g j x y).trans_eq k.symm⟩,
    o,k.symm.trans (logL r h o)⟩ <;> rcases s with ⟨l,u⟩|⟨l,u⟩ <;> linarith

theorem endpoint [NeZero d] (i : p ∈ Icc (0:ℝ) 1)
    (h : ∀ j, line B j p ≤ line B a p)
    (g : ∀ q ∈ Icc (0:ℝ) 1, line B a p ≤ line B a q) : optimum B p :=
  ⟨i,fun q b => (max_at a h).le.trans ((g q b).trans (below _ _ _))⟩

theorem regular_diag (h : upper A) (r : ∀ i j, A i j j ≠ 0) : regular A := by
  intro i
  rw [Matrix.det_of_isUpperTriangular (show (A i).IsUpperTriangular from h i)]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => r i j

end Tri
end FeedbackProof
end
