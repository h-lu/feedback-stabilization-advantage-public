module

public import FeedbackRates.Proofs.ConePade
public import FeedbackRates.Proofs.ConeInitial

/-!
# Finite sections of a lattice cone and stability of their coefficients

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

variable {p q f g : Ring2 R} {α : ℝ}

def agree (N : ℕ) (p q : Ring2 R) := ∀ i ≤ (N,N), p.coeff i = q.coeff i

theorem low_mul (h : low p N) (q : Ring2 R) : low (p*q) N := by
  intro i hi
  by_contra e
  obtain ⟨j,u,k,_,rfl⟩ := mul_support (Finsupp.mem_support_iff.mpr e)
  exact Finsupp.mem_support_iff.mp u (h j
    ⟨(Nat.le_add_right _ _).trans hi.1,(Nat.le_add_right _ _).trans hi.2⟩)

theorem agree_iff : agree N p q ↔ low (p-q) N := by
  simp only [agree,low,coeff_sub,Finsupp.sub_apply,sub_eq_zero]

theorem agree.mul (a : agree N p q) (b : agree N f g) : agree N (p*f) (q*g) := by
  intro i hi
  have t := low_mul (agree_iff.mp a) f i hi
  have u := low_mul (agree_iff.mp b) q i hi
  rw [sub_mul,coeff_sub,Finsupp.sub_apply,sub_eq_zero] at t
  rw [mul_comm,mul_sub,coeff_sub,Finsupp.sub_apply,sub_eq_zero] at u
  exact t.trans u

theorem agree.pow (h : agree N p q) (k : ℕ) : agree N (p^k) (q^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; exact fun _ _ => rfl
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem agree.expand {p q : Poly} (h : agree N p q) (P : Pattern D) :
    agree N (Cone.expand P p) (Cone.expand P q) := by
  intro i hi
  rw [Cone.expand,Cone.expand,coeff_sum_at,coeff_sum_at]
  exact Finset.sum_congr rfl fun t _ =>
    (agree.mul (p := single (xy t.1) (P t)) (q := single (xy t.1) (P t))
      (fun _ _ => rfl) (h.pow _)) _ hi

def insideCone (α : ℝ) (i : Point) := 0 < i.2 ∧ (i.2:ℝ) < i.1*α

def points (α : ℝ) (N : ℕ) : Finset Point := by
  classical
  exact (Finset.Iic ((N,N) : Point)).filter (insideCone α)

theorem mem_points : i ∈ points α N ↔ i ≤ (N,N) ∧ insideCone α i := by
  simp only [points,Finset.mem_filter,Finset.mem_Iic]

def delta (i : Point) : Coef := single i 1 - 1

def sectionP (α : ℝ) (N : ℕ) : Poly := ∑ i ∈ points α N, single i (delta i)

theorem delta_ne (h : insideCone α i) : delta i ≠ 0 := by
  have n : i ≠ 0 := fun g => h.1.ne (congrArg Prod.snd g.symm)
  intro e
  rw [delta,sub_eq_zero,one_eq] at e
  have k := congrArg (fun p : Coef => p.coeff i) e
  simp [n.symm] at k

theorem section_at (α : ℝ) (N : ℕ) (i : Point) :
    (sectionP α N).coeff i = if i ∈ points α N then delta i else 0 := by
  rw [sectionP,coeff_sum_at]
  by_cases e : i ∈ points α N
  · rw [ite_eq_left e,Finset.sum_eq_single_of_mem i e]
    · simp
    exact fun j _ ne => by simp [ne]
  rw [ite_eq_right e]
  exact Finset.sum_eq_zero fun j hj => by simp [show j ≠ i by exact fun t => e (t ▸ hj)]

theorem section_mem : i ∈ (sectionP α N).coeff.support ↔ i ∈ points α N := by
  rw [Finsupp.mem_support_iff,section_at]
  by_cases e : i ∈ points α N
  · simp [e,delta_ne (mem_points.mp e).2]
  simp [e]

theorem sect_agree (α : ℝ) (h : N ≤ n) : agree N (sectionP α n) (sectionP α N) := by
  intro i g
  have t := g.trans (show ((N,N):Point) ≤ (n,n) from ⟨h,h⟩)
  rw [section_at,section_at]
  by_cases e : insideCone α i
  · rw [ite_eq_left (mem_points.mpr ⟨t,e⟩),ite_eq_left (mem_points.mpr ⟨g,e⟩)]
  rw [ite_eq_right (fun h => e (mem_points.mp h).2),ite_eq_right (fun h => e (mem_points.mp h).2)]

theorem section_excess (α : ℝ) (n : ℕ) : excess 0 (sectionP α n) := by
  intro i j h
  rw [section_at] at h
  split at h
  · rw [delta,one_eq,Finsupp.mem_support_iff,coeff_sub,Finsupp.sub_apply,
      coeff_single,coeff_single,Finsupp.single_apply,Finsupp.single_apply] at h
    by_cases e : i=j
    · rw [e]; exact le_rfl
    by_cases t : (0:Point)=j
    · rw [← t]; exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    simp [e,t] at h
  simp at h

end Cone
end FeedbackProof
end
