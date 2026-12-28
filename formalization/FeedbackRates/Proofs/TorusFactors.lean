module

public import FeedbackRates.Proofs.TorusFlow

/-!
# Distinct translates of a factor with a zero on the torus

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus
open Real (exp log)
open MvPolynomial Module
variable {ι κ : Type} {n m r N L D : ℕ}

variable {p q g : Ring2} {s t : Fin 2 → ℝ} {x y α β : ℝ}

variable {w : Fin 2 → ℝ} {a : ι → Fin 2 → ℝ}

def size (p : Ring2) := degreeOf 0 p + degreeOf 1 p

theorem size_mul (h : p ≠ 0) (e : q ≠ 0) : size (p*q) = size p + size q := by
  unfold size
  rw [degreeOf_mul_eq h e,degreeOf_mul_eq h e]
  omega

theorem constant (h : size p = 0) : p = C (p.coeff 0) := by
  apply totalDegree_eq_zero_iff_eq_C.mp
  rw [totalDegree_eq_zero_iff]
  intro i hi j
  have u (l) := degreeOf_le_iff.mp (le_refl (degreeOf l p)) i hi
  unfold size at h
  fin_cases j
  · exact Nat.eq_zero_of_le_zero ((u 0).trans (by omega))
  exact Nat.eq_zero_of_le_zero ((u 1).trans (by omega))

theorem unit_constant (h : IsUnit p) : p = C (p.coeff 0) := by
  obtain ⟨q,m⟩ := h.exists_right_inv
  have z : q ≠ 0 := by intro u; simp [u] at m
  have r := congrArg totalDegree m
  rw [totalDegree_mul_of_isDomain h.ne_zero z,totalDegree_one] at r
  exact totalDegree_eq_zero_iff_eq_C.mp (by omega)

theorem size_pos (k : Irreducible p) : 0 < size p := by
  by_contra! l
  have u := constant (Nat.eq_zero_of_le_zero l)
  have z : p.coeff 0 ≠ 0 := by
    intro e
    rw [e,map_zero] at u
    exact k.ne_zero u
  exact k.not_isUnit (u.symm ▸ (isUnit_iff_ne_zero.mpr z).map C)

theorem distinct_slope (k : Irrational α) : Function.Injective (slope α) := by
  intro a b h
  have w : (((a 1:ℤ)-b 1:ℤ):ℝ)*α + (((a 0:ℤ)-b 0:ℤ):ℝ)*1 = 0 := by
    push_cast
    unfold slope at h
    linarith
  obtain ⟨m,n⟩ := LogMatrix.nontrivial one_ne_zero
    (show Irrational (α/1) by rwa [div_one]) w
  ext i
  fin_cases i
  · exact_mod_cast sub_eq_zero.mp n
  exact_mod_cast sub_eq_zero.mp m

theorem two_support (h : p ≠ 0) (e : aeval (node α x) p = (0:ℝ)) :
    ∃ a ∈ p.support, ∃ b ∈ p.support, a ≠ b := by
  obtain ⟨a,u⟩ := support_nonempty.mpr h
  refine ⟨a,u,?_⟩
  by_contra! z
  have k : p.support = {a} := by
    ext i
    exact ⟨fun b => Finset.mem_singleton.mpr (z _ b).symm,
      fun b => (Finset.mem_singleton.mp b).symm ▸ u⟩
  rw [p.as_sum,k,Finset.sum_singleton,aeval_monomial,point_value] at e
  exact mem_support_iff.mp u ((mul_eq_zero.mp e).resolve_right (Real.exp_pos _).ne')

theorem free (k : Irrational α) (h : p ≠ 0) (z : aeval (node α x) p = (0:ℝ))
    {r t : ℝ} (u : Associated (shift α r p) (shift α t p)) : r = t := by
  obtain ⟨a,b,c,d,n⟩ := two_support h z
  obtain ⟨v,e⟩ := u
  have g (i : Power) (l : i ∈ p.support) :
      exp (slope α i * (t-r)) = v.val.coeff 0 := by
    rw [mul_sub,Real.exp_sub,div_eq_iff (Real.exp_pos _).ne']
    apply mul_left_cancel₀ (mem_support_iff.mp l)
    have j := congrArg (fun f : Ring2 => f.coeff i) e
    rw [mul_comm,unit_constant v.isUnit] at j
    change (C (v.val.coeff 0) * shift α r p).coeff i = _ at j
    rw [coeff_C_mul,shift_coeff,shift_coeff] at j
    linarith
  have w := Real.exp_injective ((g a b).trans (g c d).symm)
  exact (sub_eq_zero.mp (by
    by_contra lt
    exact n (distinct_slope k (mul_right_cancel₀ lt w)) : t-r = 0)).symm

end Torus
end FeedbackProof
end
