module

public import FeedbackRates.Proofs.CharacterTransfer
public import FeedbackRates.Proofs.QuadraticLine

/-!
# Interpolation tables for the two rational logarithm problems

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

variable {R : Type} [CommRing R]

namespace Shape
variable (q : Shape ι) [DecidableEq ι]

open Estimate Matrix

variable [Fintype ι] {x : ι → ℝ} {n m J : ℕ}


abbrev Box (m : ℕ) := Fin m × Fin m

def weights (i : Box m) (j : Box J) (l : ι) : ℕ :=
  (if l = q.a then i.1.val*j.1.val else 0) +
  (if l = q.c then i.2.val*j.1.val else 0) +
  (if l = q.d then i.1.val*j.2.val else 0) +
  (if l = q.b then i.2.val*j.2.val else 0)

omit [Fintype ι] in
theorem weights_le (i : Box m) (j : Box J) (l : ι) :
    q.weights i j l ≤ 4*(m*J) := by
  have a (i : Fin m) (j : Fin J) (v : ι) :
      (if l = v then i.val*j.val else 0) ≤ m*J := by
    split
    · exact Nat.mul_le_mul i.isLt.le j.isLt.le
    exact Nat.zero_le _
  unfold weights
  have := a i.1 j.1 q.a
  have := a i.2 j.1 q.c
  have := a i.1 j.2 q.d
  have := a i.2 j.2 q.b
  omega

def vals (x : ι → ℝ) (i : Box m) : ℝ :=
  i.1.val*x q.a+i.2.val*x q.c

def args (x : ι → ℝ) (n : ℕ) (j : Box J) : ℝ :=
  (j.1.val*x q.a+j.2.val*x q.d)/(x q.a*n)

omit [Fintype ι] in
theorem inject_pair {a b : ℝ} (g : Irrational (b/a)) (z : a ≠ 0) :
    Function.Injective (fun i : Box m => i.1.val*a+i.2.val*b) := by
  rintro ⟨i,j⟩ ⟨u,v⟩ t
  have e : ((i.val:ℝ)-u.val)*a = (v.val-(j.val:ℝ))*b := by dsimp at t; linarith
  have s : j = v := by
    by_contra h
    have p : (v.val:ℝ)-j.val ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (Fin.val_ne_of_ne h).symm)
    apply g
    refine ⟨((i.val:ℚ)-u.val)/(v.val-(j.val:ℚ)),?_⟩
    push_cast
    rw [div_eq_div_iff p z,mul_comm b,e]
  subst v
  rw [sub_self,zero_mul] at e
  exact Prod.ext (Fin.ext (by exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right z))) rfl

omit [Fintype ι] [DecidableEq ι] in
theorem vals_injective (k : LinearIndependent ℚ x) :
    Function.Injective (q.vals (m:=m) x) :=
  inject_pair (irrational_pair k q.ac.symm) (k.ne_zero _)

omit [Fintype ι] [DecidableEq ι] in
theorem args_injective (k : LinearIndependent ℚ x) (p : 0 < n) :
    Function.Injective (q.args (J:=J) x n) := by
  intro i j e
  apply inject_pair (irrational_pair k q.ad.symm) (k.ne_zero _) (m:=J)
  exact (div_left_inj₀ (mul_ne_zero (k.ne_zero _) (by positivity : (n:ℝ) ≠ 0))).mp e

theorem pair_identity (h : q.quad x = 0) (z : x q.a ≠ 0)
    (i : Box m) (j : Box J) :
    pairing n x (q.weights i j) = q.vals x i*q.args x n j := by
  have h' : x q.b = x q.c*x q.d/x q.a :=
    (eq_div_iff z).mpr ((mul_comm _ _).trans (sub_eq_zero.mp h))
  simp only [pairing,weights,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_mul,add_mul,
    ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [vals,args,h']
  field_simp
  ring

theorem ranked (h : q.quad x = 0) (k : LinearIndependent ℚ x) (p : 0 < n)
    (e : marked n x r) :
    (radicalTable r (q.weights (m:=m) (J:=J))).rank = min (m^2) (J^2) := by
  simpa [Box,sq] using table_rank e (q.pair_identity h (k.ne_zero _))
    (q.vals_injective (m:=m) k) (q.args_injective (J:=J) k p)

end Shape

end Kummer
end FeedbackProof
end
