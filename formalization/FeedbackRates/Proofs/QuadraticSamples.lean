module

public import FeedbackRates.Proofs.QuadraticOrbit

/-!
# An integral inverse up to a fixed multiplier for the evaluation rows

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

def sample (j : Slot ι) : ι → ℕ :=
  match j with
  | none => 0
  | some none => Pi.single q.a 1 + Pi.single q.b 1
  | some (some i) => Pi.single i 1

def atSample (D : ℕ) (j : Slot ι) : ι → R := fun i => ↑(D*q.sample j i)

theorem at_zero (D : ℕ) : q.atSample (R:=R) D none = 0 := by
  ext i
  simp [atSample,sample]

theorem at_single (D : ℕ) (i : ι) :
    q.atSample (R:=R) D (some (some i)) = Pi.single i D := by
  ext j
  simp [atSample,sample,Pi.single_apply]

theorem at_sum (D : ℕ) :
    q.atSample (R:=R) D (some none) = Pi.single q.a D + Pi.single q.b D := by
  ext j
  simp [atSample,sample,Pi.single_apply,mul_add]

theorem unit_quad (D : ℕ) (i : ι) :
    q.quad (Pi.single i (D:R)) = -((if q.c = i ∧ q.d = i then 1 else 0) * (D:R)^2) := by
  simp only [quad,Pi.single_apply]
  have ab : (if q.a = i then (D:R) else 0) * (if q.b = i then (D:R) else 0) = 0 := by
    split_ifs with e f
    · exact (q.ab (e.trans f.symm)).elim
    all_goals simp
  rw [ab,zero_sub]
  by_cases h : q.c = i <;> by_cases k : q.d = i <;> simp [h,k,sq]

theorem double_quad (D : ℕ) :
    q.quad (Pi.single q.a (D:R)+Pi.single q.b (D:R)) = (D:R)^2 := by
  simp [quad,q.ab,q.ab.symm,q.ac.symm,q.ad.symm,q.bc.symm,q.bd.symm,sq]

variable [Fintype ι]

def table (D : ℕ) (u : Coords ι R) : Coords ι R := fun j => q.value u (q.atSample D j)

theorem unscale (D : ℕ) (u : Coords ι R) :
    q.table D u (some none) - q.table D u (some (some q.a)) -
      q.table D u (some (some q.b)) + q.table D u none = u (some none)*(D:R)^2 := by
  simp only [table,value,at_sum,at_zero,at_single,double_quad,unit_quad,Pi.add_apply,
    mul_add,Pi.zero_apply,mul_zero,Finset.sum_const_zero,Finset.sum_add_distrib,
    q.ac.symm,q.bc.symm,false_and,ite_false,zero_mul,neg_zero]
  simp [quad]
  ring

theorem recover (D : ℕ) (u : Coords ι R) (l : q.table D u = 0) (i : Slot ι) :
    u i * (D:R)^2 = 0 := by
  have k := q.unscale D u
  rw [l] at k
  simp only [Pi.zero_apply,sub_zero,add_zero] at k
  have b : u none = 0 := by
    simpa [table,value,at_zero,quad] using congrFun l none
  rcases i with _|(_|j)
  · simp [b]
  · exact k.symm
  have r := congrFun l (some (some j))
  simp only [table,value,at_single,unit_quad,b,zero_add,Pi.zero_apply] at r
  have u' : u (some (some j)) * (D:R) = 0 := by
    rw [mul_neg,mul_left_comm (u (some none)),← k,mul_zero,neg_zero,add_zero] at r
    simpa [Pi.single_apply,mul_ite] using r
  rw [sq,← mul_assoc,u',zero_mul]

theorem table_sub (D : ℕ) (u v : Coords ι R) :
    q.table D (u-v) = q.table D u - q.table D v := by
  ext j
  simp only [Pi.sub_apply,table,value,sub_mul,Finset.sum_sub_distrib]
  ring

theorem table_injective [IsDomain R] [CharZero R] (p : 0 < D) :
    Function.Injective (q.table (R := R) D) := by
  intro u v e
  have h : q.table D (u-v) = 0 := by rw [q.table_sub,e,sub_self]
  have f : (D:R) ≠ 0 := Nat.cast_ne_zero.mpr p.ne'
  ext i
  exact sub_eq_zero.mp ((mul_eq_zero.mp (q.recover D _ h i)).resolve_right (pow_ne_zero _ f))

end Shape

end Kummer
end FeedbackProof
end
