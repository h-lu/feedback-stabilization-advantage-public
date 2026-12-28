module

public import FeedbackRates.Proofs.OrderedGain

/-!
# Rational chart coefficients and the upper unitriangular basis

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Three
open Tri
open Real (log)
variable {A B : Family 2 3} {a b r s c d' u v t x y : ℝ} {P Q : Mat 3}

def normEntry (A : Family 2 3) (i : Fin 2) (j k : Fin 3) := A i j k / A i 2 2

def shear (A : Family 2 3) := normEntry A 0 0 1 / (top A - mid₀ A)

def translate (A : Family 2 3) :=
  if mid₀ A = 1 then normEntry A 1 1 2 / (mid₁ A - 1)
  else normEntry A 0 1 2 / (mid₀ A - 1)

def move (A : Family 2 3) :=
  (normEntry A 0 0 2 + shear A * normEntry A 0 1 2) / (top A - 1)

def C (A : Family 2 3) := normEntry A 0 1 2 + (1-mid₀ A) * translate A
def D (A : Family 2 3) := normEntry A 1 1 2 + (1-mid₁ A) * translate A
def U (A : Family 2 3) := normEntry A 1 0 1 + (mid₁ A - bot A) * shear A
def V (A : Family 2 3) := normEntry A 1 0 2 + shear A * normEntry A 1 1 2 +
  (1-bot A) * move A - U A * translate A

def basis (A : Family 2 3) : Mat 3 := !![1,shear A,move A; 0,1,translate A; 0,0,1]

def target (A : Family 2 3) :=
  chart (top A) (bot A) (mid₀ A) (mid₁ A) (C A) (D A) (U A) (V A)

theorem ratio_zero (g : seriesData (top A) (bot A) (mid₀ A) (mid₁ A)) :
    if mid₀ A = 1 then D A = 0 else C A = 0 := by
  split
  · rename_i h
    have t := sub_ne_zero.mpr (g.small h.ge).ne
    rw [D,translate,ite_eq_left h,← neg_sub (mid₁ A),neg_mul,mul_div_cancel₀ _ t,add_neg_cancel]
  rename_i h
  rw [C,translate,ite_eq_right h,← neg_sub (mid₀ A),neg_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr h),
    add_neg_cancel]

theorem transform (a b r s e f g j k l x y z : ℝ)
    (w : x*(a-r) = e) (t : z*(a-1) = f+x*g) :
    let P : Mat 3 := !![1,x,z;0,1,y;0,0,1]
    let T := duo !![a,e,f;0,r,g;0,0,1] !![b,j,k;0,s,l;0,0,1]
    let U := j+(s-b)*x
    let S := chart a b r s (g+(1-r)*y) (l+(1-s)*y) U (k+x*l+(1-b)*z-U*y)
    ∀ i, P * T i = S i * P := by
  intro P T U S i
  ext u v
  fin_cases i <;> fin_cases u <;> fin_cases v <;>
    simp [P,T,S,U,duo,chart,Matrix.mul_apply,Fin.sum_univ_three] <;> linarith only [w,t]

theorem as_word (h : positiveTri A) :
    normalizedBlock A 0 2 =
      duo !![top A,normEntry A 0 0 1,normEntry A 0 0 2;0,mid₀ A,normEntry A 0 1 2;0,0,1]
        !![bot A,normEntry A 1 0 1,normEntry A 1 0 2;0,mid₁ A,normEntry A 1 1 2;0,0,1] := by
  ext i j k
  rw [Mech.normalized]
  have m := h.1 i 1 0 (by decide)
  have n := h.1 i 2 0 (by decide)
  have p := h.1 i 2 1 (by decide)
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl |
    simp_all [duo,div_self (h.2.2 _ _).ne']

theorem enter (z : Ready A) (e : A 0 1 1 ≠ A 0 0 0) :
    inChart A (top A) (bot A) (mid₀ A) (mid₁ A) (C A) (D A) (U A) (V A) := by
  have g := z.good e
  refine ⟨g,ratio_zero g,basis A,?_,?_,?_⟩
  · simp [basis,Matrix.det_fin_three]
  · intro i j lt; fin_cases i <;> fin_cases j <;> first | rfl | norm_num at lt
  have t : ∀ i, basis A * normalizedBlock A 0 2 i = target A i * basis A := by
    rw [as_word z.pos]
    exact transform _ _ _ _ _ _ _ _ _ _ (shear A) (translate A) (move A)
      (div_mul_cancel₀ _ (sub_ne_zero.mpr g.ra.symm)) (div_mul_cancel₀ _ (sub_pos.mpr g.a1).ne')
  intro i
  have n : A i = A i 2 2 • normalizedBlock A 0 2 i := by
    ext j k
    rw [Matrix.smul_apply,smul_eq_mul,Mech.normalized,mul_div_cancel₀ _ (z.pos.2.2 _ _).ne']
  conv => lhs; rhs; rw [n]
  rw [Matrix.mul_smul,t]
  rfl

end Three
end FeedbackProof
end
