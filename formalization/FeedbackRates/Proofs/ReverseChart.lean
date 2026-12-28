module

public import FeedbackRates.Proofs.OuterCrossing

/-!
# Transposition with reversed coordinates preserves the one-sided test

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

open Mech (safe Test)

theorem raw (z : positiveTri A) :
    safe (normalizedBlock A 0 2) ↔ safe A := by
  have e : normalizedBlock A 0 2 = fun i => ((A i 2 2)⁻¹) • A i := by
    ext i j k
    rw [Mech.normalized,Matrix.smul_apply,smul_eq_mul,div_eq_inv_mul]
  have p (w : Word 2) : 0 < (w.map fun i => (A i 2 2)⁻¹).prod :=
    List.prod_pos (by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact inv_pos.mpr (z.2.2 i 2))
  rw [e]
  constructor
  · rintro ⟨l,v,σ,u,n,k,g⟩
    refine ⟨l,v,σ,u,n,k,fun w => ?_⟩
    have h := g w
    rw [prod_scaled,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,mul_left_comm] at h
    exact nonneg_of_mul_nonneg_right h (p w)
  rintro ⟨l,v,σ,u,n,k,g⟩
  refine ⟨l,v,σ,u,n,k,fun w => ?_⟩
  rw [prod_scaled,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,mul_left_comm]
  exact mul_nonneg (p w).le (g w)

theorem eq_raw (z : positiveTri A) (h : critical A 0 2) : F A = L A ↔ safe A :=
  (Mech.safe_iff h).trans (raw z)

def mirror (P : Mat 3) : Mat 3 :=
  !![P 2 2, P 1 2, P 0 2; P 2 1, P 1 1, P 0 1; P 2 0, P 1 0, P 0 0]

def turn (z : Vec 3) : Vec 3 := ![z 2,z 1,z 0]

theorem mirror_one : mirror 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mirror]

theorem mirror_mul (P Q : Mat 3) : mirror (P*Q) = mirror Q * mirror P := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mirror,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

theorem turn_dot (P : Mat 3) (l v : Vec 3) :
    dotProduct (turn v) ((mirror P).mulVec (turn l)) = dotProduct l (P.mulVec v) := by
  simp [turn,mirror,Matrix.mulVec,dotProduct,Fin.sum_univ_three]; ring

def backwards (w : Word 2) := (w.map (fun i => 1-i)).reverse

theorem flip_prod (A : Family 2 3) (w : Word 2) :
    prod (reversePair A) w = mirror (prod A (backwards w)) := by
  induction w with
  | nil => simp [backwards,mirror_one]
  | cons i w ih =>
    have b : backwards (i::w) = backwards w ++ [1-i] := by simp [backwards]
    rw [prod_cons,ih,b,prod_append,prod_cons,prod_nil,Matrix.one_mul,mirror_mul]
    rfl

theorem flip_safe (h : safe A) : safe (reversePair A) := by
  obtain ⟨l,v,σ,u,n,k,g⟩ := h
  refine ⟨turn v,turn l,σ,n,u,k,fun w => ?_⟩
  rw [flip_prod,turn_dot]
  exact g _

theorem twice (A : Family 2 3) : reversePair (reversePair A) = A := by
  ext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

theorem flip_iff : safe (reversePair A) ↔ safe A :=
  ⟨fun h => twice A ▸ flip_safe h,flip_safe⟩

theorem reverse_pos (h : positiveTri A) : positiveTri (reversePair A) := by
  have tr : upper (reversePair A) := by
    intro i j k e
    have t := h.1 (1-i)
    fin_cases j <;> fin_cases k <;> norm_num at e
    · exact t 2 1 (by decide)
    · exact t 2 0 (by decide)
    exact t 1 0 (by decide)
  have p (i j) : 0 < reversePair A i j j := by
    fin_cases j
    · exact h.2.2 (1-i) 2
    · exact h.2.2 (1-i) 1
    exact h.2.2 (1-i) 0
  exact ⟨tr,regular_diag tr (fun i j => (p _ _).ne'),p⟩

theorem Ordered.reverse (z : Ordered A) : Ordered (reversePair A) := by
  refine ⟨reverse_pos z.pos,?_⟩
  have e := z.cross
  simp only [crossing,gt_iff_lt,max_lt_iff] at e ⊢
  exact ⟨⟨e.2.1,e.2.2⟩,e.1.1,e.1.2⟩

theorem reverse_line (A : Family 2 3) (j : Fin 3) (t : ℝ) :
    line (reversePair A) j (1-t) = line A (2-j) t := by
  have e : log |reversePair A 0 j j| = log |A 1 (2-j) (2-j)| ∧
      log |reversePair A 1 j j| = log |A 0 (2-j) (2-j)| := by
    fin_cases j <;> exact ⟨rfl,rfl⟩
  rw [line,e.1,e.2,line]
  ring

end Three
end FeedbackProof
end
