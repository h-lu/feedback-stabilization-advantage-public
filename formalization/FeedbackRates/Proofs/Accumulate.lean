module

public import FeedbackRates.Proofs.Truncate

/-!
# Successive block choices with a sublinear excess in every component

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Block
variable {A : Family m d} {r : Fin m → Vec k} {a b s t : ℝ} {w : Word m} {x : Vec d} {y : Vec k} {q : Bool}

open Real (exp)
variable {C : ℝ} [NeZero d]

theorem direction (A : Family m d) (x : Vec d) (u : Word m) (q : Bool) :
    ∃ y : Vec d, ‖y‖ = 1 ∧ ∀ v, size q A (u ++ v) x ≤ size q A u x * size q A v y := by
  obtain ⟨z,hz⟩ := unit_exists (d := d)
  cases q
  · refine ⟨z,hz,fun v => ?_⟩
    simpa [size,prod_append,mul_comm] using pi_norm.op_mul (prod A v) (prod A u)
  let y := (prod A u).mulVec x
  by_cases e : y = 0
  · refine ⟨z,hz,fun v => ?_⟩
    unfold y at e
    simp [size,prod_act,e]
  refine ⟨_,pi_norm.unit e,fun v => ?_⟩
  rw [show size true A (u ++ v) x = ‖(prod A v).mulVec y‖ by simp [size,prod_act,y]]
  change _ ≤ ‖y‖ * ‖(prod A v).mulVec (‖y‖⁻¹ • y)‖
  rw [Matrix.mulVec_smul,norm_smul,Real.norm_of_nonneg (by positivity),
    mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr e)]

theorem successive (b : bounded q A r s C) (hx : ‖x‖ = 1) (n : ℕ) :
    ∃ (w : Word m) (z : Weight k), n ≤ w.length ∧ normSq (pos z) ≤ n*C ∧
      size q A w x ≤ exp (s*w.length + z.1) ∧
      ∀ j, logs r w j ≤ s*w.length + z.2 j := by
  induction n with
  | zero =>
    refine ⟨[],0,by simp,by simp [normSq,dot,pos],?_,by simp [logs,cost]⟩
    cases q <;> simp [size,hx,pi_norm.op_one]
  | succ n ih =>
    obtain ⟨w,z,ln,energy,u,v⟩ := ih
    obtain ⟨y,hy,dy⟩ := direction A x w q
    obtain ⟨θ,hθ,hz⟩ := simplex_scale z
    obtain ⟨p,g,ne,sq,neg,lb,ub⟩ := b θ hθ y hy
    refine ⟨w ++ p,z+g,by rw [List.length_append]; have := List.length_pos_iff.mpr ne; omega,
      (increase (hz g neg)).trans ?_,(dy _).trans ?_,fun j => ?_⟩
    · push_cast
      linarith
    · apply (mul_le_mul u lb (size_nn _ _ _ _) (Real.exp_pos _).le).trans_eq
      rw [← Real.exp_add,List.length_append,Nat.cast_add,Prod.fst_add]
      congr 1
      ring
    rw [List.length_append,Nat.cast_add,Prod.snd_add,Pi.add_apply,mul_add]
    have e : logs r (w ++ p) j = logs r w j + logs r p j := by simp [logs,cost]
    rw [e]
    linarith [v j,ub j]


theorem succeed [NeZero m] (pr : ∀ i j, 0 < r i j) (b : bounded q A r s C) (lt : s < t) :
    radius q (extend A r) < exp t := by
  obtain ⟨n,h⟩ := exists_nat_gt (max 0 (C/(t-s)^2))
  obtain ⟨pn,c⟩ := max_lt_iff.mp h
  have p := sub_pos.mpr lt
  have u := (div_lt_iff₀ (by positivity : 0 < (t-s)^2)).mp c
  have e : (n:ℝ)*C < ((t-s)*n)^2 :=
    (mul_lt_mul_of_pos_left u pn).trans_eq (by ring)
  apply (test (Real.exp_pos t)).mpr
  intro x hx
  obtain ⟨w,z,l,v,main,ext⟩ := successive b hx n
  obtain ⟨h,h'⟩ := coordinate_limit (mul_pos p pn) (v.trans_lt e)
  have a := mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ w.length by exact_mod_cast l) p.le
  refine ⟨w,List.length_pos_iff.mp (lt_of_lt_of_le (by exact_mod_cast pn) l),main.trans_lt ?_,fun j => ?_⟩
  · rw [← Real.exp_nat_mul,Real.exp_lt_exp]
    linarith
  rw [← exp_logs pr,← Real.exp_nat_mul,Real.exp_lt_exp]
  linarith [h' j,ext j]

end Block
end FeedbackProof
end
