module

public import FeedbackRates.Proofs.Discard

/-!
# Simultaneous return of two diagonal multipliers

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Couple
open Real (exp log)
open Pivot Tri
variable {A : Family 2 d} {a b i j : Fin d} {X Y w v : Word 2} {l x y : Vec d}
  {P Q : Mat d} {p q t s u : ℝ}

theorem recur_logs (a b : ℝ) (pa : 0 < a) (pb : b < 0) :
    ∃ u v : ℕ → ℕ, Tendsto u atTop atTop ∧ Tendsto v atTop atTop ∧
      Tendsto (fun n => u n * a + v n * b) atTop (𝓝 0) := by
  let ξ := a / (-b)
  have p : 0 < ξ := div_pos pa (neg_pos.mpr pb)
  let k (n : ℕ) := ⌊(n:ℝ)*ξ⌋₊
  let f (n : ℕ) := (n:ℝ)*ξ - k n
  have i (n) : f n ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le (by positivity)),by
      unfold f k; linarith [Nat.lt_floor_add_one ((n:ℝ)*ξ)]⟩
  obtain ⟨z,_,φ,t,l⟩ := isCompact_Icc.tendsto_subseq i
  let u (n) := φ (n+n) - φ n
  let v (n) := k (φ (n+n)) - k (φ n)
  have h : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  have hu : Tendsto u atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_sub_of_add_le (t.add_le_nat n n)) tendsto_id
  have d : Tendsto (fun n => f (φ (n+n))-f (φ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (l.comp h).sub l
  have e (n) : f (φ (n+n))-f (φ n) = u n*ξ - v n := by
    have j := t.monotone (Nat.le_add_right n n)
    have y : k (φ n) ≤ k (φ (n+n)) :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j) p.le)
    unfold f u v
    rw [Nat.cast_sub j,Nat.cast_sub y]
    ring
  simp only [e] at d
  have hv : Tendsto (fun n => (v n:ℝ)) atTop atTop := by
    have a' := ((tendsto_natCast_atTop_atTop.comp hu).atTop_mul_const p).atTop_add d.neg
    simpa only [Function.comp_def,neg_sub,add_sub_cancel] using a'
  refine ⟨u,v,tendsto_atTop_mono (fun _ => le_rfl) hu,?_,?_⟩
  · exact tendsto_atTop.mpr fun j => by
      simpa using hv.eventually (eventually_ge_atTop (j:ℝ))
  have b' := d.mul_const (-b)
  rw [zero_mul] at b'
  apply b'.congr'
  apply Eventually.of_forall
  intro n
  change (u n * ξ - v n)* -b = _
  rw [sub_mul,mul_assoc,show ξ * -b = a from div_mul_cancel₀ _ (neg_ne_zero.mpr pb.ne)]
  ring

structure Times (A : Family 2 d) (a b : Fin d) (X Y : Word 2) (u v : ℕ → ℕ) : Prop where
  left : Tendsto u atTop atTop
  right : Tendsto v atTop atTop
  back : Tendsto (fun n => ratio A a b X ^ u n * ratio A a b Y ^ v n) atTop (𝓝 1)
  size : Tendsto (fun n => factor A b X ^ u n * factor A b Y ^ v n) atTop (𝓝 1)

theorem returns [NeZero d] (c : Meet A a b p) (z : Data A a b X Y l x) :
    ∃ u v : ℕ → ℕ, Times A a b X Y u v := by
  obtain ⟨u,v,a',b',t⟩ := recur_logs _ _ (Real.log_pos z.high) (Real.log_neg z.pos z.low)
  have f := (t.const_mul (exponent A a b)).rexp
  have d := t.rexp
  simp only [Real.exp_zero,Real.exp_add,Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans z.high),
    Real.exp_log z.pos] at d
  have e (y k : ℝ) (n : ℕ) : y * ((n:ℝ) * k) = n * (y*k) := by ring
  simp only [mul_zero,Real.exp_zero,mul_add,e,Real.exp_add,Real.exp_nat_mul] at f
  refine ⟨u,v,a',b',d,?_⟩
  simp only [c.balance,abs_of_pos (zero_lt_one.trans z.high),abs_of_pos z.pos]
  exact f

end Couple
end FeedbackProof
end
