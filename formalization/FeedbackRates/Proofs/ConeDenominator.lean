module

public import FeedbackRates.Proofs.ConeSurvival
public import FeedbackRates.Proofs.IntegralBlocks

/-!
# A common denominator bound for the five-variable auxiliary polynomial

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

open Real (exp log)
variable {s : ℕ → Datum} {a v b c H : ℝ} {P : Pattern D} {F : Poly}

variable {u w x y : ℝ} {L : ℕ}

theorem whole_sum {f : ι → ℝ} {T : Finset ι} (h : ∀ i ∈ T, Zval (f i)) :
    Zval (∑ i ∈ T, f i) :=
  Finset.sum_induction f Zval (fun _ _ => Zval.add) Zval.zero h

theorem whole_size (h : Zval x) (e : x ≠ 0) : 1 ≤ |x| := by
  obtain ⟨j,rfl⟩ := h
  exact_mod_cast Int.one_le_abs (show j ≠ 0 by exact_mod_cast e)

theorem whole_rat (q : ℚ) (e : q.den ∣ n) : Zval (n * (q:ℝ)) := by
  obtain ⟨j,rfl⟩ := e
  refine ⟨(j:ℤ)*q.num,?_⟩
  have p : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  rw [Rat.cast_def]
  push_cast
  field_simp

theorem whole_power (h : Zval u) (g : Zval (u*x)) (l : n ≤ D) :
    Zval (u^D * x^n) := by
  rw [show u^D * x^n = u^(D-n)*(u*x)^n by
    rw [mul_pow,← mul_assoc,← pow_add,Nat.sub_add_cancel l]]
  exact (h.pow _).mul (g.pow _)

theorem whole_mono (hu : Zval u) (hw : Zval w) (hx : Zval (u*x)) (hy : Zval (w*y))
    (l : i ≤ (D,D)) : Zval ((u*w)^D * mono x y i) := by
  rw [mono,mul_pow,mul_mul_mul_comm]
  exact (whole_power hu hx l.1).mul (whole_power hw hy l.2)

/-- The logarithm of a positive denominator is at most H. -/
def Budget (H x : ℝ) := ∃ d : ℝ, 0 < d ∧ d ≤ exp H ∧ Zval d ∧ Zval (d*x)

theorem Budget.bound (g : Budget H x) (e : x ≠ 0) : 1 ≤ exp H * |x| := by
  obtain ⟨d,p,l,_,h⟩ := g
  have t := whole_size h (mul_ne_zero p.ne' e)
  rw [abs_mul,abs_of_pos p] at t
  exact t.trans (mul_le_mul_of_nonneg_right l (abs_nonneg _))

structure Datum.Funded (z : Datum) (H : ℝ) : Prop where
  x : Budget (z.q*H) z.X
  y : Budget (z.q*H) z.Y
  u : Budget (z.q*H) z.U
  v : Budget (z.q*H) z.V
  w : Budget (z.q*H) z.remainder

def scale (P : Pattern D) : ℕ :=
  ∏ t, ∏ i ∈ (P t).coeff.support, ((P t).coeff i).den

theorem scale_pos (P : Pattern D) : 0 < scale P :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.den_pos _

theorem clear_coef (g : small P) (t : Slot D) (hu : Zval u) (hw : Zval w)
    (hx : Zval (u*x)) (hy : Zval (w*y)) :
    Zval (scale P * (u*w)^D * value x y (P t)) := by
  rw [value,eval_sum,Finset.mul_sum]
  apply whole_sum
  intro i hi
  rw [mul_mul_mul_comm]
  apply Zval.mul _ (whole_mono hu hw hx hy (g t i hi))
  exact whole_rat _ (dvd_trans (Finset.dvd_prod_of_mem
    (fun i => ((P t).coeff i).den) hi) (Finset.dvd_prod_of_mem
      (fun t => ∏ i ∈ (P t).coeff.support, ((P t).coeff i).den) (Finset.mem_univ t)))

theorem Datum.Funded.atP {z : Datum} (h : z.Funded H) (g : small P) :
    Budget (log (scale P) + D * (5 * (z.q * H))) (z.atP P) := by
  obtain ⟨x,px,lx,zx,hx⟩ := h.x
  obtain ⟨y,py,ly,zy,hy⟩ := h.y
  obtain ⟨u,pu,lu,zu,hu⟩ := h.u
  obtain ⟨v,pv,lv,zv,hv⟩ := h.v
  obtain ⟨w,pw,lw,zw,hw⟩ := h.w
  have p : (0:ℝ) < scale P := by exact_mod_cast scale_pos P
  refine ⟨scale P * (u*v*(x*y)*w)^D,by positivity,?_,
    (Zval.nat _).mul ((((zu.mul zv).mul (zx.mul zy)).mul zw).pow _),?_⟩
  · rw [Real.exp_add,Real.exp_log p,Real.exp_nat_mul,show (5:ℝ) = ↑(5:ℕ) by norm_num,
      Real.exp_nat_mul,show exp (z.q * H)^5 = exp (z.q * H)*exp (z.q * H)*
        (exp (z.q * H)*exp (z.q * H))*exp (z.q * H) by ring]
    gcongr
  rw [Datum.atP,output,Finset.mul_sum]
  apply Zval.sum
  intro t
  have r := ((clear_coef g t zu zv hu hv).mul
    (whole_mono zx zy hx hy (inside t.1))).mul (whole_power zw hw (Nat.le_of_lt_succ t.2.isLt))
  convert r using 1
  simp only [mul_pow]
  ring

end Cone
end FeedbackProof
end
