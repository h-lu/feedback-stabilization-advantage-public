module

public import FeedbackRates.Proofs.ConeFormula

/-!
# Clearing arbitrary finite sums without multiplying all their denominators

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
variable {a b r s x y σ τ ε c H : ℝ} {A B : Beam}

variable {u v z : ℝ} {m l : ℕ}

/-- The same integer D clears all the fixed rational inputs. -/
def Digits (D n : ℕ) (x : ℝ) := Zval ((D:ℝ)^n*x)

namespace Digits

theorem of_whole (D n : ℕ) (t : Zval x) : Digits D n x := ((Zval.nat D).pow n).mul t

theorem one (D n : ℕ) : Digits D n 1 := of_whole D n Zval.one

theorem raise (g : Digits D m x) (l : m ≤ n) : Digits D n x := by
  unfold Digits
  rw [show (D:ℝ)^n = (D:ℝ)^(n-m) * (D:ℝ)^m by rw [← pow_add,Nat.sub_add_cancel l],
    mul_assoc]
  exact ((Zval.nat _).pow _).mul g

theorem add (g : Digits D n x) (h : Digits D n y) : Digits D n (x+y) := by
  unfold Digits
  rw [mul_add]
  exact Zval.add g h

theorem sub (g : Digits D n x) (h : Digits D n y) : Digits D n (x-y) := by
  unfold Digits
  rw [sub_eq_add_neg,mul_add,mul_neg]
  exact Zval.add g (Zval.neg h)

theorem mul (g : Digits D m x) (h : Digits D n y) : Digits D (m+n) (x*y) := by
  unfold Digits
  rw [pow_add,mul_mul_mul_comm]
  exact Zval.mul g h

theorem integer (g : Digits D m x) (h : Zval y) : Digits D m (x*y) := by
  unfold Digits
  rw [← mul_assoc]
  exact Zval.mul g h

theorem power (g : Digits D 1 x) (l : m ≤ n) : Digits D n (x^m) :=
  whole_power (Zval.nat D) (by simpa only [Digits,pow_one] using g) l

theorem slice {f : ℕ → ℝ} (g : ∀ j, j ≤ A.q → Digits D n (f j)) :
    Digits D n (Cone.slice A f) := by
  rw [Digits,Cone.slice,Finset.mul_sum]
  exact whole_sum fun j l => g (j+1) (Finset.mem_range.mp l)

theorem budget (p : 0 < D) (g : Digits D n x) : Budget (n * log D) x := by
  have t : (0:ℝ) < D := Nat.cast_pos.mpr p
  exact ⟨(D:ℝ)^n,pow_pos t n,by rw [Real.exp_nat_mul,Real.exp_log t],(Zval.nat D).pow n,g⟩

end Digits

namespace Budget

theorem mono (g : Budget u x) (l : u ≤ v) : Budget v x := by
  obtain ⟨d,p,h,e,t⟩ := g
  exact ⟨d,p,h.trans (Real.exp_le_exp.mpr l),e,t⟩

theorem combine (g : Budget u x) (h : Budget v y)
    (f : ∀ i j : ℝ, Zval i → Zval j → Zval (i*x) → Zval (j*y) → Zval (i*j*z)) :
    Budget (u+v) z := by
  obtain ⟨i,p,l,r,t⟩ := g
  obtain ⟨j,q,m,s,w⟩ := h
  exact ⟨i*j,mul_pos p q,by rw [Real.exp_add]; gcongr,r.mul s,f i j r s t w⟩

theorem mul (g : Budget u x) (h : Budget v y) : Budget (u+v) (x*y) :=
  g.combine h fun _ _ _ _ t w => by rw [mul_mul_mul_comm]; exact t.mul w

theorem add (g : Budget u x) (h : Budget v y) : Budget (u+v) (x+y) :=
  g.combine h fun i j r s t w => by
    rw [mul_add,mul_assoc,mul_left_comm i j x, mul_assoc i j y]
    exact ((s.mul t).add (r.mul w))

theorem sub (g : Budget u x) (h : Budget v y) : Budget (u+v) (x-y) := by
  obtain ⟨i,p,l,r,t⟩ := h
  rw [sub_eq_add_neg]
  exact g.add ⟨i,p,l,r,by rw [mul_neg]; exact t.neg⟩

theorem gap (g : Budget u x) (p : 0 < x) (l : x < 1) : Budget u (1-x)⁻¹ := by
  obtain ⟨i,q,m,r,t⟩ := g
  refine ⟨i*(1-x),mul_pos q (sub_pos.mpr l),
    (mul_le_of_le_one_right q.le (by linarith)).trans m,?_,?_⟩
  · rw [mul_sub,mul_one,sub_eq_add_neg]
    exact r.add t.neg
  rw [mul_assoc,mul_inv_cancel₀ (sub_pos.mpr l).ne',mul_one]
  exact r

end Budget

end Cone
end FeedbackProof
end
