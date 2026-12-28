module

public import FeedbackRates.Proofs.TorusIntersection
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Directional derivatives at a torus point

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

variable {w : Fin 2 → ℝ}

def rise (w : Fin 2 → ℝ) : Derivation ℝ Ring2 Ring2 :=
  w 0 • ((X 0 : Ring2) • pderiv (0 : Fin 2)) + w 1 • ((X 1 : Ring2) • pderiv (1 : Fin 2))

theorem rise_mul (w : Fin 2 → ℝ) (p q : Ring2) :
    rise w (p*q) = (rise w p)*q+p*(rise w q) := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

def weight (w : Fin 2 → ℝ) (a : Power) := w 0 * a 0 + w 1 * a 1

theorem rise_single (w : Fin 2 → ℝ) (a : Power) (r : ℝ) :
    rise w (monomial a r) = weight w a • (monomial a r : Ring2) := by
  simp only [rise,add_apply,smul_apply,smul_eq_mul,X_mul_pderiv_monomial,
    weight,add_smul,mul_smul,Nat.cast_smul_eq_nsmul]

theorem rise_linear (w : Fin 2 → ℝ) (r : ℝ) :
    rise w (X 0 - C r) = w 0 • X 0 := by
  simp [rise,pderiv_X]

def order (w s : Fin 2 → ℝ) : ℕ → (Ring2 →ₗ[ℝ] ℝ)
  | 0 => (aeval s).toLinearMap
  | k+1 => (order w s k).comp (rise w).toLinearMap

theorem begin_order : order w s 0 p = aeval s p := rfl
theorem next_order : order w s (k+1) p = order w s k (rise w p) := rfl

theorem order_single (w s : Fin 2 → ℝ) (k : ℕ) (a : Power) (r : ℝ) :
    order w s k (monomial a r) = r * weight w a ^ k * (a.prod fun i l => s i ^ l) := by
  induction k with
  | zero => simp [begin_order,aeval_monomial]
  | succ k ih =>
    rw [next_order,rise_single,map_smul,smul_eq_mul,ih,pow_succ]
    ring

def van (w s : Fin 2 → ℝ) (k : ℕ) (p : Ring2) := ∀ l < k, order w s l p = 0

theorem van_succ : van w s (k+1) p ↔ aeval s p = 0 ∧ van w s k (rise w p) := by
  constructor
  · intro h
    exact ⟨h 0 (by omega),fun l v => h (l+1) (by omega)⟩
  rintro ⟨a,b⟩ (_|l) h
  · exact a
  exact b l (by omega)

theorem van.zero : van w s 0 p := by intro i h; omega

theorem van.less (h : van w s k p) (e : m ≤ k) : van w s m p :=
  fun _ g => h _ (lt_of_lt_of_le g e)

theorem van.add (h : van w s k p) (e : van w s k q) : van w s k (p+q) :=
  fun l u => by rw [map_add,h l u,e l u,zero_add]

theorem van.scale (h : van w s k p) (r : ℝ) : van w s k (r • p) :=
  fun l u => by rw [map_smul,h l u,smul_zero]

theorem van.times (h : van w s k p) (q : Ring2) : van w s k (p*q) := by
  induction k generalizing p q with
  | zero => exact van.zero
  | succ k ih =>
    have r := van_succ.mp h
    apply van_succ.mpr
    rw [map_mul,r.1,zero_mul,rise_mul]
    exact ⟨rfl,(ih r.2 _).add (ih (h.less (Nat.le_succ _)) _)⟩

theorem leading (h : van w s k p) (q : Ring2) :
    order w s k (p*q) = order w s k p * aeval s q := by
  induction k generalizing p with
  | zero => exact map_mul (aeval s) p q
  | succ k ih =>
    rw [next_order,rise_mul,map_add,ih (van_succ.mp h).2,(h.times _ k (Nat.lt_succ_self _)),
      add_zero,next_order]

theorem cancel_factor (h : van w s k (p*q)) (n : aeval s q ≠ 0) : van w s k p := by
  induction k with
  | zero => exact van.zero
  | succ k ih =>
    have r := ih (h.less (Nat.le_succ _))
    intro j l
    by_cases u : j = k
    · subst j
      have z := h k (Nat.lt_succ_self _)
      rw [leading r] at z
      exact (mul_eq_zero.mp z).resolve_right n
    exact r j (by omega)

end Torus
end FeedbackProof
end
