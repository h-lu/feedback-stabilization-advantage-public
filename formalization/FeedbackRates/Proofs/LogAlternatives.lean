module

public import FeedbackRates.Proofs.GeometricProgression

/-!
# Two exact remaining cases for the logarithmic rigidity statement

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
open Real (exp log)
variable {ι κ : Type} {n m r N L D : ℕ} {x y a b H B : ℝ}

variable {α β : ℝ} {X Y Z U V W : ℚ}

open LogTest

def freeGrid (t : ℝ) := ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ rationalExp x ∧ rationalExp y ∧
    rationalExp (t*x) ∧ rationalExp (t*y) ∧ LinearIndependent ℚ ![x,y,t*x,t*y]

theorem pair_irrational (e : LinearIndependent ℚ ![x,y,α*x,α*y]) :
    Irrational (x/y) := by
  rintro ⟨p,k⟩
  have n : y ≠ 0 := e.ne_zero 1
  have w := (div_eq_iff n).mp k.symm
  have r := Fintype.linearIndependent_iff.mp e ![1,-p,0,0] (by
    simp [Fin.sum_univ_four,Rat.smul_def,w]) 0
  exact one_ne_zero r

theorem realize (k : 0 < x) (p : rationalExp x) : ∃ X : ℚ, 1 < X ∧ log X = x := by
  obtain ⟨X,w⟩ := p
  have e := Real.one_lt_exp_iff.mpr k
  rw [w] at e
  exact ⟨X,by exact_mod_cast e,by rw [← w,Real.log_exp]⟩

theorem obstruction_of_grid (h : Rigidity) (p : 0 < α) (k : Irrational α)
    (s : 0 < x) (t : 0 < y) (g : Irrational (x/y))
    (a : rationalExp x) (b : rationalExp y) (c : rationalExp (α*x)) (d : rationalExp (α*y)) :
    False := by
  obtain ⟨X,x',ax⟩ := realize s a
  obtain ⟨Y,y',ay⟩ := realize t b
  obtain ⟨U,u',au⟩ := realize (mul_pos p s) c
  obtain ⟨V,v',av⟩ := realize (mul_pos p t) d
  have r := h X Y U V x' y' u' v'
  rw [ax,ay,au,av,mul_div_cancel_right₀ _ s.ne',mul_div_cancel_right₀ _ t.ne'] at r
  obtain ⟨q,e⟩ := r rfl k
  exact g ⟨q,e.symm⟩

theorem alternatives : Rigidity ↔
    ∀ α : ℝ, 0 < α → Transcendental ℚ α → ¬ progression α ∧ ¬ freeGrid α := by
  constructor
  · intro h α p k
    constructor
    · rintro ⟨z,x,r,s,t⟩
      exact obstruction_of_grid h p k.irrational x (mul_pos p x)
        (by rw [← inv_div, mul_div_cancel_right₀ _ x.ne']; exact k.irrational.inv) r s s t
    rintro ⟨x,y,i,j,a,b,c,d,e⟩
    exact obstruction_of_grid h p k.irrational i j (pair_irrational e) a b c d
  intro h X Y U V x y u v e g
  by_contra j
  have i : Irrational (log X/log Y) := fun ⟨p,w⟩ => j ⟨p,w.symm⟩
  have l := Real.log_pos (show (1:ℝ) < X by exact_mod_cast x)
  have m := Real.log_pos (show (1:ℝ) < Y by exact_mod_cast y)
  have n := Real.log_pos (show (1:ℝ) < U by exact_mod_cast u)
  obtain ⟨s,t⟩ := h _ (div_pos n l) (log_ratio x u g)
  let α := log U / log X
  have c : rationalExp (α*log X) := by
    unfold α; rw [div_mul_cancel₀ _ l.ne']; exact rational_log u
  have d : rationalExp (α*log Y) := by
    unfold α; rw [e,div_mul_cancel₀ _ m.ne']; exact rational_log v
  exact s (symmetric_case m.ne' i (rational_log x) (rational_log y) c d
    fun w => t ⟨_,_,l,m,rational_log x,rational_log y,c,d,w⟩)

end LogMatrix
end FeedbackProof
end
