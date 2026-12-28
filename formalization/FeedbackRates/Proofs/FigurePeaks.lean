module

public import FeedbackRates.Proofs.FigureEnds

/-!
# A formula for the plotted peaks, including uniqueness on the simplex

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Figure
open Real (exp log)
open Split
variable {θ : Weight 1} {z t h : ℝ}

def r (z : ℝ) (i : Fin 2) (_ : Fin 1) := if i = 0 then 4 else (4 : ℝ) ^ z
def weight (t : ℝ) : Weight 1 := (t, fun _ => 1 - t)
def height (z : ℝ) (θ : Weight 1) := envelope A (r z) 0 1 θ / log 4
def peak (z t h : ℝ) :=
  weight t ∈ simplex 1 ∧ height z (weight t) = h ∧
    IsGreatest (height z '' simplex 1) h ∧
    ∀ θ ∈ simplex 1, height z θ = h → θ = weight t

theorem log_pos : 0 < log 4 := Real.log_pos (by norm_num)
theorem pos (z : ℝ) (i : Fin 2) (j : Fin 1) : 0 < r z i j := by
  unfold r
  split <;> positivity

theorem wm (i : t ∈ Icc (0:ℝ) 1) : weight t ∈ simplex 1 :=
  ⟨i.1,fun _ => sub_nonneg.mpr i.2,by simp [weight]⟩

theorem param (m : θ ∈ simplex 1) : θ = weight θ.1 := by
  have e := m.2.2
  simp only [Fin.sum_univ_one] at e
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i
  change θ.2 0 = 1 - θ.1
  linarith

theorem value (z t : ℝ) : height z (weight t) = min (1-t) (t + z*(1-t)) := by
  have b : envelope A (r z) 0 1 (weight t) =
      min (1-t) (t+z*(1-t)) * log 4 := by
    simp [envelope,avg,cost0,cost1,scalarCost,r,weight,Real.log_rpow (show (0:ℝ) < 4 by norm_num),
      min_mul_of_nonneg _ _ log_pos.le]
    ring_nf
  rw [height,b,mul_div_cancel_right₀ _ log_pos.ne']

theorem of_unique (i : t ∈ Icc (0:ℝ) 1) (e : height z (weight t) = h)
    (b : ∀ s ∈ Icc (0:ℝ) 1, h ≤ height z (weight s) → s = t) :
    peak z t h := by
  refine ⟨wm i,e,⟨⟨weight t,wm i,e⟩,?_⟩,?_⟩
  · rintro _ ⟨θ,m,rfl⟩
    by_contra! g
    rw [param m] at g
    have a := b _ ⟨m.1,main_le_one m⟩ g.le
    rw [a,e] at g
    exact g.false
  intro θ m l
  rw [param m] at l
  exact (param m).trans (congrArg weight (b _ ⟨m.1,main_le_one m⟩ l.ge))

theorem left (h : z < 1) : peak z ((1-z)/(2-z)) (1/(2-z)) := by
  have p : 0 < 2-z := by linarith
  have a : 1 - (1-z)/(2-z) = 1/(2-z) := by field_simp; ring
  have b : (1-z)/(2-z) + z*(1 - (1-z)/(2-z)) = 1/(2-z) := by rw [a]; field_simp; ring
  apply of_unique ⟨div_nonneg (sub_nonneg.mpr h.le) p.le,(div_le_one p).mpr (by linarith)⟩
  · rw [value,b,a,min_self]
  intro s _ g
  rw [value,le_min_iff] at g
  apply le_antisymm (by linarith [g.1])
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  rw [a] at b
  linarith [g.2,congrArg (z * ·) a]

theorem right (h : 1 ≤ z) : peak z 0 1 := by
  apply of_unique ⟨le_rfl,zero_le_one⟩
  · simpa [value] using min_eq_left h
  intro s i g
  rw [value,le_min_iff] at g
  exact le_antisymm (by linarith [g.1]) i.1

theorem greatest (p : peak z t h) :
    IsGreatest (envelope A (r z) 0 1 '' simplex 1) (h * log 4) := by
  refine ⟨⟨_,p.1,(div_eq_iff log_pos.ne').mp p.2.1⟩,?_⟩
  rintro _ ⟨θ,m,rfl⟩
  exact (div_le_iff₀ log_pos).mp (p.2.2.1.2 ⟨_,m,rfl⟩)

end Figure
end FeedbackProof
end
