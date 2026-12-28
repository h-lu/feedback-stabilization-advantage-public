module

public import FeedbackRates.Proofs.WeightChange

/-!
# Uniform control of translations from a single one-sided orbit

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Mech
open Real (log exp)
variable {a b r s c d' u v x y : ℝ} {i j l n p q : ℕ}

variable {Z Y : ℕ → ℕ} {f g : ℕ → ℝ}

structure Test (T : Family 2 3) (l w : Vec 3) (σ : ℝ) : Prop where
  row : l 0 = 1
  col : w 2 = 1
  unit : |σ| = 1
  all : ∀ v : Word 2, 0 ≤ σ * dotProduct l ((prod T v).mulVec w)

def upperCoef (x y H : ℝ) := max (H*x) x + (1-H)*|y|

theorem coef_lim {H : ℕ → ℝ} (t : Tendsto H atTop (𝓝 1)) (x y : ℝ) :
    Tendsto (fun n => upperCoef x y (H n)) atTop (𝓝 x) := by
  simpa [upperCoef] using ((t.mul_const x).max (tendsto_const_nhds (x := x))).add
    (((tendsto_const_nhds (x := 1)).sub t).mul_const |y|)

theorem eligible (h : seriesData a b r s) {B : ℝ} (bb : b ≤ B) (z : Spin a B r s p q Z) :
    a^p*b^q ≤ 1 := by
  have := h.pa
  have := h.pb
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.pb.le bb q)
    (pow_pos h.pa p).le).trans_eq z.power

theorem signed_cycle (h : seriesData a b r s) (m : if r = 1 then d' = 0 else c = 0)
    {l w : Vec 3} {σ : ℝ} (t : Test (chart a b r s c d' u v) l w σ)
    {B : ℝ} (bb : b ≤ B) (z : Spin a B r s p q Z) (f' : Track r s q Z f) :
    0 ≤ σ * (a^p*b^q*trans a b (u*amp r c d') v Z f q +
    (1-a^p*b^q)*(l 1*(amp r c d'*liftO r s (f 0))+l 2)) := by
  let T := chart a b r s c d' u v
  let P := prod T (groups Z q)
  have U : upper T := chart_upper _ _ _ _ _ _ _ _
  have d (i) : P i i = T 0 i i ^ p * T 1 i i ^ q := by
    unfold P
    rw [diag_pair U,(groups_count z.cyc _).1,(groups_count z.cyc _).2,
      z.cyc.last]
  have d₀ : P 0 0 = a^p*b^q := d 0
  have d₁ : P 1 1 = s^q*r^p := (d 1).trans (mul_comm _ _)
  have d₂ : P 2 2 = 1 := by rw [d]; simp [T,chart,duo]
  have e := play (u := u) (v := v) h m z.cyc f' q 0
  rw [z.cyc.last,zero_add,show f q = f 0 by simpa using f'.periodic 0] at e
  have x (n : ℕ) : 0 ≤ σ * dotProduct l ((P^n).mulVec w) := by
    simpa only [prod_repeat] using t.all (repeatWord (groups Z q) n)
  have y := orbit_displacement (P := P) (y := amp r c d'*liftO r s (f 0))
    (t := a^p*b^q*trans a b (u*amp r c d') v Z f q)
    (triangular_prod U _) (d₀.trans_le (eligible h bb z))
    (by rw [d₁]; exact mul_nonneg (pow_pos h.ps _).le (pow_pos h.pr _).le)
    (d₁.trans_lt z.decay) d₂ e t.row t.col x
  rwa [d₀] at y

theorem correction (z : Spin a b r s p q Z) (t : Track r s q Z f) (H : ℝ)
    (k : H ≤ 1) (u v : ℝ) :
    (1-H) * (v + u*f 0) ≤
      total a b q Z * ((1-H)*|v| + (1-H)*|u| * value a b r s p q Z) := by
  have e := (le_abs_self v).trans (le_mul_of_one_le_left (abs_nonneg v) z.total_one)
  have g := (mul_le_mul_of_nonneg_right (le_abs_self u) (t.nn 0)).trans
    (mul_le_mul_of_nonneg_left (z.start_le t) (abs_nonneg u))
  linarith only [mul_le_mul_of_nonneg_left (add_le_add e g) (sub_nonneg.mpr k)]

theorem control (h : seriesData a b r s) (m : if r = 1 then d' = 0 else c = 0)
    {l w : Vec 3} {σ : ℝ} (t : Test (chart a b r s c d' u v) l w σ) :
    ∃ C D : ℝ, ∀ {B : ℝ} {p q : ℕ} {Z : ℕ → ℕ}, b ≤ B → Spin a B r s p q Z →
      0 ≤ upperCoef (σ*v) C (a^p*b^q) +
        upperCoef (σ*(u*amp r c d')) D (a^p*b^q) * value a B r s p q Z := by
  let C := σ*(l 1*(amp r c d'*(if r = 1 then 0 else 1))+l 2)
  let D := σ*l 1*amp r c d'*s
  refine ⟨C,D,?_⟩
  intro B p q Z bb z
  obtain ⟨f,y⟩ := z.track
  have e := signed_cycle h m t bb z y
  have g := trans_bound z h.pb bb σ (u*amp r c d') v y
  have bnd := correction z y _ (eligible h bb z) D C
  have R : σ*(l 1*(amp r c d'*liftO r s (f 0))+l 2) = C + D*f 0 := by
    unfold liftO C D; ring
  rw [mul_add σ,mul_left_comm σ (1-_),R] at e
  apply nonneg_of_mul_nonneg_right _ z.total_pos
  unfold upperCoef
  linarith only [g,bnd,e]

end Mech
end FeedbackProof
end
