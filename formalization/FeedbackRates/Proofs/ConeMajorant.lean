module

public import FeedbackRates.Proofs.ConeWeights

/-!
# A summable bound with an exponential factor for omitted lattice terms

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
variable {a b r s x y σ τ ε c u v H : ℝ} {A B : Beam} {p q l : ℕ}

def layer (a b r s σ : ℝ) (A B : Beam) := strip a b r s σ A ∘ A.mix B
def W (a b r s σ : ℝ) (A B : Beam) := ∑' i, layer a b r s σ A B i

def grid (x : ℝ) (i : Point) := mono (exp (-x)) (exp (-x)) i
def factor (x : ℝ) := ∑' i, grid x i

theorem grid_pos (x : ℝ) (i : Point) : 0 < grid x i :=
  mul_pos (pow_pos (Real.exp_pos _) _) (pow_pos (Real.exp_pos _) _)

theorem grid_sum (p : 0 < x) : Summable (grid x) := by
  have t := (hasSum_geometric_of_lt_one (Real.exp_pos (-x)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos p))).summable
  exact t.mul_of_nonneg t (fun i => (pow_pos (Real.exp_pos _) _).le)
    (fun i => (pow_pos (Real.exp_pos _) _).le)

theorem factor_pos (p : 0 < x) : 0 < factor x :=
  (grid_sum p).tsum_pos (fun _ => (grid_pos _ _).le) 0 (grid_pos _ _)

theorem mono_est {X Y : ℝ} (px : 0 < X) (py : 0 < Y)
    (lx : X ≤ exp (-(A.q*c))) (ly : Y ≤ exp (-(B.q*c))) (i : Point) :
    mono X Y i ≤ exp (-((A.mix B i).1*c)) := by
  calc
    _ ≤ mono (exp (-(A.q*c))) (exp (-(B.q*c))) i := by
      unfold mono
      gcongr
    _ = _ := by
      rw [mono,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
      congr 1
      simp only [Beam.mix,Nat.cast_add,Nat.cast_mul]
      ring

theorem grid_bound (p : 0 < c) (z : y ≤ (A.mix B i).1) :
    exp (-((A.mix B i).1*(2*c))) ≤ exp (-(y*c)) * grid c i := by
  rw [grid,mono,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,
    Real.exp_le_exp]
  have f : (i.1:ℝ)+i.2 ≤ (A.mix B i).1 := by
    simp only [Beam.mix,Nat.cast_add,Nat.cast_mul]
    exact add_le_add (le_mul_of_one_le_left (Nat.cast_nonneg _) A.unit)
      (le_mul_of_one_le_left (Nat.cast_nonneg _) B.unit)
  linarith only [mul_le_mul_of_nonneg_right z p.le,mul_le_mul_of_nonneg_right f p.le]

variable (h : seriesData a b r s) (f : Frame (nu a b) σ A B)
include h f

theorem layer_pos (t : insideCone (A.tilt B (nu a b)) i) : 0 < layer a b r s σ A B i :=
  strip_pos h f.sign ((f.wedge_mix _).mpr t)

theorem layer_nn (i : Point) : 0 ≤ layer a b r s σ A B i := strip_nn h f.sign _ _

omit h in
theorem layer_zero (t : ¬ insideCone (A.tilt B (nu a b)) i) : layer a b r s σ A B i = 0 :=
  strip_none (mt (f.wedge_mix i).mp t)

theorem layer_bound (u : A.Decays a b r s c) (v : B.Decays a b r s c) (i : Point) :
    layer a b r s σ A B i ≤ exp (-((A.mix B i).1*c)) := by
  classical
  by_cases e : insideCone (A.tilt B (nu a b)) i
  · rw [layer,Function.comp_apply,strip,ite_eq_left ((f.wedge_mix i).mpr e),Beam.atom_mix]
    rcases f.sign with t|t
    · rw [t,one_mul]
      exact (sub_le_self _ (mul_nonneg (pow_nonneg (A.pos_base h).le _)
        (pow_nonneg (B.pos_base h).le _))).trans (mono_est (A.pos_full h) (B.pos_full h)
          u.2 v.2 i)
    rw [t,neg_one_mul,neg_sub]
    exact (sub_le_self _ (mul_nonneg (pow_nonneg (A.pos_full h).le _)
      (pow_nonneg (B.pos_full h).le _))).trans (mono_est (A.pos_base h) (B.pos_base h)
        u.1 v.1 i)
  rw [layer_zero f e]
  exact (Real.exp_pos _).le

theorem layer_sum (p : 0 < c) (u : A.Decays a b r s (2*c)) (v : B.Decays a b r s (2*c)) :
    Summable (layer a b r s σ A B) := by
  apply Summable.of_nonneg_of_le (layer_nn h f) _ (grid_sum p)
  intro i
  have t := grid_bound (A := A) (B := B) (i := i) p (Nat.cast_nonneg _)
  rw [zero_mul,neg_zero,Real.exp_zero,one_mul] at t
  exact (layer_bound h f u v i).trans t

theorem W_pos (t : Summable (layer a b r s σ A B)) : 0 < W a b r s σ A B := by
  obtain ⟨n,g⟩ := exists_nat_gt (1 / A.tilt B (nu a b))
  rw [div_lt_iff₀ f.tilt_pos] at g
  exact t.tsum_pos (layer_nn h f) (n,1) (layer_pos h f ⟨one_pos,by simpa using g⟩)

end Cone
end FeedbackProof
end
