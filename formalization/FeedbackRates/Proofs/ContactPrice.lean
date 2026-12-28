module

public import FeedbackRates.Proofs.ContactTaylor

/-!
# Collapse of a polynomial from smallness on its direction disk

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Patch
open Real (exp log)
variable {ι : Type} [Fintype ι] {n K T R : ℕ} {H B U : ℝ} {c : ι → ℝ}

variable {w : ι → Cell} {t : Fin 4 → ℝ}

namespace Contact
open Polynomial
variable {L J e j k r u y : ℕ} {α M σ W V ρ A E : ℝ} {a : ι → ℤ}


open Spectrum
variable {l : Level}

omit [Fintype ι] in
theorem enclosure {i : ι} (h : box T (w i)) (m : u ≤ J) (α : ℝ) :
    |along (w i) u| ≤ length T J α ∧ |linear (w i) α u| ≤ length T J α := by
  have v (x y : Fin 4) : (w i x:ℝ)+(w i y:ℝ)*u ≤ T + (T:ℝ)*J :=
    by exact_mod_cast Nat.add_le_add (h x) (Nat.mul_le_mul (h y) m)
  have g : |along (w i) u| ≤ T + (T:ℝ)*J := by
    unfold along
    rw [abs_of_nonneg (by positivity)]
    exact v 1 3
  have a : |across (w i) u| ≤ T + (T:ℝ)*J := by
    unfold across
    rw [abs_of_nonneg (by positivity)]
    exact v 0 2
  refine ⟨g.trans (le_add_of_nonneg_right (by positivity)),?_⟩
  rw [expand]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add a (mul_le_mul g (le_add_of_nonneg_left zero_le_one) (by positivity)
    (by positivity))

omit [Fintype ι] in
theorem sample (b : ∀ i, box T (w i)) (u : Fin J) (m : j < J)
    (p : ∀ d < J, length T J α ^ d ≤ exp U) :
    frame w α u.val j U := by
  intro i k e
  obtain ⟨f,g⟩ := enclosure (b i) u.isLt.le α
  exact ⟨(pow_le_pow_left₀ (by positivity) f k).trans (p k (e.trans_lt m)),
    (pow_le_pow_left₀ (by positivity) g k).trans (p k (e.trans_lt m))⟩

def charge (l : Level) (J : ℕ) (H U M σ : ℝ) :=
  128*(l.degree * (J+2*H+2*M+U) + 2*l.height*J) +
  2*H+2*U+(1+exp σ)*M+2*J

theorem expense (g : polynomial w a u j ≠ 0) (m : j < J)
    (d : ∀ i, bounded (ruler w u j i) (exp U))
    (n : (Fintype.card ι:ℝ) ≤ exp H) (a' : ∀ i, |(a i:ℝ)| ≤ exp (H+2*M)) (l : Level) :
    Level.limit 128 l (polynomial w a u j) ≤ 128*(l.degree * (J+2*H+2*M+U) + 2*l.height*J) := by
  have c := height_bound g (action.control d a' n)
  have d' : ((polynomial w a u j).natDegree:ℝ) ≤ J :=
    Nat.cast_le.mpr ((degree_le ..).trans m.le)
  have hp := l.nonneg.trans l.larger
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (by linarith) l.nonneg)
    (mul_le_mul_of_nonneg_left d' (by positivity))) (by norm_num)

theorem vanish (h : depth w c L R) (u0 : t 0 ≠ 0) (g : cone t)
    (v : K+J ≤ L) (num : (Fintype.card ι:ℝ) ≤ exp H) (x : ∀ i, |c i| ≤ exp H)
    (costs : cost B t) (b : ∀ i, box T (w i))
    (p : ∀ d < J, length T J (t 1/t 0) ^ d ≤ exp U)
    (z : paid w c t a (T*B)) (s : 0 ≤ σ)
    (ok : Level.good 128 l (t 1/t 0)) (pos : 0 < l.degree)
    (q : E ≤ R*Cluster.radius l) (p' : E ≤ σ*K)
    (small : charge l J H U (T*B) σ < E) (u : Fin J) (m : j < J) :
    polynomial w a u.val j = 0 := by
  have c' (i) := costs.size (b i)
  have hp := costs.1
  have t' := pos.trans_le l.larger
  have v' (i) := (ruler.limit b u (p j m) i).1
  by_contra e
  have h' := expense e m v' num (z.bound x c') l
  have f := Cluster.unbounded_degree (by norm_num) ok pos e
  have y := f.trans (Cluster.disk_upper
    (fun _ => disk h u0 g (sample b u m p) (by omega) num x c' (by positivity) z s
      (by unfold Cluster.radius; positivity) q p'))
  rw [Real.exp_le_exp] at y
  unfold charge at small
  linarith only [y,small,h',show (j:ℝ) ≤ J from Nat.cast_le.mpr m.le]

end Contact
end LogMatrix.Patch
end FeedbackProof
end
