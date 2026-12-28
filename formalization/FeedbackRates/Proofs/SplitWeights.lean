module

public import FeedbackRates.Proofs.Dual
public import FeedbackRates.Proofs.Normalize

/-!
# Real-valued dual scores and mixing of block weights

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Split
open Real (exp log)
open Block Plane
variable {A B : Family 2 2} {r : Fin 2 → Vec k} {a b s t u l h v : ℝ}
  {θ η : Weight k} {q : Bool}

def score (q : Bool) (A : Family 2 2) (r : Fin 2 → Vec k) (θ : Weight k) :=
  if 0 < θ.1 then
    θ.1 * log (radius q (scale A (fun i => scalarCost r θ i / θ.1)))
  else sInf (Set.range (scalarCost r θ))

theorem radius_pos [NeZero d] {A : Family 2 d} (p : regular A) (q : Bool) :
    0 < radius q A := by
  cases q
  · exact regular_L p
  exact regular_F p

theorem score_eq (p : regular A) (q : Bool) (θ : Weight k) :
    objective q A r θ = ↑(score q A r θ) := by
  by_cases b : 0 < θ.1
  · simp only [objective,score,ite_eq_left b,logRate,
      ite_eq_right (radius_pos (scaled_regular p _) q).ne',EReal.coe_mul]
  simp [score,objective,b]

theorem maximum (p : regular A) (pr : ∀ i j, 0 < r i j) (q : Bool) :
    IsGreatest (score q A r '' simplex k) (log (radius q (extend A r))) := by
  have b := dual A pr q
  rw [logRate,ite_eq_right (radius_pos (regular_extend p (fun i j => (pr i j).ne')) q).ne'] at b
  obtain ⟨θ,m,e⟩ := b.1
  rw [score_eq p] at e
  refine ⟨⟨θ,m,EReal.coe_eq_coe_iff.mp e⟩,?_⟩
  rintro _ ⟨η,n,rfl⟩
  exact EReal.coe_le_coe_iff.mp (by rw [← score_eq p]; exact b.2 ⟨_,n,rfl⟩)

theorem score_le (p : regular A) (r : Fin 2 → Vec k) (θ : Weight k) :
    score true A r θ ≤ score false A r θ := by
  unfold score
  split
  · rename_i b
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (regular_F (scaled_regular p _)) (F_le_L _)) b.le
  exact le_rfl

theorem score_lt (p : regular A) (b : 0 < θ.1) :
    score true A r θ < score false A r θ ↔
    F (scale A (fun i => scalarCost r θ i / θ.1)) <
    L (scale A (fun i => scalarCost r θ i / θ.1)) := by
  simp only [score,ite_eq_left b,radius,ite_true,Bool.false_eq_true,ite_false,
    mul_lt_mul_iff_right₀ b,Real.log_lt_log_iff (regular_F (scaled_regular p _))
      (regular_L (scaled_regular p _))]

theorem positive_main (e : score true A r θ < score false A r θ) : 0 < θ.1 := by
  by_contra h
  simp [score,h] at e

theorem at_vertex (q : Bool) (A : Family 2 2) (r : Fin 2 → Vec k) :
    score q A r (vertex k) = log (radius q A) := by
  have h : scale A (fun i => scalarCost r (vertex k) i / (vertex k).1) = A := by
    ext1 i
    simp [scale,scalarCost,vertex]
  rw [score,ite_eq_left (show 0 < (vertex k).1 from zero_lt_one),h]
  exact one_mul _

def mix (s : ℝ) (θ η : Weight k) : Weight k :=
  (s * θ.1 + (1-s)*η.1,fun j => s*θ.2 j + (1-s)*η.2 j)

theorem mix_mem (m : θ ∈ simplex k) (n : η ∈ simplex k) (i : s ∈ Icc (0:ℝ) 1) :
    mix s θ η ∈ simplex k := by
  have nn (x y : ℝ) (p : 0 ≤ x) (q : 0 ≤ y) : 0 ≤ s*x + (1-s)*y :=
    add_nonneg (mul_nonneg i.1 p) (mul_nonneg (sub_nonneg.mpr i.2) q)
  refine ⟨nn _ _ m.1 n.1,fun j => nn _ _ (m.2.1 j) (n.2.1 j),?_⟩
  simp only [mix,Finset.sum_add_distrib,← Finset.mul_sum]
  linear_combination s * m.2.2 + (1-s) * n.2.2

theorem scalar_mix (r : Fin 2 → Vec k) (s : ℝ) (θ η : Weight k) (i : Fin 2) :
    scalarCost r (mix s θ η) i = s*scalarCost r θ i + (1-s)*scalarCost r η i := by
  simp only [scalarCost,mix,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem part_mix (s : ℝ) (θ η : Weight k) (y : Vec k) :
    part (mix s θ η) y = s*part θ y + (1-s)*part η y := by
  simp only [part,mix,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

end Split
end FeedbackProof
end
