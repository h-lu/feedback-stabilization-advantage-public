module

public import FeedbackRates.Proofs.BlockEnergy
public import FeedbackRates.Proofs.Pressure

/-!
# A finite family of locally valid upper bounds for the block costs

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Block
variable {A : Family m d} {r : Fin m → Vec k} {a b s t : ℝ} {w : Word m} {x : Vec d} {y : Vec k} {q : Bool}

open Real (exp)

def excess (r : Fin m → Vec k) (w : Word m) (s u : ℝ) : Weight k :=
  (u-s*w.length,fun j => logs r w j - s*w.length)

theorem dot_excess {θ : Weight k} (h : θ ∈ simplex k) (w : Word m) (s u : ℝ) :
    dot θ (excess r w s u) = θ.1*u + part θ (logs r w) - s*w.length := by
  have e := congrArg (fun b => b*(s*w.length)) h.2.2
  simp only [add_mul,one_mul] at e
  simp only [dot,excess,part,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  linarith

def bounded (q : Bool) (A : Family m d) (r : Fin m → Vec k) (s C : ℝ) :=
  ∀ θ ∈ simplex k, ∀ x : Vec d, ‖x‖ = 1 →
    ∃ (w : Word m) (g : Weight k), w ≠ [] ∧ normSq g ≤ C ∧ dot θ g < 0 ∧
      size q A w x ≤ exp (s*w.length + g.1) ∧
      ∀ j, logs r w j ≤ s*w.length + g.2 j

theorem finite [NeZero m] [NeZero d]
    (b : ∀ θ ∈ simplex k, objective q A r θ < (t:EReal)) :
    ∃ s < t, ∃ C, bounded q A r s C := by
  let I := {i : Word m × ℝ × ℝ // i.1 ≠ [] ∧ i.2.1 < t}
  let g (i : I) := excess r i.val.1 i.val.2.1 i.val.2.2
  let V (i : I) := {z : Weight k × Vec d | dot z.1 (g i) < 0 ∧
    size q A i.val.1 z.2 < exp i.val.2.2}
  let U := simplex k ×ˢ {x : Vec d | ‖x‖ = 1}
  have ct (w : Word m) : Continuous (size q A w) := by
    cases q
    · exact continuous_const
    exact (continuous_const.matrix_mulVec continuous_id).norm
  have op (i) : IsOpen (V i) := by
    have c : Continuous (fun z : Weight k × Vec d => dot z.1 (g i)) := by unfold dot; fun_prop
    exact (isOpen_lt c continuous_const).inter
      (isOpen_lt ((ct i.val.1).comp continuous_snd) continuous_const)
  have cover : U ⊆ ⋃ i, V i := by
    rintro ⟨θ,x⟩ ⟨h,hx⟩
    obtain ⟨w,u,n,l,e⟩ := (objective_lt h).mp (b θ h) x hx
    have p : 0 < (w.length:ℝ) := by exact_mod_cast List.length_pos_iff.mpr n
    obtain ⟨s,lo,hi⟩ := exists_between ((div_lt_iff₀ p).mpr e)
    exact mem_iUnion.mpr ⟨⟨(w,s,u),n,hi⟩,
      by simpa only [g,dot_excess h,sub_neg] using (div_lt_iff₀ p).mp lo,l⟩
  obtain ⟨f,hf⟩ := ((simplex_compact k).prod (pi_norm.sphere_compact (d := d))).elim_finite_subcover V op cover
  obtain ⟨x,hx⟩ := unit_exists (d := d)
  obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (hf (a := (vertex k,x)) ⟨by simp [simplex,vertex],hx⟩)
  obtain ⟨a,_,ha⟩ := f.exists_max_image (fun i => i.val.2.1) ⟨i,hi⟩
  obtain ⟨b,_,hb⟩ := f.exists_max_image (fun i => normSq (g i)) ⟨i,hi⟩
  refine ⟨_,a.property.2,normSq (g b),fun θ h y hy => ?_⟩
  obtain ⟨j,hj,lt,sm⟩ := mem_iUnion₂.mp (hf (a := (θ,y)) ⟨h,hy⟩)
  refine ⟨_,g j,j.property.1,hb j hj,lt,?_,?_⟩
  · exact sm.le.trans (Real.exp_le_exp.mpr
      (by dsimp [g,excess]; linarith [mul_le_mul_of_nonneg_right (ha j hj) (Nat.cast_nonneg (α := ℝ) j.val.1.length)]))
  intro l
  dsimp [g,excess]
  linarith [mul_le_mul_of_nonneg_right (ha j hj) (Nat.cast_nonneg (α := ℝ) j.val.1.length)]

end Block
end FeedbackProof
end
