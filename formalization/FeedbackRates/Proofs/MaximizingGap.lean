module

public import FeedbackRates.Proofs.ActiveLine

/-!
# Strict improvement at every maximizer of the envelope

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

theorem relative (m : θ ∈ simplex k) (pt : 0 < θ.1) (ht : θ.1 < 1)
    (h : IsGreatest (envelope A r a b '' simplex k) u)
    (f : ∀ η ∈ face k, envelope A r a b η < u) (t : envelope A r a b θ = u) :
    line A r θ 1 = line A r θ 0 ∨
    envelope A r a b (vertex k) = u ∧
    ∃ c ∈ Icc (0:ℝ) 1, line A r θ 1 - line A r θ 0 =
      θ.1 * c * (costs A 1 - costs A 0) := by
  change min (avg (line A r θ) a) (avg (line A r θ) b) = u at t
  rcases lt_trichotomy (avg (line A r θ) a) (avg (line A r θ) b) with v|v|v
  · rw [min_eq_left v.le] at t
    exact Or.inr (active m pt ht h f t (t.symm.trans_lt v))
  · left
    by_cases z : a = b
    · subst b
      obtain ⟨η,n,r⟩ := radial m ht
      have y := h.2 ⟨_,vertex_mem k,rfl⟩
      have l := f _ n
      simp only [envelope,min_self] at y l
      rw [min_self] at t
      conv at t => lhs; rw [r,mixed_avg]
      change avg (line _ _ _) _ ≤ u at y
      change avg (line _ _ _) _ < u at l
      linarith [mul_le_mul_of_nonneg_left y pt.le,
        mul_lt_mul_of_pos_left l (sub_pos.mpr ht)]
    apply mul_left_cancel₀ (sub_ne_zero.mpr z)
    unfold avg at v
    linear_combination v
  · have e : envelope A r b a = envelope A r a b := by ext1; exact min_comm _ _
    rw [min_eq_right v.le] at t
    have b := active (a := b) (b := a) m pt ht (by rw [e]; exact h) (by rw [e]; exact f)
      t (t.symm.trans_lt v)
    rw [e] at b
    exact Or.inr b

theorem shifted {c b : Vec 2} (B : Family 2 2) (d : c 1 - c 0 = b 1 - b 0)
    (g : F (scale B b) < L (scale B b)) :
    F (scale B c) < L (scale B c) := by
  have e : scale B c = exp (c 0 - b 0) • scale B b := by
    ext1 i
    rw [Pi.smul_apply,scale,scale,smul_smul,← Real.exp_add]
    have z : c i = c 0 - b 0 + b i := by fin_cases i <;> simp; linarith
    rw [← z]
  have p := Real.exp_pos (c 0 - b 0)
  obtain ⟨x,y⟩ := common_scale (scale B b) p
  rw [e,x,y]
  exact mul_lt_mul_of_pos_left g p

theorem earlier (p : regular A) {c : Vec 2} (i : s ∈ Icc (0:ℝ) 1)
    (d : c 1 - c 0 = s * (costs A 1 - costs A 0)) (g : F A < L A) :
    F (scale (normal A) c) < L (scale (normal A) c) := by
  have y := normal_unit p
  have z : ray (normal A) (costs A) 1 = A := by simp [ray]
  have f := (ray_positive y (costs A) 1).2.2.mpr (by rw [z]; exact g)
  have a := (ray_positive y (costs A) s).2.2.mp (gap_earlier y i.1 i.2 f)
  exact shifted (normal A) (b := fun j => s * costs A j) (by rw [d,mul_sub]) a

theorem at_max (p : regular A) (f : F (normal A) < 1)
    (h : IsGreatest (envelope A r a b '' simplex k) u)
    (face_lt : ∀ η ∈ face k, envelope A r a b η < u)
    (vert : envelope A r a b (vertex k) < u ∨ F A < L A)
    (m : θ ∈ simplex k) (t : envelope A r a b θ = u) :
    score true A r θ < score false A r θ := by
  have pt : 0 < θ.1 := m.1.lt_of_ne fun e => (face_lt _ ⟨m,e.symm⟩).ne t
  rcases (main_le_one m).eq_or_lt with y|y
  · rw [main_one m y] at t ⊢
    rw [at_vertex,at_vertex]
    exact Real.log_lt_log (regular_F p) (vert.resolve_left t.not_lt)
  apply (gap_tilt p pt).mpr
  rcases relative m pt y h face_lt t with z|⟨z,s,i,d⟩
  · rw [line_scale pt,line_scale pt] at z
    have g : F (scale (normal A) 0) < L (scale (normal A) 0) := by
      have e : scale (normal A) 0 = normal A := by ext1; simp [scale]
      rw [e]
      exact f.trans_le (unimod_L (normal_unit p))
    exact shifted (normal A) (by simp [mul_left_cancel₀ pt.ne' z]) g
  apply earlier p i _ (vert.resolve_left z.not_lt)
  rw [line_scale pt,line_scale pt,← mul_sub,mul_assoc] at d
  exact mul_left_cancel₀ pt.ne' d

end Split
end FeedbackProof
end
