module

public import FeedbackRates.Proofs.EnvelopeMax

/-!
# One active endpoint at a maximum and the relative cost along a radial segment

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

theorem line_vertex (A : Family 2 2) (r : Fin 2 → Vec k) :
    line A r (vertex k) = costs A := by
  funext i
  simp [line,scalarCost,vertex]

theorem main_le_one (m : θ ∈ simplex k) : θ.1 ≤ 1 := by
  have h := Finset.sum_nonneg (s := Finset.univ) fun j _ => m.2.1 j
  exact (le_add_of_nonneg_right h).trans m.2.2.le

theorem main_one (m : θ ∈ simplex k) (h : θ.1 = 1) : θ = vertex k := by
  refine Prod.ext h (funext fun i => le_antisymm ?_ (m.2.1 i))
  have b := Finset.single_le_sum (f := θ.2) (fun j _ => m.2.1 j) (Finset.mem_univ i)
  change θ.2 i ≤ 0
  linarith [m.2.2]

theorem radial (m : θ ∈ simplex k) (h : θ.1 < 1) :
    ∃ η ∈ face k, θ = mix θ.1 (vertex k) η := by
  have p := sub_pos.mpr h
  refine ⟨(0,fun j => θ.2 j / (1-θ.1)),⟨⟨le_rfl,fun j => div_nonneg (m.2.1 j) p.le,?_⟩,rfl⟩,?_⟩
  · simp only [zero_add,← Finset.sum_div]
    rw [div_eq_iff p.ne']
    linarith [m.2.2]
  ext j <;> simp [vertex,mix,mul_div_cancel₀ _ p.ne']

theorem active_le (m : θ ∈ simplex k) (h : IsGreatest (envelope A r a b '' simplex k) u)
    (e : avg (line A r θ) a = u) (g : u < avg (line A r θ) b) (n : η ∈ simplex k) :
    avg (line A r η) a ≤ u := by
  by_contra! z
  obtain ⟨c,i,t⟩ := step_fraction (y := avg (line A r η) b) g
  have v := h.2 ⟨_,mix_mem m n (Ioo_subset_Icc_self i),rfl⟩
  change min (avg (line A r (mix c θ η)) a) (avg (line A r (mix c θ η)) b) ≤ u at v
  rw [mixed_avg,mixed_avg,e] at v
  exact v.not_gt (lt_min (by linarith [mul_pos (sub_pos.mpr i.2) (sub_pos.mpr z)]) t)

theorem active (m : θ ∈ simplex k) (pt : 0 < θ.1) (ht : θ.1 < 1)
    (h : IsGreatest (envelope A r a b '' simplex k) u)
    (face_lt : ∀ η ∈ face k, envelope A r a b η < u)
    (e : avg (line A r θ) a = u) (g : u < avg (line A r θ) b) :
    envelope A r a b (vertex k) = u ∧
    ∃ c ∈ Icc (0:ℝ) 1, line A r θ 1 - line A r θ 0 =
      θ.1 * c * (costs A 1 - costs A 0) := by
  obtain ⟨η,n,z⟩ := radial m ht
  have lin (p : ℝ) : avg (line A r θ) p =
      θ.1 * avg (costs A) p + (1-θ.1) * avg (line A r η) p := by
    conv => lhs; rw [z]
    rw [mixed_avg,line_vertex]
  have vx := active_le m h e g (vertex_mem k)
  rw [line_vertex] at vx
  have vy := active_le m h e g n.1
  have ax : avg (costs A) a = u := by
    apply vx.antisymm
    apply le_of_mul_le_mul_left _ pt
    linarith [lin a,mul_le_mul_of_nonneg_left vy (sub_nonneg.mpr ht.le)]
  have ay : avg (line A r η) a = u := by
    apply mul_left_cancel₀ (sub_pos.mpr ht).ne'
    rw [lin a,ax] at e
    linarith
  have by' : avg (line A r η) b < u := by
    have f := face_lt _ n
    change min (avg (line A r η) a) (avg (line A r η) b) < u at f
    simpa [ay] using f
  have lb : avg (line A r θ) b - u < θ.1 * (avg (costs A) b - u) := by
    linarith [lin b,mul_pos (sub_pos.mpr ht) (sub_pos.mpr by')]
  have px : 0 < avg (costs A) b - u :=
    pos_of_mul_pos_right ((sub_pos.mpr g).trans lb) pt.le
  have ab : b-a ≠ 0 := sub_ne_zero.mpr fun eq => g.ne (eq.symm ▸ e.symm)
  refine ⟨?_,(avg (line A r θ) b-u)/(θ.1*(avg (costs A) b-u)),
    ⟨(div_pos (sub_pos.mpr g) (mul_pos pt px)).le,
      (div_le_one (mul_pos pt px)).mpr lb.le⟩,?_⟩
  · change min (avg (line A r (vertex k)) a) (avg (line A r (vertex k)) b) = _
    rw [line_vertex,ax,min_eq_left (sub_pos.mp px).le]
  have eq := div_mul_cancel₀ (avg (line A r θ) b-u) (mul_pos pt px).ne'
  apply mul_left_cancel₀ ab
  generalize (avg (line A r θ) b-u)/(θ.1*(avg (costs A) b-u)) = c at *
  unfold avg at eq ax e
  linear_combination -eq - e + θ.1 * c * ax

end Split
end FeedbackProof
end
