module

public import FeedbackRates.Proofs.ScoreBounds

/-!
# Propagation of the open-loop maximum along a maximizing segment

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

theorem strict_log (p : regular A) (pr : ∀ i j, 0 < r i j) :
    F (extend A r) < L (extend A r) ↔ log (F (extend A r)) < log (L (extend A r)) := by
  have g := regular_extend p fun i j => (pr i j).ne'
  exact (Real.log_lt_log_iff (regular_F g) (regular_L g)).symm

theorem propagate (p : regular A) (e : endpoints (normal A) a b)
    (f : IsGreatest (score true A r '' simplex k) s)
    (l : IsGreatest (score false A r '' simplex k) t)
    (lt : s < t) (n : η ∈ simplex k) (h : t ≤ envelope A r a b η) :
    score false A r η = t ∧ envelope A r a b η = t := by
  obtain ⟨θ,m,y⟩ := l.1
  obtain ⟨c,pc,b'⟩ := step_fraction (y := score false A r η) lt
  have i : c ∈ Icc (0:ℝ) 1 := ⟨pc.1.le,pc.2.le⟩
  have step (ξ) (k' : ξ ∈ simplex k) (g : score false A r ξ = t) :
      score false A r (mix c ξ η) = t ∧ envelope A r a b η = t := by
    have u := mix_mem k' n i
    have q := concave_score (r := r) p k' n i
    rw [g] at q
    have z := (f.2 ⟨_,u,rfl⟩).trans_lt (b'.trans_le q)
    have bound := l.2 ⟨_,u,rfl⟩
    have lower := concave_env (A := A) (r := r) (θ := ξ) (η := η) (a := a) (b := b) i
    rw [← contact p e z] at lower
    have tξ := envelope_leader (r := r) p e k'
    rw [g] at tξ
    have b₁ := mul_le_mul_of_nonneg_left tξ i.1
    have b₂ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr i.2)
    refine ⟨bound.antisymm (by linarith),le_antisymm ?_ h⟩
    apply le_of_mul_le_mul_left _ (sub_pos.mpr pc.2)
    linarith
  refine ⟨le_antisymm (l.2 ⟨_,n,rfl⟩) ?_,(step _ m y).2⟩
  apply limit_score p m n pc.1 pc.2
  intro j
  suffices z : score false A r (mix (c^j) θ η) = t from z.ge
  induction j with
  | zero =>
    have h : mix 1 θ η = θ := by ext i <;> simp [mix]
    rwa [pow_zero,h]
  | succ j ih =>
    rw [pow_succ',← iter_mix]
    exact (step _ (mix_mem m n ⟨pow_nonneg i.1 _,pow_le_one₀ i.1 i.2⟩) ih).1

theorem necessary (p : regular A) (pr : ∀ i j, 0 < r i j) (e : endpoints (normal A) a b)
    (l : IsGreatest (envelope A r a b '' simplex k) u)
    (s : IsGreatest (envelope A r a b '' face k) v)
    (lt : F (extend A r) < L (extend A r)) :
    log (L (extend A r)) = u ∧ v < u ∧ (envelope A r a b (vertex k) < u ∨ F A < L A) := by
  have f : IsGreatest (score true A r '' simplex k) (log (F (extend A r))) := maximum p pr true
  have z : IsGreatest (score false A r '' simplex k) (log (L (extend A r))) := maximum p pr false
  have g := (strict_log p pr).mp lt
  obtain ⟨θ,m,y⟩ := z.1
  have lb : log (L (extend A r)) ≤ u :=
    y.ge.trans ((envelope_leader p e m).trans (l.2 ⟨_,m,rfl⟩))
  obtain ⟨η,n,r'⟩ := l.1
  have eq := ((propagate p e f z g n (lb.trans r'.ge)).2.symm.trans r')
  have gap (ξ) (hx : ξ ∈ simplex k) (y : u ≤ envelope A r a b ξ) :
      score true A r ξ < score false A r ξ := by
    rw [(propagate p e f z g hx (lb.trans y)).1]
    exact (f.2 ⟨_,hx,rfl⟩).trans_lt g
  refine ⟨eq,?_,?_⟩
  · obtain ⟨ξ,⟨hx,b⟩,rfl⟩ := s.1
    exact lt_of_not_ge fun h => (positive_main (gap ξ hx h)).ne b.symm
  apply or_iff_not_imp_left.mpr
  intro b'
  have b := gap _ (vertex_mem k) (le_of_not_gt b')
  rw [at_vertex,at_vertex] at b
  exact (Real.log_lt_log_iff (regular_F p) (regular_L p)).mp b

end Split
end FeedbackProof
end
