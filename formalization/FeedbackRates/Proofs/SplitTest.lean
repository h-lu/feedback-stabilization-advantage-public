module

public import FeedbackRates.Proofs.MaximizingGap

/-!
# The two tests for a planar pair with scalar coordinates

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

theorem sufficient (p : regular A) (pr : ∀ i j, 0 < r i j) (e : endpoints (normal A) a b)
    (f : F (normal A) < 1) (h : IsGreatest (envelope A r a b '' simplex k) u)
    (face_lt : ∀ η ∈ face k, envelope A r a b η < u)
    (vert : envelope A r a b (vertex k) < u ∨ F A < L A) :
    F (extend A r) < L (extend A r) := by
  have z : IsGreatest (score true A r '' simplex k) (log (F (extend A r))) := maximum p pr true
  have l : IsGreatest (score false A r '' simplex k) (log (L (extend A r))) := maximum p pr false
  obtain ⟨θ,m,y⟩ := h.1
  have eq := (contact p e (at_max p f h face_lt vert m y)).trans y
  obtain ⟨η,n,t⟩ := z.1
  rw [strict_log p pr,← t]
  apply lt_of_lt_of_le _ (eq.ge.trans (l.2 ⟨_,m,rfl⟩))
  rcases (h.2 ⟨_,n,rfl⟩).eq_or_lt with z|z
  · exact (at_max p f h face_lt vert n z).trans_eq ((contact p e
      (at_max p f h face_lt vert n z)).trans z)
  exact (score_le p r η).trans_lt ((envelope_leader p e n).trans_lt z)

theorem no_strict (p : regular A) (pr : ∀ i j, 0 < r i j) (f : 1 ≤ F (normal A)) :
    F (extend A r) = L (extend A r) := by
  apply scalar_equality pr
  intro c
  rw [remove]
  apply (F_le_L _).eq_or_lt.resolve_right
  exact fun lt => f.not_gt ((exists_strict (normal_unit p)).mp ⟨_,lt⟩)

end Split

open Split

theorem prove_splitTest :
  ∀ k : ℕ, 0 < k → ∀ (A : Family 2 2) (r : Fin 2 → Fin k → ℝ),
    regular A → (∀ i j, 0 < r i j) →
    let B := normal A
    let D := extend A r
    (1 ≤ F B → F D = L D) ∧
    (F B < 1 → ∃ lo hi V V₀ : ℝ, endpoints B lo hi ∧
      let T := envelope A r lo hi
      IsGreatest (T '' simplex k) V ∧ IsGreatest (T '' face k) V₀ ∧
      (F D < L D ↔ V₀ < V ∧ (T (vertex k) < V ∨ F A < L A)) ∧
      (F D < L D → Real.log (L D) = V)) := by
  intro k hk A r p pr B D
  let : NeZero k := ⟨hk.ne'⟩
  refine ⟨no_strict p pr,fun f => ?_⟩
  obtain ⟨a,b,e⟩ := Balance.endpoints_exist (Plane.normal_unit p) f
  obtain ⟨u,v,h,s⟩ := maxima A r a b
  refine ⟨a,b,u,v,e,h,s,⟨fun g => (necessary p pr e h s g).2,?_⟩,
    fun g => (necessary p pr e h s g).1⟩
  rintro ⟨lt,y⟩
  exact sufficient p pr e f h (fun η n => (s.2 ⟨η,n,rfl⟩).trans_lt lt) y

end FeedbackProof
end
