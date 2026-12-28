module

public import FeedbackRates.Proofs.LineTest

/-!
# Principal interval blocks cannot have a higher feedback rate

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Strip

variable {A : Family m d} {e : Fin k → Fin d}

def pick (A : Family m d) (e : Fin k → Fin d) : Family m k :=
  fun i => (A i).submatrix e e

structure Segment (e : Fin k → Fin d) : Prop where
  mono : StrictMono e
  fill : ∀ i j v, e i ≤ v → v ≤ e j → v ∈ Set.range e

theorem Segment.tri (s : Segment e) (h : upper A) : upper (pick A e) :=
  fun i j k lt => h i (e j) (e k) (s.mono lt)

theorem Segment.product (s : Segment e) (h : upper A) (w : Word m) (i j : Fin k) :
    prod (pick A e) w i j = prod A w (e i) (e j) := by
  induction w generalizing i j with
  | nil => simp [Matrix.one_apply,s.mono.injective.eq_iff]
  | cons b w ih =>
    rw [prod_cons,prod_cons,Matrix.mul_apply,Matrix.mul_apply]
    apply Fintype.sum_of_injective e s.mono.injective
    · intro t nt
      by_cases l : t < e i
      · rw [triangular_prod h w l,zero_mul]
      have g : e j < t := lt_of_not_ge (fun q => nt (s.fill i j t (le_of_not_gt l) q))
      rw [h _ _ _ g,mul_zero]
    intro t
    rw [ih]
    rfl

theorem Segment.apply (s : Segment e) (h : upper A) (w : Word m) (x : Vec k) (i : Fin k) :
    (prod (pick A e) w).mulVec x i =
      (prod A w).mulVec (Function.extend e x 0) (e i) := by
  rw [Matrix.mulVec,Matrix.mulVec,dotProduct,dotProduct]
  apply Fintype.sum_of_injective e s.mono.injective
  · intro t nt
    rw [Function.extend_apply' _ _ _ nt,Pi.zero_apply,mul_zero]
  intro t
  rw [s.product h,s.mono.injective.extend_apply]

theorem Segment.rate [NeZero m] [NeZero k] [NeZero d]
    (s : Segment e) (h : upper A) : F (pick A e) ≤ F A := by
  obtain ⟨x,hx,w⟩ := (le_F_iff pi_norm (F_nn (pick A e))).mp le_rfl
  apply (le_F_iff pi_norm (F_nn (pick A e))).mpr
  have k (v : Word m) : ‖(prod (pick A e) v).mulVec x‖ ≤
      ‖(prod A v).mulVec (Function.extend e x 0)‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    rw [s.apply h]
    exact norm_le_pi_norm _ _
  refine ⟨Function.extend e x 0,?_,fun v hv => (w v hv).trans (k v)⟩
  change ‖x‖ = 1 at hx
  change ‖Function.extend e x 0‖ = 1
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    by_cases t : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := t
      rw [s.mono.injective.extend_apply]
      exact (norm_le_pi_norm _ _).trans_eq hx
    simp [Function.extend_apply' x (0 : Vec d) i t]
  simpa only [prod_nil,Matrix.one_mulVec,hx] using k []

theorem Segment.pos (s : Segment e) (h : positiveTri A) : positiveTri (pick A e) := by
  have t := s.tri h.1
  have p (i j) : 0 < pick A e i j j := h.2.2 _ _
  exact ⟨t,Tri.regular_diag t (fun i j => (p i j).ne'),p⟩

def two (a b : Fin d) : Fin 2 → Fin d := ![a,b]

theorem adj {a b : Fin d} (h : b.val = a.val+1) : Segment (two a b) := by
  constructor
  · intro i j k
    have l : i = 0 := by omega
    have m : j = 1 := by omega
    rw [l,m]
    exact show a < b by omega
  intro i j v u w
  have p (k) : two a b k = a ∨ two a b k = b := by fin_cases k <;> simp [two]
  rcases (show v = a ∨ v = b by have := p i; have := p j; omega) with rfl|rfl
  · exact ⟨0,rfl⟩
  exact ⟨1,rfl⟩

end Strip
end FeedbackProof
end
