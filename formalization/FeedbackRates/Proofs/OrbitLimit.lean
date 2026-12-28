module

public import FeedbackRates.Proofs.NoSigns

/-!
# Limit products of a sequence of families with no strict contraction

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Couple
open Real (exp log)
open Pivot Tri
variable {A : Family 2 d} {a b i j : Fin d} {X Y w v : Word 2} {l x y : Vec d}
  {P Q : Mat d} {p q t s u : ℝ}

def realized (A : ℕ → Family m d) (P : Mat d) :=
  ∃ w : ℕ → Word m, Tendsto (fun n => prod (A n) (w n)) atTop (𝓝 P)

theorem mul_realized {A : ℕ → Family m d} (p : realized A P) (q : realized A Q) :
    realized A (P*Q) := by
  obtain ⟨w,p⟩ := p
  obtain ⟨v,q⟩ := q
  exact ⟨fun n => v n ++ w n,by simpa only [prod_append] using p.mul q⟩

theorem witness [NeZero m] [NeZero d] {A : ℕ → Family m d} (h : ∀ n, 1 ≤ F (A n)) :
    ∃ x, ‖x‖ = 1 ∧ ∀ P, realized A P → 1 ≤ ‖P.mulVec x‖ := by
  choose y a b using fun n => (le_F_iff pi_norm zero_le_one).mp (h n)
  obtain ⟨x,hx,φ,m,t⟩ := pi_norm.sphere_compact.tendsto_subseq a
  refine ⟨x,hx,?_⟩
  rintro P ⟨w,p⟩
  apply ge_of_tendsto (apply_lim (p.comp m.tendsto_atTop) t).norm
  apply Eventually.of_forall
  intro n
  change 1 ≤ ‖(prod (A (φ n)) (w (φ n))).mulVec (y (φ n))‖
  by_cases e : w (φ n) = []
  · simp [e,a]
  simpa only [one_pow] using b (φ n) _ e

theorem orbit [NeZero m] [NeZero d] {A : ℕ → Family m d} (h : ∀ n, 1 ≤ F (A n)) :
    ∃ M : Set (Vec d), M.Nonempty ∧ IsClosed M ∧ (∀ x ∈ M, 1 ≤ ‖x‖) ∧
      ∀ P, realized A P → MapsTo P.mulVec M M := by
  obtain ⟨x,_,b⟩ := witness h
  let S := (fun P : Mat d => P.mulVec x) '' {P | realized A P}
  have n : S.Nonempty := ⟨_,1,⟨fun _ => [],by simp⟩,rfl⟩
  have sub : S ⊆ {y | 1 ≤ ‖y‖} := by
    rintro _ ⟨P,p,rfl⟩
    exact b P p
  refine ⟨closure S,n.mono subset_closure,isClosed_closure,fun _ hx =>
    closure_minimal sub (isClosed_le continuous_const continuous_norm) hx,?_⟩
  intro P p
  apply MapsTo.closure _ (continuous_const.matrix_mulVec continuous_id)
  rintro _ ⟨Q,q,rfl⟩
  exact ⟨_,mul_realized p q,(Matrix.mulVec_mulVec _ _ _).symm⟩

theorem F_closed [NeZero m] [NeZero d] {A : ℕ → Family m d} {C : Family m d}
    (h : ∀ n, 1 ≤ F (A n)) (l : ∀ i, Tendsto (fun n => A n i) atTop (𝓝 (C i))) :
    1 ≤ F C := by
  obtain ⟨x,p,b⟩ := witness h
  apply (le_F_iff pi_norm zero_le_one).mpr
  refine ⟨x,p,fun w hw => ?_⟩
  clear hw
  rw [one_pow]
  apply b
  refine ⟨fun _ => w,?_⟩
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [prod_cons]
    exact ih.mul (l i)

def change (P Q : Mat d) (A : Family m d) : Family m d := fun i => P*A i*Q

theorem det_ne (e : Q*P = 1) : P.det ≠ 0 := by
  intro n
  have k := congrArg Matrix.det e
  rw [Matrix.det_mul,n,mul_zero,Matrix.det_one] at k
  exact zero_ne_one k

theorem rates_change [NeZero m] [NeZero d] (A : Family m d) (e : Q*P = 1) :
    F (change P Q A) = F A :=
  (similar (det_ne e) (A := A) (B := change P Q A)
    fun i => by rw [change,Matrix.mul_assoc (P*A i),e,Matrix.mul_one]).1.symm

theorem prod_change (A : Family m d) (e : Q*P = 1) (f : P*Q = 1) (w : Word m) :
    prod (change P Q A) w = P*prod A w*Q := by
  induction w with
  | nil => simp [f]
  | cons i w ih =>
    rw [prod_cons,ih,prod_cons,change,Matrix.mul_assoc (P*prod A w),← Matrix.mul_assoc Q,
      ← Matrix.mul_assoc Q,e,Matrix.one_mul]
    simp only [Matrix.mul_assoc]

end Couple
end FeedbackProof
end
