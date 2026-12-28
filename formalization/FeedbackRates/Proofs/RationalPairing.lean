module

public import FeedbackRates.Proofs.ReachSpan

/-!
# Rational witnesses for the zero-pairing branch

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Vanish
open Couple Matrix
variable {A : Family 2 d} {a b : Fin d} {x y l v : Vec d} {n : ℕ}

theorem rational_product (r : rational A) (w : Word 2) (j k : Fin d) :
    ∃ q : ℚ, prod A w j k = q := by
  induction w generalizing j k with
  | nil =>
    refine ⟨if j = k then 1 else 0,?_⟩
    simp [Matrix.one_apply,apply_ite Rat.cast]
  | cons i w ih =>
    choose u e using fun t => ih j t
    choose v f using fun t => r i t k
    exact ⟨∑ t, u t * v t,by simp [prod_cons,Matrix.mul_apply,e,f]⟩

theorem rational_block (r : rational A) (a b : Fin d) : rational (normalizedBlock A a b) := by
  intro i j k
  rw [normalizedBlock,Matrix.of_apply]
  split
  · obtain ⟨x,h⟩ := r i j k
    obtain ⟨y,l⟩ := r i b b
    exact ⟨x/y,by rw [h,l,Rat.cast_div]⟩
  exact ⟨0,by simp⟩

def project (f : ℝ →ₗ[ℚ] ℚ) (v : Vec d) : Vec d := fun j => f (v j)

theorem project_mul (f : ℝ →ₗ[ℚ] ℚ) {s : ℝ} (h : ∃ q : ℚ, s = q) (t : ℝ) :
    (f (s*t) : ℝ) = s * (f t : ℝ) := by
  obtain ⟨q,rfl⟩ := h
  rw [← Rat.smul_def,map_smul,smul_eq_mul,Rat.cast_mul]

theorem projected {X Y : Word 2} (f : ℝ →ₗ[ℚ] ℚ) (u : f 1 = 1) (r : rational A)
    (h : signData A a b X Y l v) : signData A a b X Y (project f l) (project f v) := by
  obtain ⟨sx,sy,m,i,j,e,n,g,o⟩ := h
  have p := rational_product (rational_block r a b)
  refine ⟨sx,sy,m,i,j,?_,by simp [project,n,u],?_,by simp [project,o,u]⟩
  · ext k
    have y := congrArg (fun t : ℝ => (f t:ℝ)) (congrFun e k)
    simp only [vecMul,dotProduct,Pi.smul_apply,smul_eq_mul,map_sum,Rat.cast_sum,
      project_mul f (p X a a)] at y
    rw [Pi.smul_apply,smul_eq_mul,vecMul,dotProduct]
    refine Eq.trans (Finset.sum_congr rfl (fun t _ => ?_)) y
    rw [mul_comm (l t),project_mul f (p X t k),mul_comm]
    rfl
  ext k
  have y := congrArg (fun t : ℝ => (f t:ℝ)) (congrFun g k)
  simp only [mulVec,dotProduct,map_sum,Rat.cast_sum] at y
  rw [mulVec,dotProduct]
  refine Eq.trans (Finset.sum_congr rfl (fun t _ => ?_)) y
  rw [project_mul f (p Y k t)]
  rfl

theorem rational_sign (r : rational A) (h : critical A a b) :
    ∃ (X Y : Word 2) (l v : Fin d → ℚ),
      signData A a b X Y (fun j => l j) (fun j => v j) := by
  obtain ⟨X,Y,l,v,g⟩ := (prove_coupling d A a b h).1
  obtain ⟨f,t⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Rat.cast_injective)
  have e : f 1 = 1 := by
    have j := LinearMap.congr_fun t 1
    simpa using j
  exact ⟨X,Y,f ∘ l,f ∘ v,projected f e r g⟩

theorem witness (r : rational A) (h : critical A a b)
    (neg : ∃ i, A i a a / A i b b < 0) :
    ¬ F A < L A ↔ ∃ l v : Fin d → ℚ, l a = 1 ∧ v b = 1 ∧
      supported a b (fun j => v j) ∧
      ∀ w : Word 2, w.length ≤ d → dotProduct (fun j => (l j:ℝ))
        ((prod (normalizedBlock A a b) w).mulVec (fun j => v j)) = 0 := by
  constructor
  · intro k
    obtain ⟨X,Y,l,v,s⟩ := rational_sign r h
    have y := given h.1 h.2.1 h.2.2.1 s
    have t := ((prove_coupling d A a b h).2 X Y _ _ s).2 neg
    exact ⟨l,v,by exact_mod_cast y.la,by exact_mod_cast y.xb,y.xs,
      fun w _ => by_contra fun u => k (t.mpr ⟨_,⟨w,rfl⟩,u⟩)⟩
  rintro ⟨l,v,i,k,s,t⟩
  apply Eq.not_lt
  apply (no_improvement h).mpr
  refine ⟨fun j => l j,fun j => v j,1,by simp [i],by simp [k],abs_one,s,fun w => ?_⟩
  rw [(finite_test _ _ _).mpr t w,mul_zero]

end Vanish
end FeedbackProof
end
