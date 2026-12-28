module

public import FeedbackRates.Proofs.WeylLattice

/-!
# A quadratic independence criterion for cyclic commutators with no auxiliary labels

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Clock
open Matrix Estimate Window Window.Fourier
variable {B K Y R δ σ ρ : ℝ} {u v : ℂ}

namespace Weyl
variable {a b s : A} {g : G} {c : Fin n} {h : ι → Fin n}

variable {H J : ι → ℕ} {L : ℕ} {q : Shape ι}

theorem box_theorem [Fintype ι] (v : covers q) (u : LinearIndependent ℚ t)
    (p : ∀ i, rationalExp (t i)) (m : ℕ) :
    ∃ δ σ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < σ ∧
      ∀ (U : Subgroup G) [U.FiniteIndex], ∃ D : ℕ, 0 < D ∧
      ∀ᶠ n : ℕ in atTop, ∀ {z : A}, (z:ℂ) = primitive n →
        ∀ {r : ι → A}, marked n t r → grid_test q t n m D z r U δ σ := by
  obtain ⟨δ,σ,b,e,h,f⟩ := separates_of_independent v u p m
  refine ⟨δ,σ,b,e,h,fun U _ => ?_⟩
  obtain ⟨D,i,w⟩ := stable p u U
  refine ⟨D,i,?_⟩
  have l := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop b
  filter_upwards [eventually_gt_atTop 0,l.eventually (eventually_ge_atTop (D:ℝ)),f,table_cost q p]
    with n a j s y
  intro z c r k
  exact build q a i b e (Nat.le_floor j) c k (y c k) (w a k) s

def comparison (q : Shape ι) (n : ℕ) (z : A) (r : ι → A) :=
  commute n z (r q.a) (r q.b) - commute n z (r q.c) (r q.d)

theorem zero_origin (q : Shape ι) (n : ℕ) (z : A) (r : ι → A) :
    target q n z r 0 = comparison q n z r := by
  simp [target,probe,comparison,correction]

theorem canonical [Fintype ι] (v : covers q) (u : LinearIndependent ℚ t)
    (p : ∀ i, rationalExp (t i)) (m : ℕ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {z : A}, (z:ℂ) = primitive n → ∀ {r : ι → A}, marked n t r →
        signature (conjugate (comparison q n z r) 1) m σ (q.quad t = 0) := by
  obtain ⟨δ,σ,b,_,h,f⟩ := separates_of_independent v u p m
  refine ⟨σ,h,?_⟩
  filter_upwards [f] with n a
  intro z e r k
  have w : sends n r 0 1 := ⟨fun _ _ => rfl,fun _ => by simp⟩
  have d : short δ n (0 : ι → ℕ) := fun _ => by simp; positivity
  simpa only [zero_origin,eq_self,and_true] using a e k w d 0 d

def rare (q : Shape ι) (t : ι → ℝ) :=
  ∃ σ : ℝ, 0 < σ ∧ ∃ᶠ n : ℕ in atTop, ∃ (z : A) (r : ι → A),
    (z:ℂ) = primitive n ∧ marked n t r ∧
      small (conjugate (comparison q n z r) 1) (allowance n 3) (exp (-(σ*n)))

theorem rare_iff [Fintype ι] (v : covers q) (u : LinearIndependent ℚ t)
    (p : ∀ i, rationalExp (t i)) : rare q t ↔ q.quad t = 0 := by
  obtain ⟨σ,h,f⟩ := canonical v u p 3
  constructor
  · rintro ⟨ρ,b,y⟩
    by_contra z
    obtain ⟨δ,γ,o,_,s,g⟩ := readout q t 3
    have t' := mt (base_eq t q).mp z
    obtain ⟨n,⟨w,r,d,l,m⟩,j,c,e⟩ := (y.and_eventually
      ((eventually_gt_atTop 0).and (g.and (central_choice s b t' 3)))).exists
    have a : sends n r 0 1 := ⟨fun _ _ => rfl,fun _ => by simp⟩
    have k := c d l a (fun _ => by simp; positivity) 0 (fun _ => Nat.zero_le _)
    rw [zero_origin,match_value] at k
    have := e _ k _ m
    have := tight j
    omega
  intro e
  refine ⟨σ,h,Eventually.frequently ?_⟩
  filter_upwards [eventually_gt_atTop 0,f] with n a l
  obtain ⟨z,w,_⟩ := primitive_lift a
  obtain ⟨r,k⟩ := marking a p
  exact ⟨z,r,w,k,(l w k).1 e⟩

def excludes (q : Shape ι) :=
  ∀ t : ι → ℝ, (∀ i, rationalExp (t i)) → (∀ i, 0 < t i) →
    LinearIndependent ℚ t → ¬rare q t

theorem excludes_iff [Fintype ι] [DecidableEq ι] (v : covers q) :
    excludes q ↔ q.FixedValue := by
  unfold excludes Shape.FixedValue
  refine forall_congr' fun t => imp_congr_right fun p => imp_congr_right fun _ =>
    imp_congr_right fun u => ?_
  exact not_congr ((rare_iff v u p).trans (q.line_zero _).symm)

theorem criterion : LogTest.Rigidity ↔ excludes chain ∧ excludes grid := by
  rw [excludes_iff (q:=chain) (by intro i; fin_cases i <;> decide),
    excludes_iff (q:=grid) (by intro i; fin_cases i <;> decide),rigidity_shapes]

end Weyl

end Clock

end Kummer
end FeedbackProof
end
