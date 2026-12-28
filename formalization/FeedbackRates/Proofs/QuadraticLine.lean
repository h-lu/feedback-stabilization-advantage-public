module

public import FeedbackRates.Proofs.QuadraticPackets

/-!
# A rank-five and a rank-six realization of the logarithmic obstruction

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

variable {R : Type} [CommRing R]

def theta : ℂ := 2 * Real.pi * Complex.I

theorem theta_ne : theta ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

def normalized (t : ι → ℝ) : ι → ℂ := fun i => (t i:ℂ)/theta

theorem irrational_pair (k : LinearIndependent ℚ t) {i j : ι} (w : i ≠ j) :
    Irrational (t i / t j) := by
  rintro ⟨c,e⟩
  have s : t i = c • t j := by
    rw [Rat.smul_def]
    exact (div_eq_iff (k.ne_zero j)).mp e.symm
  apply k.notMem_span i
  exact s.symm ▸ Submodule.smul_mem _ c (Submodule.subset_span ⟨j,w.symm,rfl⟩)

namespace Shape

variable (q : Shape ι)

theorem normalized_quad (t : ι → ℝ) :
    q.quad (normalized t) = ((q.quad (R:=ℝ) t):ℂ) / theta^2 := by
  simp [quad,normalized,div_mul_div_comm,sq,sub_div]

theorem necessity (h : LogTest.Rigidity) (a : ∀ i, rationalExp (t i))
    (p : ∀ i, 0 < t i) (k : LinearIndependent ℚ t) : q.quad t ≠ 0 := by
  intro e
  have g : (t q.c / t q.a) * t q.d = t q.b := by
    rw [div_mul_eq_mul_div,div_eq_iff (p q.a).ne',mul_comm (t q.b)]
    exact (sub_eq_zero.mp e).symm
  have l : (t q.c / t q.a) * t q.a = t q.c := div_mul_cancel₀ _ (p _).ne'
  exact obstruction_of_grid h (div_pos (p _) (p _)) (irrational_pair k q.ac.symm)
    (p _) (p _) (irrational_pair k q.ad) (a _) (a _) (l.symm ▸ a _) (g.symm ▸ a _)

variable [DecidableEq ι] [Fintype ι]

def line (t : ι → ℝ) : Coords ι ℂ := q.act (normalized t) top

theorem line_nonzero (t : ι → ℝ) : q.line t ≠ 0 := by
  intro h
  have l := congrFun h (some none)
  simp [line,act,top] at l

def FixedValue : Prop := ∀ t : ι → ℝ, (∀ i, rationalExp (t i)) →
  (∀ i, 0 < t i) → LinearIndependent ℚ t → q.line t none ≠ 0

theorem line_zero (t : ι → ℝ) : q.line t none = 0 ↔ q.quad t = 0 := by
  change q.value top (normalized t) = 0 ↔ _
  rw [q.eval_top,q.normalized_quad,div_eq_zero_iff]
  simp [theta_ne]

theorem fixed_value (h : LogTest.Rigidity) : q.FixedValue := fun _ a p k u =>
  q.necessity h a p k ((q.line_zero _).mp u)

end Shape

theorem rigidity_shapes : LogTest.Rigidity ↔ chain.FixedValue ∧ grid.FixedValue := by
  refine ⟨fun h => ⟨chain.fixed_value h,grid.fixed_value h⟩,?_⟩
  rintro ⟨c,g⟩
  apply alternatives.mpr
  intro α p k
  constructor
  · rintro ⟨x,v,a,b,d⟩
    have r := mul_pos p v
    refine c ![x,α*x,α*(α*x)] ?_ ?_ (chain_independent k v.ne') ((chain.line_zero _).mpr ?_)
    · intro j; fin_cases j <;> assumption
    · intro j; fin_cases j
      · exact v
      · exact r
      exact mul_pos p r
    change x*(α*(α*x)) - (α*x)*(α*x) = 0
    ring
  rintro ⟨x,y,v,w,a,b,d,e,f⟩
  refine g ![x,y,α*x,α*y] ?_ ?_ f ((grid.line_zero _).mpr ?_)
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j
    · exact v
    · exact w
    · exact mul_pos p v
    exact mul_pos p w
  change x*(α*y) - y*(α*x) = 0
  ring

end Kummer
end FeedbackProof
end
