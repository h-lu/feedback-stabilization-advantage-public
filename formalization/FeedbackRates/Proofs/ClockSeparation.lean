module

public import FeedbackRates.Proofs.ClockCriterion

/-!
# Distinguishing an adaptive choice of an embedding from a choice of a short list of tests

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

variable {X M N U V : Matrix (Fin n) (Fin n) ℂ}

variable {g : G} {c : Fin n} {h h' : ι → Fin n} {H : Subgroup G}

def short (H : Subgroup G) (n m : ℕ) (σ : ℝ) :=
  H.index*(m*(40*(1+log n))) < σ*n/2

theorem simultaneous (q : Shape ι) [DecidableEq ι] [Fintype ι]
    (v : ∀ i, rationalExp (t i)) (u : LinearIndependent ℚ t)
    (e : q.quad t = 0) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ H : Subgroup G, ∀ [H.FiniteIndex],
      ∀ᶠ n : ℕ in atTop, ∃ (z : A) (r : ι → A),
        (z:ℂ) = primitive n ∧ marked n t r ∧
        (∀ c h, controlled (probe q n z r c h) (16*log n)) ∧
        (∀ {g c h}, Labels n z r g c h → spread H (probe q n z r c h) g 3 σ) ∧
        ∀ (a : G ⧸ H) (F : Finset (Fin n × (ι → Fin n))), short H n F.card σ →
          ∃ g : G, (g : G ⧸ H) = a ∧ ∃ c h, Labels n z r g c h ∧ (c,h) ∉ F ∧
            ∀ x ∈ F, ∀ k : ℕ,
              small (conjugate (probe q n z r x.1 x.2) g) k (exp (-(σ*n))) →
                (probe q n z r x.1 x.2).rank ≤ 2*k := by
  obtain ⟨σ,p,w⟩ := rank_gap q v u e 3
  refine ⟨σ,p,fun H _ => ?_⟩
  filter_upwards [w H,probe_cost q v,eventually_ge_atTop 2] with n x y b
  have d : 0 < n := by omega
  obtain ⟨z,s,_⟩ := primitive_lift d
  obtain ⟨r,f⟩ := marking d v
  refine ⟨z,r,s,f,y s f,x s f,fun a F l => ?_⟩
  obtain ⟨g,j,h⟩ := avoid (P:=fun i : F => probe q n z r i.val.1 i.val.2)
    a b (by positivity : 0 ≤ σ*n) (fun _ => y s f _ _)
    (by rw [Fintype.card_coe]; exact l)
  obtain ⟨c,y,t⟩ := labels d s f g
  refine ⟨g,j,c,y,t,fun k => ?_,fun i v => h ⟨i,v⟩⟩
  obtain ⟨l₁,l₂,_⟩ := x s f t
  have r' : (probe q n z r c y).rank ≤ 2*allowance n 3 := h ⟨(c,y),k⟩ _ l₁
  have := tight d
  omega

end Clock

end Kummer
end FeedbackProof
end
