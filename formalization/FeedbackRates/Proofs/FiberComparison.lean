module

public import FeedbackRates.Proofs.FiberFrequency

/-!
# From a rank bound at most sample labels to a bound at every lift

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

namespace Transfer
open Matrix Estimate Clock
variable {Ω : Type} {B Y K δ ε : ℝ}

variable {τ μ : Type} [Fintype τ] [Fintype μ] {H : Subgroup G} {g : G}
variable {X U V W : Family Ω} {Z T : Data} {a : ∀ _ : ℕ, Ω → G}

def dominates (K B ε : ℝ) (M N : Sq ℂ n) :=
  ∀ s : ℝ, atCost K s M → atCost B (s+ε) N

theorem dominates_of_loss {Z : Sq A n} {M N : Sq ℂ n} {f : G}
    (p : 0 < n) (v : ¬loses (K*n) δ Z g) (l : δ+δ+δ ≤ ε)
    (u : atCost (K+1) δ (conjugate Z g - M))
    (w : atCost (B+1) δ (conjugate Z f - N)) :
    dominates (K+1) B ε M N := by
  intro s h
  obtain ⟨k,b,c⟩ := h.double p u
  have t : (Z.rank:ℝ) ≤ k+δ*n := le_of_not_gt fun j => v ⟨k,c,j⟩
  have a : ((conjugate Z f).rank:ℝ) ≤ (s+δ+δ)*n := by
    rw [conjugate_rank]
    linarith only [b,t]
  have w' : atCost (B+1) δ (N - conjugate Z f) := by simpa only [neg_sub] using w.neg
  exact ((atCost.of_rank a).double p w').mono le_rfl (by linarith only [l])

theorem comparison [H.FiniteIndex] (c : G ⧸ H)
    {F : τ → Family G} {U : τ → Family Ω} {Z : τ → Data}
    (v : ∀ i, Lift ordinary (Z i) (F i)) (w : ∀ i, Lift a (Z i) (U i))
    (d : 0 < δ) (e : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 0 < B → ∀ᶠ n : ℕ in atTop,
      ∀ (μ : Type) [Fintype μ] [Nonempty μ] (s : μ → G),
        ∃ g : G, (g : G ⧸ H) = c ∧ Most δ (fun j => ∀ i ω,
          dominates K B ε (F i n (g*s j)) (U i n ω)) := by
  obtain ⟨B₀,b₀,j⟩ := common_cost Z (fun i => (v i).price)
  obtain ⟨K,k,y⟩ := budget H (Fintype.card τ) B₀ b₀ d (by positivity : 0 < ε/3)
  refine ⟨K+1,by positivity,fun B b => ?_⟩
  filter_upwards [eventually_gt_atTop 0,j,
    eventually_all.mpr (fun i => (v i).near (K+1) (by positivity) (ε/3) (by positivity)),
    eventually_all.mpr (fun i => (w i).near (B+1) (by positivity) (ε/3) (by positivity))]
    with n p t u h
  intro μ _ _ s
  obtain ⟨g,l,q⟩ := avoids c s p b₀ (by positivity) k.le t y
  refine ⟨g,l,q.mono (fun r f i ω => ?_)⟩
  exact dominates_of_loss p (f i) (f:=a n ω) (by linarith) (u i (g*s r)) (h i ω)

end Transfer
end Kummer
end FeedbackProof
end
