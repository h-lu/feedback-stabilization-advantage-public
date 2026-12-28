module

public import FeedbackRates.Proofs.AlgebraicScales

/-!
# No independent algebraic integral frequencies at a common rational exponential argument

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
open Real (exp log)
variable {ι κ : Type} {n m r N L D : ℕ} {x y a b H B : ℝ}

variable {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]

def mix (f : Fin 2 → K) (v : Fin 2 → Fin N) : K := ∑ i, (v i:K) * f i

variable {f : Fin 2 → K} {φ : K →ₐ[ℚ] ℝ}

omit [FiniteDimensional ℚ K] in
theorem mix_real (φ : K →ₐ[ℚ] ℝ) (f : Fin 2 → K) (N : ℕ) :
    φ ∘ mix (N := N) f = form (φ ∘ f) := by
  ext i
  simp [mix,form]

theorem capacity (φ : K →ₐ[ℚ] ℝ) (f : Fin 2 → K) :
    ∃ A : ℝ, 0 < A ∧ ∀ (N : ℕ) (v : Fin 2 → Fin N),
      |φ (mix f v)| ≤ A*N ∧ ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (mix f v)‖ ≤ A*N := by
  let R (σ : K →ₐ[ℚ] ℂ) := ∑ i, ‖σ (f i)‖
  have r (σ) : 0 ≤ R σ := by unfold R; positivity
  let L := ∑ σ, R σ
  have l : 0 ≤ L := Finset.sum_nonneg fun i _ => r i
  have h := mass_pos (φ ∘ f)
  refine ⟨mass (φ ∘ f)+L,by positivity,fun N v => ⟨?_,fun σ => ?_⟩⟩
  · have k : φ (mix f v) = form (φ ∘ f) v := congrFun (mix_real φ f N) v
    rw [k]
    exact (radius _ _).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right l)
      (Nat.cast_nonneg N))
  rw [mix,map_sum]
  apply (norm_sum_le _ _).trans
  have u : R σ ≤ L := Finset.single_le_sum (fun i _ => r i) (Finset.mem_univ σ)
  refine le_trans (b := R σ*N) ?_ (mul_le_mul_of_nonneg_right
    (u.trans (le_add_of_nonneg_left h.le)) (by positivity))
  rw [show R σ = ∑ i, ‖σ (f i)‖ from rfl,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (v i).isLt.le) (norm_nonneg _)

theorem no_independent (ht : LinearIndependent ℚ (φ ∘ f)) (hi : ∀ i, IsIntegral ℤ (f i))
    {u : Fin 1 → ℝ} (hu : LinearIndependent ℚ u)
    (q : ∀ i j, rationalExp (φ (f i) * u j)) : False := by
  obtain ⟨A,p,e⟩ := capacity φ f
  obtain ⟨d,w,s⟩ := funded (t := φ ∘ f) (u := u) q
  let D := Fintype.card (K →ₐ[ℚ] ℂ) + 1
  obtain ⟨N,H,g⟩ := scales w p (mass_pos u) D
  have k := g.big
  have k' := zero_lt_one.trans_le k
  have dim : Fintype.card (Fin 2 → Fin (N^4)) ≤
      (N^6+1)*Fintype.card (Fin 1 → Fin (N^2)) := by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
      Fintype.card_fin,pow_one,← pow_mul,Nat.add_mul,← pow_add]
    exact Nat.le_add_right _ _
  have card : (Fintype.card (Fin 2 → Fin (N^4)) : ℝ) = N^8 := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_mul]
    push_cast
    rfl
  refine g.room.not_ge ?_
  rw [← card]
  apply obstruction (t := mix (N := N^4) f) (φ := φ) (u := form (N := N^2) u)
    g.height (by positivity : 0 < A*(N:ℝ)^4) (card.trans_le g.count) _ _ _ _ g.power _ _
    (distinct hu (N^2)) dim _ (Nat.le_succ _)
  · intro j
    refine ⟨d^(N^4*N^2),by positivity,g.den,fun i => ?_⟩
    rw [show φ (mix f i) = form (φ ∘ f) i from congrFun (mix_real φ f _) i]
    exact s i j
  · intro i; simpa using (e _ i).1
  · intro σ i; simpa using (e _ i).2 σ
  · intro j
    exact le_trans (mul_le_mul_of_nonneg_left (by simpa using radius j u) (by positivity)) g.length
  · intro i
    exact IsIntegral.sum _ fun j _ => (isIntegral_natCast _).mul (hi j)
  · rw [mix_real]
    exact distinct ht _
  simp

end LogMatrix
end FeedbackProof
end
