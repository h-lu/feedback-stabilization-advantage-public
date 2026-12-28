module

public import FeedbackRates.Proofs.BandProducts
public import FeedbackRates.Proofs.SeriesScale

/-!
# Uniform square root threshold for identifying diagonal products by their phases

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

namespace Band
open Matrix Estimate
variable {X τ υ : Type} {H L : Subgroup G} {B K Y R C δ σ : ℝ}

variable [Fintype ι] {a : ι → ℤ} {s : Finset X} {w : X → ι → ℤ}

variable {Δ : Type} [Fintype X] [Fintype Δ] [DecidableEq Δ] {N P : ℕ} {b : X → ι → ℤ}

variable [DecidableEq X]
variable [Fintype τ] {I J : τ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]

def observed (n : ℕ) (t : ι → ℝ) (r : ι → A) (b : X → ι → ℤ)
    (k : ℕ) (g : G) (x : Δ → X) :=
  root r g (total b x) * (trunc k (∑ j, value n t (b (x j))) : ℂ)

theorem series (a : G ⧸ H) [H.FiniteIndex]
    {Z : (i : τ) → Probe (Δ → X) (I i) (J i)}
    {W : τ → X → ι → ℤ}
    (p : 0 < n) (u : 0 < P) (pm : 0 < m) (v : 0 < N) (s : Fintype.card Δ ≤ N^2)
    (e : marked n t r) (h : height t C) (b : ∀ i, balanced n P (W i))
    (y : ∀ i, (Z i).bounded B)
    (w : 0 ≤ K) (c : 0 ≤ B) (hs : 0 ≤ σ)
    (l : K + exp σ * (↑(m*N*P)*C) ≤ σ*k)
    (limit : H.index * (Fintype.card τ * (4*B+2*(↑(m*N*P)*C)+1)) + log 2 < δ*K) :
    ∃ g : G, (g : G ⧸ H) = a ∧ ∀ i,
      (1-δ)*(((Z i).apply (fun x => ∏ j, powers r (W i (x j)))).rank:ℝ) ≤
        ((Z i).view g (observed n t r (W i) k g)).rank +
        2*(Fintype.card ι * (Fintype.card (Δ → X):ℝ) / (m:ℝ)^2) := by
  obtain ⟨g,f,j⟩ := Band.compare a (W:=fun i => total (W i))
    (T:=fun i => tails (W i) (m*N*P) n) p e h (fun _ _ => outside) y w c hs l limit
  refine ⟨g,f,fun i => ?_⟩
  have d : sampled r (total (W i)) = fun x : Δ → X => ∏ j, powers r (W i (x j)) :=
    funext fun x => multiply _ _ (fun i => (e i).1.1)
  have l' : localModel n t r (total (W i)) k g = observed (Δ:=Δ) n t r (W i) k g :=
    funext fun x => by rw [localModel,observed,aggregate]
  rw [← d,← l']
  exact (j i).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (scaled_size p u (b i) v s pm) (by norm_num)))

def estimate (H : Subgroup G) (M P m : ℕ) (B C : ℝ) :=
  (H.index:ℝ) * (M * (4*B+2*(m*P*C)+1)) + log 2 + 1

def degree (H : Subgroup G) (M P m : ℕ) (B C : ℝ) :=
  (m:ℝ) * estimate H M P m B C + exp 1*(m*P*C)

theorem threshold (M P m N : ℕ) (p : 0 < m) (v : 0 < N) (b : 0 ≤ B) (c : 0 ≤ C)
    (H : Subgroup G) :
    ∃ K : ℝ, 0 ≤ K ∧ K + exp 1 * (↑(m*N*P)*C) = degree H M P m B C * N ∧
      H.index * (M * (4*B+2*(↑(m*N*P)*C)+1)) + log 2 < 1/(m:ℝ)*K := by
  have l : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  refine ⟨(m:ℝ)*(estimate H M P m B C*N),by unfold estimate; positivity,?_,?_⟩
  · unfold degree
    push_cast
    ring
  rw [← mul_assoc (1/(m:ℝ)),div_mul_cancel₀ _ (by positivity),one_mul,estimate]
  push_cast
  have y : 1 ≤ (N:ℝ) := by exact_mod_cast v
  linarith only [mul_nonneg (show 0 ≤ (H.index:ℝ)*(M*(4*B+1))+log 2 by positivity)
    (sub_nonneg.mpr y),y]

end Band

end Kummer
end FeedbackProof
end
