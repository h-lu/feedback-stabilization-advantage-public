module

public import FeedbackRates.Proofs.OrbitDiskApproximation

/-!
# One translate for all accuracy allocations and choices of logarithm

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer.OrbitDisk
open Matrix Estimate Polynomial LogMatrix Spectrum
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} {D N n m : ℕ} {B H K Y E x r : ℝ}
variable {L : Subgroup G} {g : G} {p q : A[X]} {z w : ℂ} {l : Level}


open LogMatrix.GlobalJet (trunc trunc_tail)
variable {μ : Type} [Fintype μ] {U V σ R : ℝ} {j b : ℕ}
variable {F : μ → Matrix ι κ A[X]} {c : μ → A} {t : μ → ℂ}

variable [Fintype ι] [Fintype κ] [Fintype τ]

def admissible (F : μ → Matrix ι κ A[X]) (g : G) (c : μ → A)
    (x U K : ℝ) (W : ℕ) : Prop :=
  ∃ (t : μ → ℂ) (n : ℕ) (R σ : ℝ), (∀ i, included g (c i) = Complex.exp (t i)) ∧
    (∀ i, ‖t i‖ ≤ R) ∧ 0 ≤ σ ∧ K ≤ σ*n+U-exp σ*R ∧ (approx F g x n t).rank ≤ W

variable {W : ℕ}

theorem paid (a : ∀ i, controlled (F i) D H) (m : (Fintype.card μ:ℝ) ≤ exp V)
    (s : (d:ℝ) ≤ exp U) (h : ∀ i, ‖included g (c i)‖ ≤ exp U)
    (k : 0 ≤ K) (p : admissible F g c x U K W) :
    approximates (view (cleared F c d) g x) (bill x V U H D) K W := by
  obtain ⟨t,n,R,σ,e,y,v,k',l⟩ := p
  rw [read_clear,bill]
  apply Estimate.scale (by simpa using s : ‖(d:ℂ)‖ ≤ exp U)
  obtain ⟨X,E,f,m',u,b⟩ := Casoratian.read_low k (size a m h x) (approximation a m e y v k')
  exact ⟨X,E,f,m'.trans l,u,b⟩

theorem compare (y : valid x m D j) (a : ∀ i, controlled (F i) D H)
    (e : ∀ i, IsIntegral ℤ (d*c i)) (p : 0 < d) (s : (d:ℝ) ≤ exp U)
    (v : (Fintype.card μ:ℝ) ≤ exp V) (h : ∀ g i, ‖included g (c i)‖ ≤ exp U)
    (b : 0 ≤ bill x V U H D) (φ : τ → G) (f : G) (z : ℂ) :
    let N := (combine F f z (included f ∘ c)).rank
    Cluster.score (bill x V U H D) N ≤ D+(j:ℝ) →
    ∃ g : G, ∀ (o : τ → ℕ) (K : τ → ℝ), (∀ i, 0 ≤ K i) →
      (∀ i, K i ≤ Cluster.accuracy m D j) →
      (∀ i, 0 < K i → admissible F (g * φ i) c x U (K i) (o i)) →
      ∑ i, ↑(N-o i)*K i ≤ Fintype.card τ * N * ((m:ℝ)⁻¹ * Cluster.accuracy m D j) := by
  intro N q
  have r : (view (cleared F c d) f z).rank = N := by
    rw [read_clear,scale_eq (by exact_mod_cast p.ne' : (d:ℂ) ≠ 0)]
  have u : Cluster.charge x (V+(U+U+H)) D ≤ bill x V U H D := by
    unfold bill heightCost Cluster.charge
    linarith
  obtain ⟨g,w⟩ := y _ _ _ φ f z (clear_bound a e v s h) u b (r.symm ▸ q)
  refine ⟨g,fun o K kj ck t => ?_⟩
  let o' (i) := if 0 < K i then o i else Fintype.card κ
  have z' : test (cleared F c d) φ g x (bill x V U H D) o' K := by
    intro i
    dsimp only [o']
    split_ifs with hi
    · exact paid a v s (h _) (kj i) (t i hi)
    refine ⟨_,0,(add_zero _).symm,Matrix.rank_le_card_width _,?_,fun _ _ => ?_⟩
    · have j' := (clear_bound a e v s h).local_bound (g*φ i)
        (show ‖(x:ℂ)‖ ≤ exp |x| by
          rw [Complex.norm_real,Real.norm_eq_abs]
          linarith [Real.add_one_le_exp |x|])
      exact fun i j => (j' i j).trans (Real.exp_le_exp.mpr u)
    simp only [Matrix.zero_apply,norm_zero]
    exact (Real.exp_pos _).le
  have a' := w o' K kj ck z'
  rw [r] at a'
  refine le_trans (le_of_eq ?_) a'
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [o']
  split_ifs with hi
  · rfl
  rw [le_antisymm (not_lt.mp hi) (kj i),mul_zero,mul_zero]
end Kummer.OrbitDisk
end FeedbackProof
end
