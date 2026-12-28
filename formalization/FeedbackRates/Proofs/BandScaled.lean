module

public import FeedbackRates.Proofs.BandTranslation
public import FeedbackRates.Proofs.BandLinear

/-!
# Comparison of probes of exponential size with a prescribed phase at every degree scale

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

variable [DecidableEq ι] {q : Shape ι} {Δ : Type} [Fintype Δ]

variable [Fintype τ] {I J : τ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]

theorem scaled_translation {h : ι → ℕ} [H.FiniteIndex] (c : realizes H n r h)
    {Z : (i : τ) → Probe (Fin d → Grid n) (I i) (J i)}
    (p : 0 < n) (pm : 0 < m) (e : marked n t r) (b : height t C) (u : LinearIndependent ℚ t)
    (y : q.quad t = 0) (l : ∀ i, (Z i).bounded (B*d)) (v : 0 ≤ B)
    (a : suitable (lock H n r) (Fintype.card τ) (4*n) m d B C δ) :
    ∃ g : G, g ∈ H ∧ sends n r h g ∧ ∀ i, bounds q t r (terms δ d) m h g (Z i) := by
  let : NeZero n := ⟨p.ne'⟩
  have := (lock_index H e).1
  obtain ⟨K,σ,w,j,t',f⟩ := a
  obtain ⟨s,o⟩ := packet c
  obtain ⟨i,m'⟩ := width_fits d
  obtain ⟨g,hg,x⟩ := series s p (by positivity : 0 < 4*n) pm i
    ((Fintype.card_fin d).le.trans m') e b (fun _ => grid_balanced q n)
    l (K:=K) w (by positivity) j t' f
  obtain ⟨y',v'⟩ := o g hg
  refine ⟨g,y',v',fun i => ?_⟩
  have h := x i
  rw [factor y u e v'] at h
  exact h

theorem fixed_budget [H.FiniteIndex] (q : Shape ι) (u : LinearIndependent ℚ t)
    (v : ∀ i, rationalExp (t i)) (y : q.quad t = 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ n m M : ℕ, 0 < n → 0 < m → ∀ B : ℝ, 0 ≤ B →
      ∀ δ : ℝ, 0 < δ → ∃ r : ι → A, marked n t r ∧
        ∀ᶠ d : ℕ in atTop, (terms δ d:ℝ) ≤ 2*δ*d ∧
          ∀ {I J : Fin M → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)],
          ∀ Z : (i : Fin M) → Probe (Fin d → Grid n) (I i) (J i),
          (∀ i, (Z i).bounded (B*d)) →
          ∀ h : ι → ℕ, ∃ g : G, g ∈ H ∧ sends n r (fun i => D*h i) g ∧
            ∀ i, bounds q t r (terms δ d) m (fun i => D*h i) g (Z i) := by
  obtain ⟨D,p,s⟩ := stable v u H
  obtain ⟨C,b⟩ := exists_height v
  refine ⟨D,p,fun n m M i j B w δ o => ?_⟩
  obtain ⟨r,e⟩ := marking i v
  refine ⟨r,e,?_⟩
  filter_upwards [within o,eventually_suitable (lock H n r) M (4*n) m j w b.1 o] with d k a
  refine ⟨k,?_⟩
  intro I J _ _ Z l h
  exact scaled_translation (s i e h) i j e b u y l w (by rwa [Fintype.card_fin])

end Band

end Kummer
end FeedbackProof
end
