module

public import FeedbackRates.Proofs.FiberComparison
public import FeedbackRates.Proofs.SieveLabels
public import FeedbackRates.Proofs.HilbertTransport

/-!
# Translating an entire radical fiber in one cyclotomic class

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
variable {r : ι → A} {t : ι → ℝ} {h l : ι → Fin n}

theorem Most.transport {P : μ → Prop} (e : Equiv.Perm μ) (h : Most δ (fun i => P (e i))) :
    Most δ P := by
  obtain ⟨S,b,v⟩ := h
  refine ⟨S.map e.toEmbedding,by rwa [Finset.card_map],?_⟩
  intro i
  obtain ⟨i,rfl⟩ := e.surjective i
  intro w
  exact v i (fun y => w (Finset.mem_map.mpr ⟨i,y,rfl⟩))

structure Batch (n : ℕ) (r : ι → A) (s : (ι → Fin n) → G) : Prop where
  closed : ∀ h, cycl n (s h)
  read : ∀ g : G, ∃ e : Equiv.Perm (ι → Fin n), ∀ h, Sieve.tag r (g*s h) (e h)

theorem separate (u : marked n t r) (p : 0 < n) (d : D.Coprime n)
    {s : (ι → Fin n) → G} (w : ∀ h i, (s h (r i):ℂ) =
      primitive n ^ (D * (h i).val) * (r i:ℂ))
    {v : ι → Fin n} (a : Sieve.tag r (g*s h) v) (b : Sieve.tag r (g*s l) v) :
    h = l := by
  funext i
  have q : (r i:ℂ) ≠ 0 := fun e => (u i).1.1 (Subtype.ext e)
  have j : s h (r i) = s l (r i) := (included g).injective ((a i).trans (b i).symm)
  apply Fin.ext
  apply ((is_primitive p).pow_of_coprime D d).pow_inj (h i).isLt (l i).isLt
  rw [← pow_mul,← pow_mul]
  apply mul_right_cancel₀ q
  rw [← w,← w,j]

variable [Fintype ι]

theorem batch (a : ∀ i, rationalExp (t i)) (k : LinearIndependent ℚ t) :
    ∃ D : ℕ, 0 < D ∧ ∀ {n : ℕ}, 0 < n → D.Coprime n → ∀ {r : ι → A},
      marked n t r → ∃ s, Batch n r s := by
  classical
  obtain ⟨D,b,c⟩ := Kummer.stable a k ⊤
  refine ⟨D,b,?_⟩
  intro n p d r u
  choose s _ l w using fun h : ι → Fin n => c p u (fun i => (h i).val)
  refine ⟨s,l,fun g => ?_⟩
  choose e v using fun h => Sieve.pick p u (g*s h)
  have i : Function.Injective e := by
    intro h l y
    exact separate u p d w (v h) (y.symm ▸ v l)
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp i),v⟩

end Transfer
end Kummer
end FeedbackProof
end
