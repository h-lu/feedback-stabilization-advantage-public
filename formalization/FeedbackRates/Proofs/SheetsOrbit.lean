module

public import FeedbackRates.Proofs.SheetsWeights

/-!
# Independent translation of the powers in one weighted sum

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

namespace Sheets
open LogMatrix.Patch
variable {ρ : Type} [Fintype ι] {b T U C L K : ℕ} {H B Y : ℝ}
variable {c : ι → ℤ} {w : ι → Cell} {t : Fin 4 → ℝ}

variable [Fintype ρ] {f : ρ → ℝ} {q : ρ → ℚ} {r : ρ → A}
variable {E : Fin 4 → ρ → ℕ} {v : ι → ρ → ℕ}
open Window.Fourier
variable {z : A}

def moves (r : ρ → A) (b : ℕ) : Prop :=
  ∃ z : A, IsPrimitiveRoot z b ∧ ∀ h : ρ → Fin b, ∃ g : G, ∀ j, g (r j) = z^(h j).val*r j

theorem independence (a : ∀ i, rationalExp (f i)) (e : LinearIndependent ℚ f) :
    ∃ D : ℕ, 0 < D ∧ ∀ {b : ℕ}, 0 < b → D.Coprime b →
      ∀ {r : ρ → A}, marked b f r → moves r b := by
  obtain ⟨D,p,v⟩ := Kummer.stable a e ⊤
  refine ⟨D,p,?_⟩
  intro b l u r y
  obtain ⟨z,j,_⟩ := primitive_lift l
  have w : IsPrimitiveRoot (Estimate.included 1 z) b := by
    change IsPrimitiveRoot (z:ℂ) b
    rw [j]
    exact Complex.isPrimitiveRoot_exp _ l.ne'
  refine ⟨z^D,(w.of_map_of_injective (Estimate.included 1).injective).pow_of_coprime _ u,
    fun h => ?_⟩
  obtain ⟨g,_,_,k⟩ := v l y fun i => (h i).val
  refine ⟨g,fun i => Subtype.ext ?_⟩
  rw [← pow_mul,IntermediateField.coe_mul,IntermediateField.coe_pow,j,k]

def label (b : ℕ) [NeZero b] (u : ρ → ℕ) : ρ → Fin b :=
  fun j => ⟨u j%b,Nat.mod_lt _ (NeZero.pos _)⟩

theorem translate [NeZero b] (l : z^b = 1) (h : ρ → Fin b) (g : G)
    (m : ∀ j, g (r j) = z^(h j).val*r j) (u : ρ → ℕ) :
    g (productAt r u) = char z (label b u) h * productAt r u := by
  rw [productAt,map_prod,char,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [map_pow,m j,mul_pow,pow_right_comm z]
  congr 2
  exact (Window.power_reduction l _).symm

def relation (v : ι → ρ → ℕ) (r : ρ → A) (c : ι → ℤ) : Prop :=
  ∑ i, c i * productAt r (v i) = 0

theorem orbit [NeZero b] (l : z^b = 1)
    (y : ∀ h : ρ → Fin b, ∃ g : G, ∀ j, g (r j) = z^(h j).val*r j)
    (f : relation v r c) (h : ρ → Fin b) :
    ∑ i, (c i * productAt r (v i)) * char z (label b (v i)) h = 0 := by
  obtain ⟨g,o⟩ := y h
  have e := congrArg g (show ∑ i, c i * productAt r (v i) = 0 from f)
  rw [map_sum,map_zero] at e
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) e
  rw [map_mul,map_intCast,translate l h g o]
  ring

end Sheets
end Kummer
end FeedbackProof
end
