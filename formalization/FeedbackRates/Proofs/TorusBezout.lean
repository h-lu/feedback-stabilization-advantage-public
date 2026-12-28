module

public import FeedbackRates.Proofs.TorusInterpolation

/-!
# Counting directional zeros of two relatively prime polynomials

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus
open Real (exp log)
open MvPolynomial Module
variable {ι κ : Type} {n m r N L D : ℕ}

variable {p q g : Ring2} {s t : Fin 2 → ℝ} {x y α β : ℝ}

variable {w : Fin 2 → ℝ} {a : ι → Fin 2 → ℝ}

theorem surj_box (f : Ring2 →ₗ[ℝ] (κ → ℝ)) [Fintype κ] (h : Function.Surjective f)
    (d : Fin 2 → ℕ) :
    ∃ b : Fin 2 → ℕ, LinearMap.range (f.comp (Rect (d+(d+b))).subtype) = ⊤ := by
  classical
  choose p l using fun i : κ => h (Pi.single i 1)
  let b (j) := Finset.univ.sup (fun i => degreeOf j (p i))
  refine ⟨b,LinearMap.range_eq_top.mpr fun z => ?_⟩
  have m (i) : p i ∈ Rect (d+(d+b)) := by
    apply rectangle.mpr
    intro j
    have s : degreeOf j (p i) ≤ b j := Finset.le_sup (f := fun i => degreeOf j (p i))
      (Finset.mem_univ _)
    simp only [Pi.add_apply]
    omega
  refine ⟨⟨∑ i, z i • p i,Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (m i)⟩,?_⟩
  change f (∑ i, z i • p i) = z
  rw [map_sum]
  ext i
  simp [Finset.sum_apply,l,Pi.single_apply]

def jetmap (w : Fin 2 → ℝ) (a : ι → Fin 2 → ℝ) (L : ℕ) :
    Ring2 →ₗ[ℝ] (ι × Fin L → ℝ) :=
  LinearMap.pi (fun t => order w (a t.1) t.2.val)

variable [Fintype ι]

theorem onto (c : w 0 ≠ 0) (e : ∀ i, a i 0 ≠ 0)
    (inj : Function.Injective fun i => a i 0) (L : ℕ) :
    Function.Surjective (jetmap w a L) := by
  intro f
  obtain ⟨p,h⟩ := interpolate c e inj L fun i l => if u : l < L then f (i,⟨l,u⟩) else 0
  refine ⟨p,funext fun ⟨i,j⟩ => ?_⟩
  exact (h i j.val j.isLt).trans (dite_eq_left j.isLt)

theorem intersection (c : w 0 ≠ 0) (e : ∀ i, a i 0 ≠ 0)
    (inj : Function.Injective fun i => a i 0) (E : q ∈ Rect (limits p))
    (n : p ≠ 0) (k : IsRelPrime p q)
    (P : ∀ i, van w (a i) L p) (Q : ∀ i, van w (a i) L q) :
    Fintype.card ι * L ≤ 2 * degreeOf 0 p * degreeOf 1 p := by
  obtain ⟨d,m⟩ := surj_box _ (onto c e inj L) (limits p)
  have h := codim _ _ E n k (jetmap w a L)
    (fun u v => funext fun ⟨i,j⟩ => ((P i).times u).add ((Q i).times v) _ j.isLt) d
  rwa [m,finrank_top,finrank_pi,Fintype.card_prod,Fintype.card_fin] at h

end Torus
end FeedbackProof
end
