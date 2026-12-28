module

public import FeedbackRates.Proofs.ScalePower
public import FeedbackRates.Proofs.PatchOrder

/-!
# Converting a scale-dependent lower bound into a weighted identity

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Patch
open Real (exp log)
variable {ι : Type} [Fintype ι] {n K T R : ℕ} {H B U : ℝ} {c : ι → ℝ}

variable {w : ι → Cell} {t : Fin 4 → ℝ}

open Polynomial
variable {p : ι → ℤ[X]} {α M σ D : ℝ} {j : ℕ}

open Spectrum
variable {L : ℕ} {A : ℝ}

def controlled (α : ℝ) (j : ℕ) (H B : ℝ) : Prop :=
  ∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ j → bounded P (exp H) → exp (-B) ≤ |aeval α P|

theorem controlled.weight (g : controlled α j (H+(H+2*(T*B))+U) D) (f : cost B t)
    (b : ∀ i, box T (w i)) (num : (Fintype.card ι:ℝ) ≤ exp H)
    (z : ∀ i, Zval (c i)) (l : ∀ i, |c i| ≤ exp H)
    (d : ∀ i, (p i).natDegree ≤ j) (a : ∀ i, bounded (p i) (exp U))
    (v : ∀ i, |aeval α (p i)| ≤ exp U) (s : 0 ≤ σ)
    (r : 2*H+U+(1+exp σ)*(T*B)+D < σ*K)
    (h : ∀ k < K, ∑ i, c i * aeval α (p i) * coordinate t (w i)^k = 0) :
    ∀ x : ℝ, weighted w c t p x = 0 := by
  obtain ⟨δ,dp,du,A,al,e⟩ := f.coefficients b z l
  have m : |weighted w c t p α| ≤ exp (2*H + U + exp σ * (T*B) - σ*K) :=
    short_sum h num (fun i => by
      rw [abs_mul]
      exact mul_le_mul (l i) (v i) (abs_nonneg _) (Real.exp_pos _).le)
      (fun i => f.size (b i)) s
  have y := mul_le_mul du m (abs_nonneg _) (Real.exp_pos _).le
  rw [← abs_of_pos dp,← abs_mul,← e,← Real.exp_add] at y
  have w : action p A = 0 := by
    by_contra k
    have u := (g _ k (action.degree A d) (action.control a al num)).trans y
    rw [Real.exp_le_exp] at u
    linarith
  intro x
  have i := e p x
  rw [w,map_zero] at i
  exact (mul_eq_zero.mp i.symm).resolve_left dp.ne'

theorem controlled.shifted (u : t 0 ≠ 0) (y : cone t)
    (f : cost B t) (b : ∀ i, box T (w i)) (num : (Fintype.card ι:ℝ) ≤ exp H)
    (r : relation w L H c) (s : 0 ≤ σ)
    (g : controlled (t 1/t 0) R (H+(H+2*(T*B))+U) D)
    (h : ∀ j < R, length T R (t 1/t 0) ^ j ≤ exp U)
    (o : 2*H+U+(1+exp σ)*(T*B)+D < σ*K) (e : K+R ≤ L) :
    moments w (shift w c t) R := by
  intro j x z
  have m := ruler.limit b z (h j.val j.isLt)
  have p : moments w c (K+j.val) := by
    intro a d f
    let emb (x : Fin (K+j.val)) : Fin L := ⟨x.val,by omega⟩
    exact r.2.2.2 (emb a) (emb d) (emb f)
  have v := g.weight f b num r.2.1 r.2.2.1
    (p:=ruler w z.val j.val) (fun _ => (formPoly.degree _ _ _).trans j.isLt.le)
    (fun i => (m i).1) (fun i => (m i).2) s o
    (fun k hk => by simp only [ruler.at]; exact p.jet y u z.val hk) x.val
  refine Eq.trans ?_ v
  unfold weighted atExp
  apply Finset.sum_congr rfl
  intro i _
  simp only [shift,ruler.at]
  ring

end LogMatrix.Patch
end FeedbackProof
end
