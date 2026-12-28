module

public import FeedbackRates.Proofs.TorusZeros

/-!
# Full rank of jets in any transverse direction on a rational exponential grid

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

open LogMatrix
variable {H B : ℝ}

abbrev Index (N : ℕ) := Fin 2 → Fin N

theorem card_index (N : ℕ) : Fintype.card (Index N) = N^2 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

def index (i : Index D) : Power := Finsupp.equivFunOnFinite.symm fun a => (i a).val

theorem index_inj : Function.Injective (index (D:=D)) := by
  intro i j e
  ext k
  exact DFunLike.congr_fun e k

def poly (c : Index D → ℝ) : Ring2 := ∑ i, monomial (index i) (c i)

theorem poly_box (c : Index D → ℝ) : poly c ∈ Box D := by
  apply Submodule.sum_mem
  intro i _
  rw [mem_restrictDegree]
  intro a h j
  have e := mem_support_iff.mp h
  rw [coeff_monomial] at e
  split at e
  · rename_i k
    rw [← k]
    exact (i j).isLt.le
  contradiction

theorem poly_coeff (c : Index D → ℝ) (i : Index D) :
    (poly c).coeff (index i) = c i := by
  simp [poly,coeff_monomial,index_inj.eq_iff]

theorem poly_ne {c : Index D → ℝ} (n : c ≠ 0) : poly c ≠ 0 := by
  intro h
  apply n
  ext i
  rw [← poly_coeff c i,h]
  rfl

def frequency (α : ℝ) : Index D → ℝ := form ![1,α]

theorem freq_index (α : ℝ) (i : Index D) :
    frequency α i = (i 0:ℝ) + α*(i 1:ℝ) := by
  rw [frequency,form,Fin.sum_univ_two]
  simp [mul_comm]

def mixed (c : Index D → ℝ) (α β : ℝ) (k : ℕ) (x : ℝ) :=
  ∑ i, c i * frequency β i ^ k * exp (frequency α i * x)

theorem poly_order (c : Index D → ℝ) (α β x : ℝ) (k : ℕ) :
    order ![1,β] (node α x) k (poly c) = mixed c α β k x := by
  rw [poly,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [order_single,point_value,freq_index,freq_index]
  change c i * (1 * (i 0:ℝ) + β*(i 1:ℝ)) ^ k *
    exp (((i 0:ℝ) + α*(i 1:ℝ))*x) = _
  rw [one_mul]

theorem rank (p : y ≠ 0) (s : Irrational (x/y)) (u : Irrational α)
    (β : ℝ) (d : 2*D < N^2) (l : 2*D*D < N^2*L) {c : Index D → ℝ} (e : c ≠ 0) :
    ∃ i j : Index N, ∃ k < L, mixed c α β k (form ![x,y] i+form ![x,y] j) ≠ 0 := by
  by_contra! q
  have np : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at d)
  have origin : ∃ i : Index N, form ![x,y] i = 0 :=
    ⟨fun _ => ⟨0,np⟩,by simp [form]⟩
  have v := zeros (w:=![1,β]) (L:=L) (distinct (logs_indep p s) N) origin
    u one_ne_zero (poly_box _) (poly_ne e)
    (fun i j k h => (poly_order _ _ _ _ _).trans (q i j k h)) (by rwa [card_index])
  rw [card_index] at v
  exact l.not_ge v

end Torus
end FeedbackProof
end
