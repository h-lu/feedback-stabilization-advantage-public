module

public import FeedbackRates.Proofs.RotorSum

/-!
# Algebraic matrix and its expressions in different embeddings

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer.Clock.Rotor
open Matrix Estimate Window Window.Fourier Sieve
open Real (exp log)
open Polynomial LogMatrix
open scoped BigOperators
variable {ι κ : Type} {N n k m L b p d a : ℕ} {B K Y R δ σ ρ ε E : ℝ}
variable {z : A} {r : ι → A} {t : ι → ℝ} {g : G} {c : Fin N}

variable [Fintype κ] {w : Four A} {x : Four ℝ} {P : κ → Four ℤ[X]}
variable {F : Four (Layout N n b d)}

def atom (N n : ℕ) (z w : A) (f : ℤ[X]) : Matrix (Fin N) (Fin N) A :=
  Matrix.of fun i j => aeval (((i.val:A)-j.val)/n) f * cyclic N z w i j

def probe4 (N n : ℕ) (z : A) (w : Four A) (P : κ → Four ℤ[X]) : Array4 N A :=
  Matrix.of fun i j => ∑ l, ∏ s, atom N n z (w s) (P l s) (i s) (j s)

def tracked (F : Four (Layout N n b d)) (x : Four ℝ) (z : A) (w : Four A) (g : G) :=
  ∀ s i j, conjugate (cyclic N z (w s)) g i j = (F s).entry (x s) i j

theorem atom_at (N n : ℕ) (z w : A) (f : ℤ[X]) (g : G) (i j : Fin N) :
    included g (atom N n z w f i j) =
      (lift f).eval (raw n i j) * conjugate (cyclic N z w) g i j := by
  simp only [atom,of_apply,map_mul,included_aeval,map_div₀,map_sub,map_natCast,
    conjugate,Matrix.map_apply,raw,arg]

theorem start (h : tracked F x z w g) (P : κ → Four ℤ[X]) :
    conjugate (probe4 N n z w P) g = stage F x P ∅ := by
  ext i j
  rw [conjugate,Matrix.map_apply,probe4,Matrix.of_apply,map_sum,stage,Matrix.of_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_prod,piece]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [atom_at,h]
  simp [columnFactor,Layout.term]

def expands (P : κ → Four ℤ[X]) (b p : ℕ) :=
  ∀ y : Four ℂ, test b p y = ∑ l, ∏ s, (lift (P l s)).eval (y s)

theorem finish (h : tracked F x z w g) (u : expands P b p) (i j : Sites N) :
    stage F x P Finset.univ i j = test b p (lifted x (fun s => (F s).offset (i s) (j s))) *
      ∏ s, conjugate (cyclic N z (w s)) g (i s) (j s) := by
  rw [stage,Matrix.of_apply,u,Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [piece,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [h]
  simp [columnFactor,Layout.term,Layout.sample,center,lifted,normalized]

theorem straight_at (pn : 0 < n) (v : N = n*b) (a : (z:ℂ) = primitive N)
    (u : marked b x w) :
    tracked (fun _ => straight N n b) x z w 1 := by
  intro s i j
  rw [cyclic_map,inc_apply,inc_apply]
  have w' := (longer pn v u s).2
  simp only [AlgEquiv.one_apply,a,w',Layout.entry,straight,id_eq,carrier,Sieve.scale]

theorem rotated {l : Four (Fin b)} (pn : 0 < n) (pb : 0 < b) (o : 0 < N)
    (v : N = n*b) (a : (z:ℂ) = primitive N) (u : marked b x w)
    (f : faces N z g c) (j : tag w g l) (e : g z ^ d = z ^ d) (pd : 0 < d)
    (r : b = m*d) (ep : p ∣ m) (h : ¬ (p:ℤ) ∣ (l 0).val) :
    ∃ F : Four (Layout N n b d), tracked F x z w g ∧
      ∀ i j, ¬ (p:ℤ) ∣ (F 0).offset i j := by
  have c' := orientation (m:=n*m) o pd (by rw [v,r,Nat.mul_assoc]) a f e
  have z' := labeling pn v o a f j
  have T (s : Fin 4) : ∃ F : Layout N n b d, F.row = (fun i => c*i) ∧
      F.col = (fun j => c*j + move pn v l s) ∧
      (s = 0 → ∀ i j, ¬ (p:ℤ) ∣ F.offset i j) := by
    obtain ⟨F,k,y,h'⟩ := layout_exists v r pn pb c' z'.2.1
      (h:=move pn v l s) (l:=l s) rfl ep
    exact ⟨F,k,y,fun d => h' (d.symm ▸ h)⟩
  choose F K Y H using T
  refine ⟨F,fun s i j => ?_,H _ rfl⟩
  rw [z'.transport o (longer pn v u) s,Matrix.submatrix_apply,Layout.entry,K,Y]
  rfl

end Kummer.Clock.Rotor
end FeedbackProof
end
