module

public import FeedbackRates.Proofs.WeylTable

/-!
# Uniform separation on boxes of prescribed Kummer translations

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

namespace Clock
open Matrix Estimate Window Window.Fourier
variable {B K Y R δ σ ρ : ℝ} {u v : ℂ}

namespace Weyl
variable {a b s : A} {g : G} {c : Fin n} {h : ι → Fin n}

variable {H J : ι → ℕ} {L : ℕ} {q : Shape ι}

variable {U : Subgroup G}

def dilate (D : ℕ) (J : ι → ℕ) : ι → ℕ := fun i => D * J i

def samples (ι : Type) (n D : ℕ) (δ : ℝ) := {J : ι → ℕ | box (⌊δ*n⌋₊/D) J}

theorem allowed (j : J ∈ samples ι n D δ) (h : 0 < D) (l : 0 < δ) :
    short δ n (dilate D J) := by
  intro i
  have b := Nat.le_div_iff_mul_le h |>.mp (j i)
  rw [dilate,mul_comm]
  exact (Nat.le_floor_iff (α:=ℝ) (by positivity)).mp b

theorem equal_dilate (p : 0 < D) : dilate D J = dilate D H ↔ J = H := by
  refine ⟨fun e => funext fun i => ?_,fun e => congrArg (dilate D) e⟩
  exact Nat.eq_of_mul_eq_mul_left p (congrFun e i)

def table (q : Shape ι) (n D : ℕ) (z : A) (r : ι → A) (J : ι → ℕ) :=
  target q n z r (dilate D J)

def grid_test (q : Shape ι) (t : ι → ℝ) (n m D : ℕ) (z : A) (r : ι → A)
    (U : Subgroup G) (δ σ : ℝ) :=
  funded q n z r ∧ ∀ J ∈ samples ι n D δ,
    n ≤ (table q n D z r J).rank + allowance n m ∧
    controlled (table q n D z r J) (16*log n) ∧
    ∃ g : G, g ∈ U ∧ sends n r (dilate D J) g ∧
      ∀ I ∈ samples ι n D δ,
        signature (conjugate (table q n D z r I) g) m σ (q.quad t = 0 ∧ J = I)

theorem other (q : Shape ι) (D : ℕ) (e : D ≤ ⌊δ*n⌋₊) (h : 0 < D) (J : ι → ℕ) :
    ∃ I ∈ samples ι n D δ, I ≠ J := by
  by_cases a : (fun _ : ι => 0) = J
  · refine ⟨fun _ => 1,fun _ => (Nat.le_div_iff_mul_le h).mpr (by simpa),?_⟩
    rw [← a]
    exact fun b => Nat.one_ne_zero (congrFun b q.a)
  exact ⟨fun _ => 0,fun _ => Nat.zero_le _,a⟩

theorem build (q : Shape ι) (p : 0 < n) (h : 0 < D) (b : 0 < δ) (e : δ ≤ 1)
    (x : D ≤ ⌊δ*n⌋₊) (a : (z:ℂ) = primitive n) (l : marked n t r) (f : funded q n z r)
    (y : ∀ i, realizes U n r (dilate D i)) (u : separates q t n m δ σ) :
    grid_test q t n m D z r U δ σ := by
  refine ⟨f,fun J j => ?_⟩
  obtain ⟨I,i,v⟩ := other q D x h J
  obtain ⟨g,_,b₀,c⟩ := y I
  have d := u a l (g:=g) (H:=dilate D I) ⟨b₀,c⟩ (allowed i h b) _ (allowed j h b)
  have k := d.hard fun w => v ((equal_dilate h).mp w.2)
  obtain ⟨g',s,t',l'⟩ := y J
  refine ⟨k,f.control p (short.le e (allowed j h b)),g',s,⟨t',l'⟩,fun L t => ?_⟩
  have d := u a l (g:=g') (H:=dilate D J) ⟨t',l'⟩ (allowed j h b) _ (allowed t h b)
  rwa [equal_dilate h] at d

end Weyl

end Clock

end Kummer
end FeedbackProof
end
