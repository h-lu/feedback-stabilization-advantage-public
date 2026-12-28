module

public import FeedbackRates.Proofs.PowerRelation
public import FeedbackRates.Proofs.KnotExact

/-!
# An exact integer search for each mechanical interpolation cell

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Endpoint
open Real (log exp)
open Mech Eff Computable
variable {X : Type} [Primcodable X] {D : X → Prop}

def A (x : SeriesInput) := rat x.1
def B (x : SeriesInput) := rat x.2.1
def R (x : SeriesInput) := rat x.2.2.1
def S (x : SeriesInput) := rat x.2.2.2

@[fun_prop] theorem ca : Computable A := by unfold A; fun_prop
@[fun_prop] theorem cb : Computable B := by unfold B; fun_prop
@[fun_prop] theorem cr : Computable R := by unfold R; fun_prop
@[fun_prop] theorem cs : Computable S := by unfold S; fun_prop

abbrev freq (x : SeriesInput) := nu (A x) (B x)

theorem data {x : SeriesInput} (hx : seriesPromise x) :
    seriesData (A x) (B x) (R x) (S x) := hx

theorem frequency : decides seriesPromise (fun x => Irrational (freq x)) := by
  refine (decides.of_comp (D := seriesPromise) (LogTest.crelated (qDiv (const 1) cb) ca)).not.iff ?_
  intro x hx
  have h := data hx
  have p : 1 < (1:ℚ)/B x := by exact_mod_cast (one_lt_div h.pb).mpr h.b1
  rw [LogTest.related_iff p (by exact_mod_cast h.a1),not_not,Rat.cast_div,Rat.cast_one]
  rfl

def ready (x : SeriesInput) := 1 < A x ∧ 0 < B x ∧ B x < 1

def cellTest (x : SeriesInput × ℕ) (n : ℕ) :=
  ¬ready x.1 ∨ (A x.1)^n ≤ ((B x.1)^x.2)⁻¹ ∧ ((B x.1)^x.2)⁻¹ < (A x.1)^(n+1)

theorem exists_cell (x : SeriesInput × ℕ) : ∃ n, cellTest x n := by
  by_cases h : ready x.1
  · have b : seriesData (A x.1) (B x.1) 1 (1/2) := by
      have p : 1 < (A x.1:ℝ) := by exact_mod_cast h.1
      exact ⟨p,by exact_mod_cast h.2.1,by exact_mod_cast h.2.2,by norm_num,by norm_num,p.ne,
        by rw [Real.one_rpow]; norm_num⟩
    refine ⟨⌊(x.2:ℝ) * freq x.1⌋₊,Or.inr ?_⟩
    exact_mod_cast b.window x.2
  exact ⟨0,Or.inl h⟩

noncomputable def index (x : SeriesInput) (j : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_cell (x,j))

theorem cindex : Computable₂ index := by
  classical
  apply Computable.find (P := cellTest) _ exists_cell
  unfold cellTest ready
  apply Eff.or
  · apply ComputablePred.not
    apply Eff.and
    · fun_prop
    apply Eff.and <;> fun_prop
  have i := ca.comp (fst.comp (fst (α := SeriesInput × ℕ) (β := ℕ)))
  have j := qInv (qPow (cb.comp (fst.comp (fst (α := SeriesInput × ℕ) (β := ℕ)))) (snd.comp fst))
  exact Eff.and (qLe (qPow i snd) j) (qLt j (qPow i (Computable.succ.comp snd)))

theorem index_eq {x : SeriesInput} (hx : seriesPromise x) (j : ℕ) :
    ⌊(j:ℝ) * freq x⌋₊ = index x j := by
  classical
  have h := data hx
  have u : ready x :=
    ⟨by exact_mod_cast h.a1,by exact_mod_cast h.pb,by exact_mod_cast h.b1⟩
  have t : cellTest (x,j) (index x j) := Nat.find_spec (exists_cell (x,j))
  have w : (A x:ℝ)^index x j ≤ ((B x:ℝ)^j)⁻¹ ∧
      ((B x:ℝ)^j)⁻¹ < (A x:ℝ)^(index x j+1) := by
    exact_mod_cast t.resolve_left (not_not.mpr u)
  have l := h.window j
  apply le_antisymm
  · by_contra! g
    exact w.2.not_ge ((pow_le_pow_right₀ h.a1.le (Nat.succ_le_of_lt g)).trans l.1)
  by_contra! g
  exact l.2.not_ge ((pow_le_pow_right₀ h.a1.le (Nat.succ_le_of_lt g)).trans w.1)

def part (x : SeriesInput) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n, Mech.entry (A x) (B x) (R x) (S x) j (index x (j+1))

@[fun_prop] theorem cP {f g : X → ℚ} {n : X → ℕ}
    (hf : Computable f) (hg : Computable g) (hn : Computable n) :
    Computable fun x => P (f x) (g x) (n x) := by
  unfold P
  apply choose <;> fun_prop

@[fun_prop] theorem cpart {f : X → SeriesInput} {n : X → ℕ}
    (hf : Computable f) (hn : Computable n) : Computable fun x => part (f x) (n x) := by
  apply sumQ hn
  have cc : Computable (fun z : X × ℕ => index (f z.1) (z.2+1)) :=
    cindex.comp (hf.comp fst) (by fun_prop)
  unfold Mech.entry
  fun_prop

theorem part_eq {x : SeriesInput} (hx : seriesPromise x) (n : ℕ) :
    (part x n : ℝ) = ∑ j ∈ Finset.range n, summand (A x) (B x) (R x) (S x) j := by
  rw [part,Rat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ => cast_entry _ _ _ _ _ _ (index_eq hx _)

end Endpoint
end FeedbackProof
end
