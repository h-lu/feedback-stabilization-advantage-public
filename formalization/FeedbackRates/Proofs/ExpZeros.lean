module

public import FeedbackRates.Proofs.Model
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Independence of exponentials on real nodes counted with multiplicity

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
open Real (exp log)
variable {ι κ : Type} {n m r N L D : ℕ} {x y a b H B : ℝ}

noncomputable def jet (I : Finset ι) (t c : ι → ℝ) (l : ℕ) (x : ℝ) :=
  ∑ i ∈ I, c i * t i ^ l * exp (t i * x)

def kill (t c : ι → ℝ) (i : ι) (j : ι) := c j * (t j - t i)

variable {I : Finset ι} {t c : ι → ℝ} {i : ι} {S T : Finset ℝ}

theorem jet_deriv (I : Finset ι) (t c : ι → ℝ) (l : ℕ) (x : ℝ) :
    HasDerivAt (jet I t c l) (jet I t c (l+1) x) x := by
  apply HasDerivAt.fun_sum
  intro j _
  convert (((hasDerivAt_id' x).const_mul (t j)).exp.const_mul (c j * t j ^ l)) using 1
  rw [pow_succ]
  ring

theorem jet_kill [DecidableEq ι] (hi : i ∈ I) (t c : ι → ℝ) (l : ℕ) (x : ℝ) :
    jet (I.erase i) t (kill t c i) l x = jet I t c (l+1) x - t i * jet I t c l x := by
  unfold jet
  rw [Finset.sum_erase_eq_sub hi,Finset.mul_sum,← Finset.sum_sub_distrib]
  simp only [kill,sub_self,mul_zero,zero_mul,sub_zero]
  exact Finset.sum_congr rfl fun j _ => by rw [pow_succ];ring

theorem between [DecidableEq ι] (hi : i ∈ I)
    (h : x < y) (e : jet I t c 0 x = 0) (f : jet I t c 0 y = 0) :
    ∃ z ∈ Ioo x y, jet (I.erase i) t (kill t c i) 0 z = 0 := by
  have d (s : ℝ) : HasDerivAt (fun u => jet I t c 0 u * exp (-t i * u))
      (jet (I.erase i) t (kill t c i) 0 s * exp (-t i * s)) s := by
    convert (jet_deriv I t c 0 s).mul ((hasDerivAt_id' s).const_mul (-t i)).exp using 1
    rw [jet_kill hi]
    ring
  obtain ⟨z,k,m⟩ := exists_hasDerivAt_eq_zero h
    (continuous_iff_continuousAt.mpr (fun u => (d u).continuousAt)).continuousOn
    (by simp only [e,f,zero_mul]) (fun u _ => d u)
  exact ⟨z,k,(mul_eq_zero.mp m).resolve_right (Real.exp_pos _).ne'⟩

theorem interleave [DecidableEq ι] (hi : i ∈ I) (h : ∀ x ∈ T, jet I t c 0 x = 0) :
    ∃ U : Finset ℝ, Disjoint U T ∧ T.card ≤ U.card+1 ∧
      ∀ z ∈ U, jet (I.erase i) t (kill t c i) 0 z = 0 := by
  classical
  let E := (T ×ˢ T).filter (fun z => z.1 < z.2)
  have ex (p : ↥E) : ∃ z ∈ Ioo p.val.1 p.val.2, jet (I.erase i) t (kill t c i) 0 z = 0 := by
    obtain ⟨g,k⟩ := Finset.mem_filter.mp p.property
    exact between hi k (h _ (Finset.mem_product.mp g).1) (h _ (Finset.mem_product.mp g).2)
  choose w hw ok using ex
  let V := Finset.univ.image w
  refine ⟨V \ T,Finset.sdiff_disjoint,Finset.card_le_sdiff_of_interleaved ?_,?_⟩
  · intro x hx y hy hxy _
    let p : ↥E := ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩⟩
    exact ⟨w p,Finset.mem_image_of_mem w (Finset.mem_univ p),hw p⟩
  intro z hz
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hz).1
  exact ok p


/-- At most one zero is lost after eliminating a frequency.
    The nodes of S carry n extra vanishing derivatives besides the value. -/
theorem unique (ht : Function.Injective t) (h : S ⊆ T)
    (e : ∀ x ∈ T, jet I t c 0 x = 0)
    (f : ∀ x ∈ S, ∀ l ≤ n, jet I t c l x = 0)
    (a : I.card ≤ n * S.card + T.card) :
    ∀ i ∈ I, c i = 0 := by
  classical
  induction I using Finset.strongInductionOn generalizing c n S T with
  | _ I ih =>
    intro i hi
    have ce := Finset.card_erase_add_one hi
    obtain ⟨U,du,cu,ru⟩ := interleave hi e
    have aux : ∀ j ∈ I.erase i, kill t c i j = 0 := by
      cases n with
      | zero =>
        apply ih _ (Finset.erase_ssubset hi) (n := 0) (Finset.empty_subset U) ru
        · simp
        simp only [zero_mul,zero_add] at a ⊢
        omega
      | succ k =>
        have s (x) (hx : x ∈ S) (l) (hl : l ≤ k) :
            jet (I.erase i) t (kill t c i) l x = 0 := by
          rw [jet_kill hi,f x hx _ (by omega),f x hx _ (by omega),mul_zero,sub_zero]
        apply ih _ (Finset.erase_ssubset hi) (n := k) (Finset.subset_union_right (s₁ := U)) _ s
        · rw [Finset.card_union_of_disjoint (Disjoint.mono_right h du)]
          rw [Nat.succ_mul] at a
          omega
        intro x hx
        exact (Finset.mem_union.mp hx).elim (ru x) fun g => s x g 0 (Nat.zero_le _)
    have aux' (j) (hj : j ∈ I) (g : j ≠ i) : c j = 0 :=
      (mul_eq_zero.mp (aux j (Finset.mem_erase.mpr ⟨g,hj⟩))).resolve_right (sub_ne_zero.mpr (ht.ne g))
    have nT : T.Nonempty := by
      by_contra! w
      have u : S = ∅ := Finset.subset_empty.mp (w ▸ h)
      simp only [w,u,Finset.card_empty,mul_zero] at a
      omega
    obtain ⟨x,hx⟩ := nT
    have b := e x hx
    rw [jet,Finset.sum_eq_single_of_mem i hi (fun j hj k => by rw [aux' j hj k,zero_mul,zero_mul]),
      pow_zero,mul_one] at b
    exact (mul_eq_zero.mp b).resolve_right (Real.exp_pos _).ne'

theorem jets_independent [Fintype ι] [Fintype κ] {u : κ → ℝ} (ht : Function.Injective t)
    (hu : Function.Injective u) (hn : Fintype.card ι ≤ (n+1)*Fintype.card κ)
    (e : ∀ x, ∀ l ≤ n, jet Finset.univ t c l (u x) = 0) : c = 0 := by
  classical
  let S := Finset.univ.image u
  have v : S.card = Fintype.card κ := Finset.card_image_of_injective _ hu
  have f (x) (hx : x ∈ S) : ∀ l ≤ n, jet Finset.univ t c l x = 0 := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact e j
  rw [Nat.succ_mul,← v] at hn
  funext i
  exact unique ht (Finset.Subset.refl S) (fun x h => f x h 0 (Nat.zero_le _)) f hn i
    (Finset.mem_univ i)

end LogMatrix
end FeedbackProof
end
