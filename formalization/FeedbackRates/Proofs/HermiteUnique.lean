module

public import FeedbackRates.Proofs.HermiteInvert

/-!
# Counting real zeros with confluent rows and columns

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Hermite
open Real (exp log)
open Matrix
variable {ι κ : Type} {J K L N n m r i j k : ℕ} {x y s a b α β H B σ : ℝ}

variable {I : Finset (ι × ℕ)} {u : ι → ℝ} {c : ι × ℕ → ℝ} {S T : Finset ℝ}
variable {p : ι × ℕ}

theorem weave [DecidableEq ι] (h : lowers I) (t : topAt p I) (z : support I c)
    (e : ∀ x ∈ T, total I u c 0 x = 0) :
    ∃ U : Finset ℝ, Disjoint U T ∧ T.card ≤ U.card+1 ∧
      ∀ s ∈ U, total (I.erase p) u (step u c p) 0 s = 0 := by
  classical
  let E := (T ×ˢ T).filter (fun z => z.1 < z.2)
  have ex (q : ↥E) : ∃ s ∈ Ioo q.val.1 q.val.2,
      total (I.erase p) u (step u c p) 0 s = 0 := by
    obtain ⟨g,k⟩ := Finset.mem_filter.mp q.property
    exact extra_zero h t z k (e _ (Finset.mem_product.mp g).1) (e _ (Finset.mem_product.mp g).2)
  choose w hw ok using ex
  let V := Finset.univ.image w
  refine ⟨V \ T,Finset.sdiff_disjoint,Finset.card_le_sdiff_of_interleaved ?_,?_⟩
  · intro x hx y hy hxy _
    let q : ↥E := ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩⟩
    exact ⟨w q,Finset.mem_image_of_mem w (Finset.mem_univ q),hw q⟩
  intro s hs
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hs).1
  exact ok q

theorem vanishing (d : Function.Injective u) (h : lowers I) (z : support I c)
    (l : S ⊆ T) (e : ∀ x ∈ T, total I u c 0 x = 0)
    (f : ∀ x ∈ S, ∀ j ≤ n, total I u c j x = 0)
    (a : I.card ≤ n * S.card + T.card) :
    ∀ q, c q = 0 := by
  classical
  induction I using Finset.strongInductionOn generalizing c n S T with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with E|P
    · exact fun q => z q (by simp [E])
    obtain ⟨p,b,g⟩ := Finset.exists_max_image I Prod.snd P
    have t : topAt p I := ⟨b,fun q m _ => g q m⟩
    have s : T.Nonempty := by
      by_contra! w
      have y : S = ∅ := Finset.subset_empty.mp (w ▸ l)
      simp only [w,y,Finset.card_empty,mul_zero,zero_add] at a
      exact (not_lt_of_ge a) (Finset.card_pos.mpr P)
    obtain ⟨y,k⟩ := s
    refine step_inverse (p:=p) d z ?_ (e y k)
    obtain ⟨U,du,cu,ru⟩ := weave h t z e
    have ce := Finset.card_erase_add_one b
    have r {n : ℕ} {S T : Finset ℝ} := ih _ (Finset.erase_ssubset b) (n:=n) (S:=S) (T:=T) (h.remove t) (step_support (u:=u) h t z)
    cases n with
    | zero =>
      apply r (n := 0) (Finset.empty_subset U) ru
      · simp
      simp only [zero_mul,zero_add] at a ⊢
      omega
    | succ j =>
      have m (x) (hx : x ∈ S) (i) (hi : i ≤ j) :
          total (I.erase p) u (step u c p) i x = 0 := by
        rw [step_total h t z,f x hx _ (by omega),f x hx _ (by omega),mul_zero,sub_zero]
      apply r (n := j) (Finset.subset_union_right (s₁ := U)) _ m
      · rw [Finset.card_union_of_disjoint (Disjoint.mono_right l du)]
        rw [Nat.succ_mul] at a
        omega
      intro x hx
      exact (Finset.mem_union.mp hx).elim (ru x) fun w => m x w 0 (Nat.zero_le _)
end Hermite
end LogMatrix
end FeedbackProof
end
