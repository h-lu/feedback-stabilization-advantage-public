module

public import FeedbackRates.Proofs.HistoryCompiler
public import FeedbackRates.Proofs.Stable

/-!
# From a vanishing scalar to a zero product and an integral surviving orbit

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Hist

namespace Kit
variable (K : Kit k)

def projection : Mat 3 := -Matrix.vecMulVec K.u K.v

theorem proj_apply (x : Vec 3) :
    K.projection.mulVec x = (-dotProduct K.v x) • K.u := by
  rw [projection,Matrix.neg_mulVec,Pivot.pair_col,neg_smul]

theorem proj_id : K.projection ^ 2 = K.projection := by
  apply Matrix.mulVec_injective
  funext x
  rw [sq,← Matrix.mulVec_mulVec,K.proj_apply x,Matrix.mulVec_smul,proj_apply,K.dot,neg_neg,one_smul]

theorem proj_int (j l : Fin 3) : Zval (K.projection j l) :=
  Zval.neg (Zval.mul (K.iu j) (K.iv l))

theorem proj_zero (e : ℕ) (w : Word k) (h : w ∈ K.sol e) :
    K.projection * prod (K.M e) w * K.projection = 0 := by
  apply Matrix.mulVec_injective
  funext x
  rw [← Matrix.mulVec_mulVec,proj_apply,Matrix.mulVec_smul,← Matrix.mulVec_mulVec,
    proj_apply,show dotProduct K.v ((prod (K.M e) w).mulVec K.u) = 0
      from (K.score_zero e w).mpr h]
  simp

def alphabet (M : Family k 3) : Family (k+1) 3 := Fin.snoc M K.projection

theorem zero_product {e : ℕ} {w : Word k} (h : w ∈ K.sol e) :
    ∃ v, prod (K.alphabet (K.M e)) v = 0 := by
  refine ⟨Fin.last k :: (w.map Fin.castSucc ++ [Fin.last k]),?_⟩
  rw [prod_cons,prod_append,prod_cons,prod_nil,Matrix.one_mul,prod_map]
  have a : K.alphabet (K.M e) ∘ Fin.castSucc = K.M e := by
    funext i; simp [alphabet]
  rw [a]
  simpa [alphabet] using K.proj_zero e w h

theorem alphabet_int {M : Family k 3} (h : integral M) : integral (K.alphabet M) := by
  intro i
  induction i using Fin.lastCases with
  | last => rw [alphabet,Fin.snoc_last]; exact K.proj_int
  | cast j => rw [alphabet,Fin.snoc_castSucc]; exact h _

theorem alive {e : ℕ} (h : K.sol e = ∅) {B : Family m 3}
    (a : ∀ i, B i = 1 ∨ B i = K.projection ∨ ∃ j, B i = K.M e j) :
    ∀ w, (prod B w).mulVec K.u ≠ 0 := by
  have inv (w : Word m) : ∃ (c : ℝ) (v : Word k), c ≠ 0 ∧
      (prod B w).mulVec K.u = c • (prod (K.M e) v).mulVec K.u := by
    induction w using List.reverseRecOn with
    | nil => exact ⟨1,[],one_ne_zero,by simp⟩
    | append_singleton w i ih =>
      obtain ⟨c,v,hc,p⟩ := ih
      rw [prod_act,p,prod_cons,prod_nil,Matrix.one_mul,Matrix.mulVec_smul]
      rcases a i with b|b|⟨j,b⟩
      · exact ⟨c,v,hc,by rw [b,Matrix.one_mulVec]⟩
      · have n : K.score e v ≠ 0 := by rw [Ne,K.score_zero,h]; simp
        exact ⟨c * (-K.score e v),[],mul_ne_zero hc (neg_ne_zero.mpr n),by
          rw [b,K.proj_apply,smul_smul,prod_nil,Matrix.one_mulVec]; rfl⟩
      exact ⟨c,v ++ [j],hc,by rw [prod_act,b];simp⟩
  intro w l
  obtain ⟨c,v,n,b⟩ := inv w
  have eq := congrFun (b.symm.trans l) 2
  exact n (by simpa [K.coding] using eq)

theorem event {e : ℕ} (h : K.represents (fun e _ => halt e)) :
    (halt e → ∃ v, prod (K.alphabet (K.M e)) v = 0) ∧
    (¬halt e → K.sol e = ∅) := by
  obtain ⟨f,b,_⟩ := h e
  constructor
  · intro p
    obtain ⟨v,g,_⟩ := b.surjOn (show 0 ∈ {n : ℕ | halt e} from p)
    exact K.zero_product g
  exact fun n => eq_empty_iff_forall_notMem.mpr fun _ t => n (b.mapsTo t)

end Kit

end Hist
end FeedbackProof
end
