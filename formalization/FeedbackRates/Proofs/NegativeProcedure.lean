module

public import FeedbackRates.Proofs.ZeroTest

/-!
# A uniform decision procedure for a negative critical ratio

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Vanish
open Eff Computable LinearTest
variable {X : Type} [Primcodable X] {z : Input} {a b : Fin z.2.1} {f : X → Input}
  {i j : X → ℕ} {l v : X → Row} {w : X → Letters}

@[fun_prop] theorem cpadded (cf : Computable f) (ci : Computable i) (cj : Computable j) :
    Computable fun x => paddedCode (f x) (i x) (j x) := by
  unfold paddedCode
  apply crecord (const 2) (fst.comp (snd.comp cf))
  apply Eff.choose
  · fun_prop
  · fun_prop
  exact const 0

@[fun_prop] theorem cpair (cf : Computable f) (cl : Computable l) (cv : Computable v)
    (cw : Computable w) : Computable fun x => pair (f x) (l x) (v x) (w x) := by
  unfold pair
  apply sumQ (by fun_prop)
  apply qMul (by fun_prop)
  apply sumQ (by fun_prop)
  exact qMul (centryQ (cmatrix (cf.comp (fst.comp fst)) (cw.comp (fst.comp fst)))
    (snd.comp fst) snd) (catQ (cv.comp (fst.comp fst)) snd)

theorem ccertificate (cf : Computable f) (ci : Computable i) (cj : Computable j)
    (cl : Computable l) (cv : Computable v) :
    ComputablePred fun x => certificate (f x) (i x) (j x) (l x) (v x) := by
  unfold certificate
  apply Eff.and (Eff.eq (catQ cl ci) (const 1))
  apply Eff.and (Eff.eq (catQ cv cj) (const 1))
  apply Eff.and
  · apply all_lt (fst.comp (snd.comp cf))
    fun_prop
  apply all_mem (cversions (const 2) (fst.comp (snd.comp cf)))
  exact Eff.eq (cpair ((cpadded cf ci cj).comp fst) (cl.comp fst) (cv.comp fst) snd) (const 0)

def negative (z : Input) := criticalData z ∧
  ∃ a b, critical (suppliedPair z) a b ∧
    ∃ i, suppliedPair z i a a / suppliedPair z i b b < 0

def found (z : Input) := ∃ a b, Locate.active z a b ∧ ∃ l v, certificate z a b l v

theorem search : Semi negative found := by
  apply semi_exists
  apply semi_exists
  apply Semi.and (Locate.semiActive (fst.comp fst) (snd.comp fst) snd (fun _ h => h.1))
  apply semi_any
  apply semi_any
  apply semi_of_comp
  apply ccertificate <;> fun_prop

theorem found_iff (h : negative z) : found z ↔ ¬ strict z := by
  obtain ⟨p,i,k,c,n⟩ := h
  rw [Locate.strict_pair p.1,witness (A := pairAt z.2.1 z) (a := i) (b := k)
    (fun l j u => ⟨cell z l j u,rfl⟩) c n]
  constructor
  · rintro ⟨a,b,⟨s,t,u,rfl,rfl⟩,l,v,e⟩
    obtain ⟨rfl,rfl⟩ := Locate.identify c u
    exact ⟨_,_,(certificate_iff i k l v).mp e⟩
  rintro ⟨l,v,g⟩
  obtain ⟨x,rfl⟩ := row_surj l
  obtain ⟨y,rfl⟩ := row_surj v
  exact ⟨i,k,⟨i,k,c,rfl,rfl⟩,x,y,(certificate_iff i k x y).mpr g⟩

theorem negative_test : decides negative strict :=
  semi_both (Locate.strict_search.comp Computable.id (fun _ h => h.1))
    (search.iff fun _ h => found_iff h)

end Vanish
end FeedbackProof
end
