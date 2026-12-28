module

public import FeedbackRates.Proofs.ConeExclusion

/-!
# Compactness converts the local obstruction into finitely many possible limiting slopes

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cone
open AddMonoidAlgebra
open scoped Pointwise
variable {R : Type} [CommRing R] {ι : Type} {i j k : Point} {n N D : ℕ}

open Real (exp log)
variable {s : ℕ → Datum} {a v b c H : ℝ} {P : Pattern D} {F : Poly}

abbrev PairSeq := ℕ → ℝ × ℝ

variable {t : PairSeq} {K : Set (ℝ × ℝ)} {z : ℝ × ℝ}

/-- Every converging subsequence leads to a family of evaluations with its own
logarithmic rates. The two constants b and H remain fixed throughout. -/
structure Limits (t : PairSeq) (b c H : ℝ) : Prop where
  bounded : ∃ K : Set (ℝ × ℝ), IsCompact K ∧ ∀ᶠ n in atTop, t n ∈ K
  seq : ∀ z : ℝ × ℝ, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → Tendsto (t ∘ φ) atTop (𝓝 z) →
    ∃ s, Attained b c H z s ∧ ∀ n, (s n).slope = (t (φ n)).1

def omegaSet (t : PairSeq) := {z | MapClusterPt z atTop t}

theorem subselection (ks : IsCompact K) (bound : ∀ᶠ n in atTop, t n ∈ K)
    {p : ℕ → Prop} (e : ∃ᶠ n in atTop, p n) :
    ∃ z ∈ omegaSet t, ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Tendsto (t ∘ φ) atTop (𝓝 z) ∧ ∀ n, p (φ n) := by
  obtain ⟨u,g,k⟩ := frequently_iff_seq_forall.mp e
  obtain ⟨z,_,v,h,f⟩ := ks.tendsto_subseq' (x := t ∘ u) (g.eventually bound).frequently
  have m := g.comp h.tendsto_atTop
  exact ⟨z,MapClusterPt.of_comp m f.mapClusterPt,u ∘ v,m,f,fun n => k (v n)⟩

namespace Limits
variable (h : Limits t b c H)
include h

theorem subseq {p : ℕ → Prop} (e : ∃ᶠ n in atTop, p n) :
    ∃ z ∈ omegaSet t, ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Tendsto (t ∘ φ) atTop (𝓝 z) ∧ ∀ n, p (φ n) := by
  obtain ⟨_,a,l⟩ := h.bounded
  exact subselection a l e

theorem compact : IsCompact (omegaSet t) := by
  obtain ⟨K,a,l⟩ := h.bounded
  refine a.of_isClosed_subset isClosed_setOfPred_clusterPt ?_
  intro z hz
  obtain ⟨φ,m,u⟩ := MapClusterPt.tendsto_subseq hz
  exact a.isClosed.mem_of_tendsto u (m.tendsto_atTop.eventually l)

theorem attain (e : z ∈ omegaSet t) : ∃ s, Attained b c H z s := by
  obtain ⟨φ,m,u⟩ := MapClusterPt.tendsto_subseq e
  obtain ⟨s,g,_⟩ := h.seq z φ m.tendsto_atTop u
  exact ⟨s,g⟩

theorem local_bound (e : z ∈ omegaSet t) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ᶠ y in 𝓝 z,
      ∀ s, Attained b c H y s → y.1 ∈ S ∧ ¬ (∀ᶠ n in atTop, (s n).slope = y.1) := by
  obtain ⟨_,g,x,y,_⟩ := h.attain e
  exact local_exclusion g.pb g.pa g.pv x y c H

theorem finite : (Prod.fst '' omegaSet t).Finite := by
  classical
  choose! S g e using fun z => fun (m : z ∈ omegaSet t) => h.local_bound m
  let U (z : ℝ × ℝ) := {y | ∀ s, Attained b c H y s →
    y.1 ∈ S z ∧ ¬ (∀ᶠ n in atTop, (s n).slope = y.1)}
  obtain ⟨T,m,k⟩ := h.compact.elim_nhds_subcover U e
  refine (T.finite_toSet.biUnion (t := S) (fun x r => g x (m x r))).subset ?_
  rintro _ ⟨z,p,rfl⟩
  obtain ⟨s,l⟩ := h.attain p
  obtain ⟨x,t,f⟩ := Set.mem_iUnion₂.mp (k p)
  exact Set.mem_iUnion₂.mpr ⟨x,t,(f s l).1⟩

theorem rare (x : ℝ) : ∀ᶠ n in atTop, (t n).1 ≠ x := by
  by_contra! f
  obtain ⟨z,hz,φ,m,u,l⟩ := h.subseq f
  obtain ⟨s,r,g⟩ := h.seq z φ m u
  obtain ⟨_,_,k⟩ := h.local_bound hz
  have q : z.1 = x := tendsto_nhds_unique u.fst_nhds
    (tendsto_const_nhds.congr fun n => (l n).symm)
  exact (k.self_of_nhds s r).2 (Eventually.of_forall fun n => (g n).trans ((l n).trans q.symm))

end Limits

end Cone
end FeedbackProof
end
