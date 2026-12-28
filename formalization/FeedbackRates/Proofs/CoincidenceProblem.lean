module

public import FeedbackRates.Proofs.LineProcedure

/-!
# The residual arithmetic relation and exact criteria for the two decision problems

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogTest
open Real (log)
open Eff Computable


/-- A coincidence for which neither synchronized power test has a witness. -/
def exceptionAt (q : Query) := coincident q ∧ ¬ test q

theorem sound (q : Query) (h : queryData q) : test q → coincident q := by
  obtain ⟨x,y,u,v⟩ := h
  rw [test,coincident,sync_iff u x v y,sync_iff x y u v,alternate x y v]
  exact fun k => k.elim And.left And.left

theorem rigidity_iff : Rigidity ↔ ∀ q, queryData q → ¬ exceptionAt q := by
  refine ⟨fun r q h e => e.2 ((test_iff r q h).mpr e.1),?_⟩
  intro good x y u v hx hy hu hv e t
  have m : queryData (query x y u v) := by
    simp [queryData,query,pack_spec,hx,hy,hu,hv]
  have p : coincident (query x y u v) := by
    simpa [coincident,query,pack_spec] using e
  have k : test (query x y u v) := by
    by_contra z
    exact good _ m ⟨p,z⟩
  simp only [test,query,pack_spec,sync_iff hu hx hv hy,sync_iff hx hy hu hv] at k
  rcases k with k|k
  · exact (k.2 t).elim
  by_contra z
  exact k.2 (fun ⟨q,c⟩ => z ⟨q,c.symm⟩)

theorem residual_iff :
    Semi queryData exceptionAt ↔ Semi queryData coincident := by
  refine ⟨fun k => (k.or (semi_of_comp ctest)).iff ?_,
    fun c => c.and (semi_of_comp ctest.not)⟩
  intro q h
  exact ⟨fun e => e.elim And.left (sound q h),fun e => or_iff_not_imp_right.mpr (And.intro e)⟩

def switch (q : Query) : Query := (q.2.1,q.1,q.2.2.2,q.2.2.1)

theorem coincidence_iff :
    Semi queryData coincident ↔ decides queryData lessLog := by
  constructor
  · intro c
    refine semi_both query_cuts.1 ((query_cuts.2.or c).iff ?_)
    intro q _
    exact ⟨fun h => h.elim And.left Eq.not_lt,
      fun h => or_iff_not_imp_right.mpr (And.intro h)⟩
  intro c
  have g := c.comp (R := queryData) (f := switch) (by unfold switch; fun_prop)
    fun _ h => ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩
  apply (c.not.and g.not).sides.1.iff
  intro q _
  simp only [lessLog,switch,coincident,not_lt]
  exact ⟨fun h => h.2.antisymm h.1,fun h => ⟨h.ge,h.le⟩⟩

theorem exact_equality (d : decides queryData lessLog) : decides queryData coincident := by
  refine semi_both (coincidence_iff.mpr d) ((query_cuts.1.or query_cuts.2).iff ?_)
  intro q _
  exact ⟨fun k => k.elim LT.lt.ne And.right,fun z => or_iff_not_imp_left.mpr (fun l => ⟨l,z⟩)⟩

theorem unrestricted_block_iff :
    decides lineData blockStrict ↔ decides queryData lessLog :=
  ⟨fun k => (k.comp (R := queryData) computable_encode fun q h => (reduction q h).1).iff
    (fun q h => (reduction q h).2.2.2.symm), block_decision⟩

theorem line_criterion :
  Semi queryData exceptionAt ↔
 decides queryData lessLog ∧
    decides queryData (fun q => Real.log (rat q.2.2.1) / Real.log (rat q.1) =
      Real.log (rat q.2.2.2) / Real.log (rat q.2.1)) ∧
    decides (fun z => invPair z ∧ commonLine (plane z)) planeStrict ∧
    decides lineData blockStrict ∧
    decides lineData (fun x => F (extend (plane x.1) (extras x)) = L (extend (plane x.1) (extras x))) := by
  rw [residual_iff,coincidence_iff]
  refine ⟨fun d => ?_,And.left⟩
  have h := block_decision d
  refine ⟨d,exact_equality d,plane_decision,h,h.not.iff ?_⟩
  intro x _
  let : NeZero (2 + x.2.length) := ⟨by omega⟩
  exact ⟨fun n => (F_le_L _).antisymm (not_lt.mp n),Eq.not_lt⟩

end LogTest
end FeedbackProof
end
