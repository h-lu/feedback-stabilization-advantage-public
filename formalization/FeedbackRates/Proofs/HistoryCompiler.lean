module

public import FeedbackRates.Proofs.LongestReturn
public import FeedbackRates.Proofs.FixedRecords

/-!
# Compilation of finite halting prefixes with the frozen vectors and one reset row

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

theorem codes :
    ∃ f : ℕ → Input, Computable f ∧ ∀ e, presents (K.A e) (f e) := by
  obtain ⟨f,c,h⟩ := Eff.entry_record (by omega) (by decide)
    (Eff.int_rat (K.integral_A 0)) K.ia (Eff.Exact.nat K.camount)
  exact ⟨f,c,fun e => by rw [K.set_amount]; exact h e (K.vary_any _).1⟩

theorem tile_change (e : ℕ) :
    (fun i => if i = K.r then K.y e K.r else K.y 0 i) = K.y e := by
  funext i
  split
  · subst i; rfl
  exact (K.const _ (by assumption) e).symm

end Kit
end Hist
open Hist

theorem prove_historyCompiler :
  ∃ (k b a h : ℕ) (r j : Fin k) (x y : Fin k → List ℕ)
    (init : ℕ → List ℕ) (code : ℕ → Input),
    2 ≤ b ∧ a < b ∧ h+1 < b ∧ a ≠ h ∧ a ≠ h+1 ∧ r ≠ j ∧
    x r = [h+1] ∧ x j = [a] ∧ y j = [a] ∧ Computable init ∧ Computable code ∧
    ∀ e : ℕ,
      let Y := fun i => if i = r then init e else y i
      let S := {w | history a h x Y w}
      let M := tileMatrices b a h r x Y
      let u : Vec 3 := ![1, ↑(numeral b [a,h+1]), 1]
      let v : Vec 3 := ![(b : ℝ)^2, -1, ↑(digits b [a,h])]
      let A := fromTiles M u v
      (∀ i, x i ≠ [] ∧ Y i ≠ [] ∧ ∀ d ∈ x i ++ Y i, d < b) ∧
      (∃ f : Word k → ℕ, BijOn f S {n | ∀ l < n, (run e l).Dom} ∧
        ∀ w ∈ S, f w ≤ w.length) ∧
      (∀ w ∈ S, ∃ tail, w = j :: r :: tail ∧ r ∉ tail) ∧
      dotProduct v u = -1 ∧ (∀ w, dotProduct v ((prod M w).mulVec u) = 0 ↔ w ∈ S) ∧
      presents A (code e) ∧ F A = 1 ∧
      (total e ↔ ∀ N, ∃ w ∈ S, N ≤ w.length) ∧
      (total e ↔ L A = 1) ∧
      (¬ total e → ∃ n, IsGreatest (insert 1 (List.length '' S)) n ∧ L A = root (n+1) 2) := by
  obtain ⟨k,K,h⟩ := prefix_kit
  obtain ⟨f,c,p⟩ := K.codes
  refine ⟨k,K.b,2,0,K.r,K.j,K.x,K.y 0,(fun e => K.y e K.r),f,
    K.base.le,K.base,K.large,by decide,by decide,K.ne,K.xr,K.xj,K.yj 0,K.comp,c,?_⟩
  intro e
  let Y := fun i => if i = K.r then K.y e K.r else K.y 0 i
  have u (i) : Y i = K.y e i := congrFun (K.tile_change e) i
  dsimp only
  simp only [show ∀ i, (if i = K.r then K.y e K.r else K.y 0 i) = K.y e i from u]
  obtain ⟨g,b,l⟩ := h e
  exact ⟨K.data e,⟨g,b,fun w _ => l w⟩,fun _ a => K.form a,K.dot,K.score_zero e,
    p e,K.feedback e,K.total_lengths h e,K.total_iff h e,fun z =>
      (K.finite h z).elim fun n hn => ⟨n,hn,K.longest hn⟩⟩

end FeedbackProof
end
