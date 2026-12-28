module

public import FeedbackRates.Proofs.RadiusTest

/-!
# Uniform descending sequences of rational upper bounds

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LinearTest
open Eff Computable
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

def best (a : ℕ → ℚ) : ℕ → ℚ
  | 0 => a 0
  | n+1 => min (best a n) (a (n+1))

theorem decreasing (a : ℕ → ℚ) : Antitone (best a) :=
  antitone_nat_of_succ_le fun n => by rw [best]; exact min_le_left _ _

theorem below (a : ℕ → ℚ) (n : ℕ) : best a n ≤ a n := by
  cases n
  · exact le_rfl
  rw [best]; exact min_le_right _ _

theorem floors {a : ℕ → ℚ} {v : ℝ} (h : ∀ n, v ≤ a n) (n) : v ≤ (best a n:ℝ) := by
  induction n with
  | zero => exact h _
  | succ n ih => rw [best,Rat.cast_min]; exact le_min ih (h _)

theorem best_comp {a : X → ℕ → ℚ} (h : Computable fun t : X × ℕ => a t.1 t.2) :
    Computable fun t : X × ℕ => best (a t.1) t.2 :=
  recur (a := fun t n => best (a t.1) n) (step := fun t => min t.2.2 (a t.1.1 (t.2.1+1)))
    snd (h.comp (fst.pair (const 0)))
    (qMin (snd.comp snd) (h.comp ((fst.comp fst).pair (natSucc (fst.comp snd))))) (fun _ _ => rfl)

theorem upper_of_enum (R : Input → ℝ) {a : Input → ℕ → ℚ}
    (h : Computable fun t : Input × ℕ => a t.1 t.2)
    (g : ∀ z, valid z → ∀ n, R z ≤ a z n)
    (l : ∀ z, valid z → ∀ r, R z < r → ∃ i, (a z i:ℝ) < r) : upperNames R := by
  refine ⟨_,comp_pack.comp (best_comp h),fun z hz => ?_⟩
  simp only [pack_spec]
  have m : Antitone fun n => (best (a z) n:ℝ) :=
    fun _ _ le => Rat.cast_le.mpr (decreasing _ le)
  have u := floors (g z hz)
  refine ⟨m,u,tendsto_order.mpr ⟨fun r hr => Eventually.of_forall (fun i => hr.trans_le (u i)),?_⟩⟩
  intro r hr
  obtain ⟨i,b⟩ := l z hz r hr
  exact (eventually_ge_atTop i).mono fun n hn =>
    ((m hn).trans (Rat.cast_le.mpr (below _ _))).trans_lt b

theorem upper_of_re (R : Input → ℝ)
    (h : REPred (fun x : Input × ℕ => valid x.1 ∧ R x.1 < (rat x.2 : ℝ))) :
    upperNames R := by
  classical
  obtain ⟨t,ht,_,e⟩ := Eff.stages h
  let good (z : Input) (n : ℕ) := ¬valid z ∨ t ((z,n.unpair.1),n.unpair.2) = true
  have c : ComputablePred fun x : Input × ℕ => good x.1 x.2 :=
    Eff.or (pull cvalid fst).not (of_bool (ht.comp
      ((fst.pair (fst.comp (unpair.comp snd))).pair (snd.comp (unpair.comp snd)))))
  have witness (z : Input) (v : valid z) (q : ℚ) (l : R z < q) :
      ∃ n, good z n ∧ rat n.unpair.1 = q := by
    obtain ⟨j,b⟩ := (e (z,pack q)).mp ⟨v,by simpa [pack_spec]⟩
    exact ⟨Nat.pair (pack q) j,Or.inr (by simpa),by simp [pack_spec]⟩
  have ex (z) : ∃ n, good z n := by
    by_cases v : valid z
    · obtain ⟨q,l,_⟩ := exists_rat_btwn (show R z < R z+1 by linarith)
      exact (witness z v q l).imp fun _ b => b.1
    exact ⟨0,Or.inl v⟩
  let i (z : Input) (n : ℕ) := if good z n then n else Nat.find (ex z)
  have b : Computable fun t : Input × ℕ => i t.1 t.2 :=
    Eff.choose c snd ((Computable.find c ex).comp fst)
  refine upper_of_enum R (a := fun z n => rat (i z n).unpair.1)
    (comp_rat.comp (fst.comp (unpair.comp b))) ?_ ?_
  · intro z v n
    have f : good z (i z n) := by unfold i; split <;> first | assumption | exact Nat.find_spec (ex z)
    exact ((e (z,(i z n).unpair.1)).mpr ⟨_,f.resolve_left (not_not.mpr v)⟩).2.le
  intro z v r l
  obtain ⟨q,p,b⟩ := exists_rat_btwn l
  obtain ⟨n,hn,m⟩ := witness z v q p
  exact ⟨n,by simpa [i,hn,m]⟩

end LinearTest

open LinearTest

theorem prove_certificates :
  (∀ d : ℕ, 0 < d → IsNorm (supNorm (d := d))) ∧
  ComputablePred (fun x : Input × ℕ × ℕ =>
    valid x.1 ∧ 0 < rat x.2.1 ∧ covers (read x.1) supNorm (rat x.2.1) x.2.2) ∧
  (∀ z, valid z → (equal z ↔ ∀ r : ℚ, 0 < r → ∀ n ≥ 1, covers (read z) supNorm r n →
    ∃ w, w ≠ [] ∧ op supNorm (prod (read z) w) < (r : ℝ) ^ w.length)) ∧
  upperNames (fun z => F (read z)) ∧ upperNames (fun z => L (read z)) := by
  refine ⟨fun d h => ?_,ccover,equality,upper_of_re _ (re_radius true),upper_of_re _ (re_radius false)⟩
  let : NeZero d := ⟨h.ne'⟩
  rw [sup_eq]; exact pi_norm

end FeedbackProof
end
