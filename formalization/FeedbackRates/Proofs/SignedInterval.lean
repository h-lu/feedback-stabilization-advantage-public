module

public import FeedbackRates.Proofs.IntervalPairing

/-!
# Sign correction inside the three-coordinate critical interval

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Strip
open Couple
variable {A : Family 2 d} {a b : Fin d} {e : Fin 3 → Fin d} {v l : Vec d}

def shift {a b : Fin d} (g : b.val = a.val + 2) (j : Fin 3) : Fin d :=
  ⟨a.val + j.val,by omega⟩

theorem triple (g : b.val = a.val + 2) : Triple (shift g) a b where
  mono := by
    intro i j e
    change a.val + i.val < a.val + j.val
    omega
  fill := by
    intro i j k x y
    change a.val + i.val ≤ k.val at x
    change k.val ≤ a.val + j.val at y
    refine ⟨⟨k.val - a.val,by omega⟩,Fin.ext ?_⟩
    change a.val + (k.val - a.val) = k.val
    omega
  first := Fin.ext (Nat.add_zero _)
  last := Fin.ext g.symm

def sign (x : ℝ) : ℝ := if x < 0 then -1 else 1
def correct (A : Family 2 d) (a : Fin d) (e : Fin 3 → Fin d) : Family 2 3 :=
  fun i => sign (A i a a) • pick A e i

theorem correct_val (i : Fin 2) (j k : Fin 3) :
    correct A a e i j k = sign (A i a a) * A i (e j) (e k) := rfl

theorem abs_line (j : Fin 3) (p : ℝ) :
    line (correct A a e) j p = line A (e j) p := by
  have u (t : ℝ) : |sign t| = 1 := by unfold sign; split <;> simp
  simp only [line,correct_val,abs_mul,u,one_mul]

namespace Triple
variable (s : Triple e a b)
include s

theorem positive (t : upper A)
    (h : ∀ i j, a ≤ j → j ≤ b → 0 < A i a a * A i j j) :
    positiveTri (correct A a e) := by
  have q : upper (correct A a e) := by
    intro i j k l
    rw [correct_val,t i _ _ (s.mono l),mul_zero]
  have p (i j) : 0 < correct A a e i j j := by
    have g := h i (e j) (s.inside j).1 (s.inside j).2
    rw [correct_val,sign]
    rcases mul_pos_iff.mp g with ⟨l,u⟩|⟨l,u⟩
    · simpa [l.not_gt]
    simpa [l]
  exact ⟨q,Tri.regular_diag q (fun i j => (p i j).ne'),p⟩

theorem transfer (k : critical A a b) (h : positiveTri (correct A a e)) :
    critical (correct A a e) 0 2 := by
  let : NeZero d := ⟨(Nat.zero_lt_of_lt a.isLt).ne'⟩
  obtain ⟨p,c⟩ := meet k
  refine (Tri.recognize h.2.1 h.1 (a := 0) (b := 2) (by decide) c.inter ?_ ?_ ?_).1
  · rw [abs_line,abs_line,s.first,s.last,c.at_a,c.at_b]
  · simp only [abs_line,s.first,s.last]
    simpa only [Couple.slope,sub_pos,sub_neg] using c.opp.symm
  intro j u v
  rw [abs_line,abs_line,s.first,c.at_a]
  exact c.other _ (s.first ▸ s.mono.injective.ne u) (s.last ▸ s.mono.injective.ne v)

theorem same_block (A : Family 2 d) :
    normalizedBlock (correct A a e) 0 2 = pick (normalizedBlock A a b) e := by
  ext i j k
  have p : sign (A i a a) ≠ 0 := by unfold sign; split <;> norm_num
  have eq : normalizedBlock (correct A a e) 0 2 i j k =
      correct A a e i j k / correct A a e i 2 2 := ite_eq_left ⟨by omega,by omega,by omega,by omega⟩
  rw [eq,correct_val,correct_val,mul_div_mul_left _ _ p,s.last]
  simp [pick,normalizedBlock,(s.inside j).1,(s.inside j).2,(s.inside k).1,(s.inside k).2]

theorem gain (k : critical A a b) (h : positiveTri (correct A a e)) :
    F A < L A ↔ F (correct A a e) < L (correct A a e) := by
  let : NeZero d := ⟨(Nat.zero_lt_of_lt a.isLt).ne'⟩
  rw [(F_le_L A).lt_iff_ne,(F_le_L _).lt_iff_ne,ne_eq,ne_eq,no_improvement k,
    Mech.safe_iff (s.transfer k h),s.same_block,s.safe k.2.1]

end Triple

end Strip
end FeedbackProof
end
