module

public import FeedbackRates.Proofs.Cube

/-!
# Bounded feedback and open-loop tests on signed rational rows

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

def miss (z : Input) (r : ℚ) (w : Letters) :=
  outside z.2.1 (matrix z w) (r^w.length)

def wins (z : Input) (r : ℚ) (W : List Letters) :=
  ¬solvable z.2.1 (sphere z.2.1 ++ W.map (miss z r))

def test (b : Bool) (z : Input) (r : ℚ) (n : ℕ) :=
  if b then wins z r (catalog z.1 n) else ∃ w ∈ catalog z.1 n, wins z r [w]

theorem front_onto (d : ℕ) : Function.Surjective (front d) := by
  intro x
  exact ⟨fun j => if h : j < d then x ⟨j,h⟩ else 0, by ext i; simp [front,i.isLt]⟩

theorem miss_iff (z : Input) {r : ℚ} (hr : 0 < r) (x : ℕ → ℝ) (w : Word z.1) :
    (∃ a ∈ miss z r (spell w), 0 ≤ val z.2.1 a x) ↔
      (r:ℝ)^w.length ≤ ‖(prod (read z) w).mulVec (front z.2.1 x)‖ := by
  simpa only [spell,List.length_map,Rat.cast_pow,miss] using
    outside_iff (Q := matrix z (spell w)) (P := prod (read z) w) (matrix_eq z w)
      (pow_pos hr w.length) x

theorem feedback (z : Input) {r : ℚ} (hr : 0 < r) (n : ℕ) :
    test true z r n ↔ covers (read z) (fun x => ‖x‖) r n := by
  simp only [test,ite_true,wins,solvable,holds_join,sphere_iff,holds_map]
  constructor
  · intro no y hy
    obtain ⟨x,rfl⟩ := front_onto _ y
    by_contra! b
    apply no
    refine ⟨x,hy,fun w hw => ?_⟩
    obtain ⟨v,ne,l,rfl⟩ := (catalog_iff _ _ _).mp hw
    exact (miss_iff z hr x v).mpr (b v ne l)
  intro h bad
  obtain ⟨x,hx,b⟩ := bad
  obtain ⟨w,ne,l,e⟩ := h _ hx
  exact e.not_ge ((miss_iff z hr x w).mp (b _ ((catalog_iff _ _ _).mpr ⟨w,ne,l,rfl⟩)))

theorem single (z : Input) [NeZero z.2.1] {r : ℚ} (hr : 0 < r) (w : Word z.1) :
    wins z r [spell w] ↔ op (fun x => ‖x‖) (prod (read z) w) < (r:ℝ)^w.length := by
  simp only [wins,solvable,holds_join,sphere_iff,holds_map,List.mem_singleton,forall_eq,miss_iff z hr]
  constructor
  · intro no
    obtain ⟨y,h,e⟩ := (pi_norm.op_max (prod (read z) w)).1
    obtain ⟨x,rfl⟩ := front_onto _ y
    rw [e]
    exact lt_of_not_ge fun ge => no ⟨x,h,ge⟩
  rintro b ⟨x,hx,ge⟩
  exact b.not_ge (ge.trans ((pi_norm.op_max _).2 ⟨_,hx,rfl⟩))

theorem common (z : Input) [NeZero z.2.1] {r : ℚ} (hr : 0 < r) (n : ℕ) :
    test false z r n ↔ ∃ w : Word z.1, w ≠ [] ∧ w.length ≤ n ∧
      op (fun x => ‖x‖) (prod (read z) w) < (r:ℝ)^w.length := by
  simp only [test,Bool.false_eq_true,ite_false]
  constructor
  · rintro ⟨w,hw,b⟩
    obtain ⟨v,ne,l,rfl⟩ := (catalog_iff _ _ _).mp hw
    exact ⟨_,ne,l,(single z hr v).mp b⟩
  rintro ⟨w,ne,l,b⟩
  exact ⟨_,(catalog_iff _ _ _).mpr ⟨w,ne,l,rfl⟩,(single z hr w).mpr b⟩

@[fun_prop] theorem cmiss {z : X → Input} {r : X → ℚ} {w : X → Letters}
    (hz : Computable z) (hr : Computable r) (hw : Computable w) :
    Computable fun x => miss (z x) (r x) (w x) :=
  coutside (fst.comp (snd.comp hz)) (cmatrix hz hw) (qPow hr (len hw))

@[fun_prop] theorem cwins {z : X → Input} {r : X → ℚ} {W : X → List Letters}
    (hz : Computable z) (hr : Computable r) (hW : Computable W) :
    ComputablePred fun x => wins (z x) (r x) (W x) := by
  have d := fst.comp (snd.comp hz)
  exact (csolvable d (Eff.append (csphere.comp d)
    (Eff.map hW (cmiss (hz.comp fst) (hr.comp fst) snd)))).not

theorem ctest (b : Bool) {z : X → Input} {r : X → ℚ} {n : X → ℕ}
    (hz : Computable z) (hr : Computable r) (hn : Computable n) :
    ComputablePred fun x => test b (z x) (r x) (n x) := by
  have a := ccatalog (fst.comp hz) hn
  cases b
  · exact ex_mem a (cwins (hz.comp fst) (hr.comp fst) (Eff.cons snd (const [])))
  exact cwins hz hr a

end LinearTest
end FeedbackProof
end
