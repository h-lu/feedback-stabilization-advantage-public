module

public import FeedbackRates.Proofs.PlanarGrid
public import FeedbackRates.Proofs.PlanarRecursion
public import FeedbackRates.Proofs.PlaneCost

/-!
# Enumerating finite certificates for strict planar covers

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cut
open Eff Computable Plane
open Real (log exp)
variable {X Y : Type} [Primcodable X] [Primcodable Y] {D : X → Prop}
  {A B : Family 2 2} {G : Family m 2} {a b c t u v : ℝ}

open LinearTest
variable {P : X → Mat 2} {r t ε : X → ℝ} {u : X → Vec 2}

def Vectors (D : X → Prop) (u : X → Vec 2) := ∀ i, Both D (fun x => u x i)

theorem axisOK (i : Fin 2) : Vectors D (fun _ => axis i) := by
  intro j
  by_cases e : j = i <;> simp [axis,e,Both.one,Both.zero]

theorem Vectors.act (v : Vectors D u) (h : Matrices D P) :
    Vectors D (fun x => (P x).mulVec (u x)) := by
  intro i
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  exact ((h _ _).mul (v _)).add ((h _ _).mul (v _))

theorem Vectors.length (v : Vectors D u) : Both D fun x => eucl (u x) := by
  simp only [eucl,Fin.sum_univ_two]
  exact ((v _).square.add (v _).square).sqrt

theorem semi_segment (h : Matrices D P) (b : Both D r) (c : Both D t)
    (g : Both D ε) (i j : Fin 2) :
    Semi D fun x => segment (P x) (r x) (axis i) (axis j) (t x) (ε x) := by
  have a : Vectors D (fun x => axis i + t x • axis j) :=
    fun _ => (axisOK i _).add (c.mul (axisOK j _))
  exact Eff.compare (((a.act h).length.add (g.mul ((axisOK j).act h).length)).2)
    (b.mul (a.length.sub (g.mul (axisOK j).length))).1


variable {W : Type} [Primcodable W] {l : X → List W} {M : X → W → Mat 2} {s : X → W → ℝ}

theorem both_node {n j : X → ℕ} (hn : Computable n) (hj : Computable j) :
    Both D fun x => node (n x) (j x) :=
  ((Both.nat hj).div ((Both.nat hn).add Both.one) (fun _ _ => by positivity)).sub Both.one

theorem both_mesh {n : X → ℕ} (hn : Computable n) :
    Both D fun x => mesh (n x) :=
  Both.one.div ((Both.nat hn).add Both.one) (fun _ _ => by positivity)

theorem semi_grid (hl : Computable l)
    (h : Matrices (fun x : X × W => D x.1) (fun x => M x.1 x.2))
    (b : Both (fun x : X × W => D x.1) (fun x => s x.1 x.2)) (i j : Fin 2) :
    Semi D fun x => grid {w | w ∈ l x} (M x) (s x) (axis i) (axis j) := by
  unfold grid
  apply semi_exists
  apply semi_all_lt (by fun_prop)
  simp only [Set.mem_ofPred_eq]
  apply semi_ex_mem (by fun_prop)
  apply semi_segment _ _ (both_node (by fun_prop) (by fun_prop)) (both_mesh (by fun_prop))
  · exact h.comp (f := fun x : ((X × ℕ) × ℕ) × W => (x.1.1.1,x.2))
      (by fun_prop) (fun _ b => b.1.1)
  exact b.comp (f := fun x : ((X × ℕ) × ℕ) × W => (x.1.1.1,x.2))
    (by fun_prop) (fun _ b => b.1.1)

theorem semi_hits (hl : Computable l)
    (h : Matrices (fun x : X × W => D x.1) (fun x => M x.1 x.2))
    (b : Both (fun x : X × W => D x.1) (fun x => s x.1 x.2))
    (p : ∀ x, D x → ∀ w ∈ l x, 0 ≤ s x w) :
    Semi D fun x => hits {w | w ∈ l x} (M x) (s x) :=
  ((semi_grid hl h b 0 1).and (semi_grid hl h b 1 0)).iff fun x hx => (hits_iff (p x hx)).symm

theorem op_lt (P : Mat 2) (r : ℝ) :
    hits {w : ℕ | w ∈ [0]} (fun _ => P) (fun _ => r) ↔ op eucl P < r := by
  obtain ⟨x,hx,e⟩ := (eucl_norm.op_max P).1
  exact ⟨fun b => e.symm ▸ (b x hx).choose_spec.2,fun h y hy =>
    ⟨0,by simp,((eucl_norm.op_max P).2 ⟨y,hy,rfl⟩).trans_lt h⟩⟩

theorem Matrices.upper (h : Matrices D P) : Upper D fun x => op eucl (P x) := by
  let E (x : X × ℚ) := D x.1
  have u : Semi E fun x => 0 < x.2 := semi_of_comp (qLt (const 0) snd)
  have v : Semi (fun x : X × ℚ => E x ∧ 0 < x.2)
      (fun x => hits {w : ℕ | w ∈ [0]} (fun _ => P x.1) (fun _ => x.2)) :=
    semi_hits (const [0]) (h.comp (fst.comp fst) (fun _ hx => hx.1))
      (rational_both (snd.comp fst)) (fun _ hx _ _ => (Rat.cast_pos.mpr hx.2).le)
  apply (u.guarded v).iff
  intro x _
  rw [op_lt,and_iff_right_iff_imp]
  exact fun a => Rat.cast_pos.mp ((eucl_norm.op_nn _).trans_lt a)

theorem Matrices.logOp (h : Matrices D P) (p : ∀ x, D x → 0 < op eucl (P x)) :
    Upper D fun x => log (op eucl (P x)) := by
  let E (x : X × ℚ) := D x.1
  exact (Eff.compare (h.upper.comp (R := E) fst (fun _ => id))
    (rational_both snd).exponential.1).iff fun x hx => (Real.log_lt_iff_lt_exp (p _ hx)).symm

end Cut
end FeedbackProof
end
