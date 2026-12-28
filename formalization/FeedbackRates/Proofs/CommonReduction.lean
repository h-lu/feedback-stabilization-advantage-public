module

public import FeedbackRates.Proofs.EndpointRecovery
public import FeedbackRates.Proofs.EffectiveNames

/-!
# The common-scalar semidecision computes the left endpoint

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

def query (z : Input) (u s : ℚ) : BlockInput :=
  (record 2 2 (fun i j l => (if i = 0 then 1 else u) * cell z i j l),[(pack s,pack s)])

variable {z : X → Input} {r s : X → ℚ}

@[fun_prop] theorem cquery (cz : Computable z) (cr : Computable r) (cs : Computable s) :
    Computable fun x => query (z x) (r x) (s x) := by
  unfold query
  apply Computable.pair
  · apply crecord (const 2) (const 2)
    fun_prop
  fun_prop

theorem read_query (z : Input) {u : ℚ} (p : 0 < u) (s : ℚ) :
    plane (query z u s).1 = boost (plane z) u := by
  ext i j l
  unfold query
  rw [show ∀ q, plane (record 2 2 q) i j l = (q i j l:ℝ) from fun q =>
    congrArg (Rat.cast : ℚ → ℝ) (cell_record q i j l)]
  fin_cases i <;> simp [boost,scale,plane,pairAt,Real.exp_log (Rat.cast_pos.mpr p),value]

theorem query_extras (z : Input) (u s : ℚ) :
    extras (query z u s) = fun _ _ => (s:ℝ) := by
  funext i j
  change Fin 1 at j
  fin_cases j
  simp [extras,query,pack_spec]

theorem query_domain {z : Input} (p : regular (plane z)) {u s : ℚ} (h : 0 < u) (b : 0 < s) :
    commonData (query z u s) := by
  refine ⟨⟨⟨⟨rfl,rfl,by simp [query,record]⟩,?_⟩,by simp [query],?_⟩,rfl,?_⟩
  · rw [read_query _ h]; exact scaled_regular p _
  · rw [query_extras]; exact fun _ _ => Rat.cast_pos.mpr b
  rw [query_extras]; exact fun _ => rfl

theorem query_iff (z : Input) (q : ℚ) (d : contracted z) :
    (∃ u s : ℚ, (0 < u ∧ 0 < s) ∧ 0 < slope (plane z) u ∧
      costs (plane z) 0 + slope (plane z) u * q < log s ∧ blockStrict (query z u s)) ↔
      (q:ℝ) < left (plane z) := by
  rw [recover_iff d.1.2 d.2]
  refine exists_congr fun u => exists_congr fun s => ?_
  rw [and_assoc]
  refine and_congr_right fun pu => ?_
  simp only [blockStrict,read_query _ pu,query_extras]
  rfl

theorem lower_search (h : Semi commonData blockStrict) {q : X → ℚ} (cz : Computable z)
    (cr : Computable r) (cs : Computable s) (c : Computable q)
    (p : ∀ x, D x → regular (plane (z x))) :
    Semi D fun x => (0 < r x ∧ 0 < s x) ∧ 0 < slope (plane (z x)) (r x) ∧
      costs (plane (z x)) 0 + slope (plane (z x)) (r x) * q x < log (s x) ∧
        blockStrict (query (z x) (r x) (s x)) := by
  let E (x : X) := D x ∧ 0 < r x ∧ 0 < s x
  have a := costs_both (D := E) cz (fun _ b => p _ b.1)
  have m : Both E fun x => slope (plane (z x)) (r x) :=
    (((rational_both cr).logarithm (fun _ b => Rat.cast_pos.mpr b.2.1)).add (a 1)).sub (a 0)
  have b : Both E fun x => log (s x) :=
    (rational_both cs).logarithm (fun _ b => Rat.cast_pos.mpr b.2.2)
  apply (semi_of_comp (Eff.and (qLt (const 0) cr) (qLt (const 0) cs))).guarded
  exact (Eff.compare Both.zero.2 m.1).and
    ((Eff.compare ((a 0).add (m.mul (rational_both c))).2 b.1).and
      (h.comp (cquery cz cr cs) (fun _ k => query_domain (p _ k.1) k.2.1 k.2.2)))

theorem lower_left (h : Semi commonData blockStrict) :
    Lower contracted fun z => left (plane z) := by
  refine Semi.iff (p := fun x : Input × ℚ => ∃ u s : ℚ, (0 < u ∧ 0 < s) ∧
      0 < slope (plane x.1) u ∧ costs (plane x.1) 0 + slope (plane x.1) u * x.2 < log s ∧
      blockStrict (query x.1 u s)) ?_ (fun _ d => query_iff _ _ d)
  apply semi_Q
  apply semi_Q
  exact lower_search h (fst.comp (fst.comp fst)) (snd.comp fst) snd (snd.comp (fst.comp fst))
    (fun _ d => d.1.2)

theorem upper_left : Upper contracted fun z => left (plane z) := by
  let E (x : Input × ℚ) := contracted x.1
  have b : CostsOK E (fun _ => pairStream ![0,1]) := by
    apply real_pair
    intro i
    fin_cases i
    · exact Both.zero
    exact Both.one
  have y := semi_H (const 2) (normal_letters fst (fun _ d => d.1.2)) b (rational_both snd)
    (fun _ _ => by decide) (fun _ d => by rw [letter_pair]; exact normal_unit d.1.2)
    (fun _ d => by rw [letter_pair]; exact d.2)
  exact y.iff fun _ d => by
    rw [letter_pair,price_pair,shifted d.1.2 d.2 zero_lt_one,one_mul,EReal.coe_lt_coe_iff]

theorem recover (h : Semi commonData blockStrict) : computesLeft :=
  Both.approx ⟨lower_left h,upper_left⟩

end Cut
end FeedbackProof
end
