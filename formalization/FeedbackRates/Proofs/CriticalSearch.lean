module

public import FeedbackRates.Proofs.CriticalLocation

/-!
# Semidecision of all ordered candidates and decision on the two-index promise

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Locate
open Eff Computable
open Real (log)
variable {X : Type} [Primcodable X] {H : X → Prop} {z : Input} {a b j : ℕ}

variable {f : X → Input} {l r t : X → ℕ}

theorem bothVal (cf : Computable f) (cl : Computable l) (i : Fin 2)
    (h : ∀ x, H x → criticalData (f x)) (g : ∀ x, H x → l x < (f x).2.1) :
    Both H (fun x => value (f x) i (l x)) := by
  apply (rational_both (ccell cf (const i.val) cl cl)).abs.logarithm
  intro x hx
  obtain ⟨a,b⟩ := basic (h x hx)
  exact Tri.abs_pos' a b i ⟨l x,g x hx⟩

theorem bothSlope (cf : Computable f) (cl : Computable l)
    (h : ∀ x, H x → criticalData (f x)) (g : ∀ x, H x → l x < (f x).2.1) :
    Both H (fun x => slope (f x) (l x)) :=
  (bothVal cf cl 1 h g).sub (bothVal cf cl 0 h g)

theorem semiTest (cf : Computable f) (cl : Computable l) (cr : Computable r)
    (h : ∀ x, H x → criticalData (f x)) (g : ∀ x, H x → l x < r x ∧ r x < (f x).2.1) :
    Semi H fun x => test (f x) (l x) (r x) := by
  have a (x) (hx : H x) := (g x hx).1.trans (g x hx).2
  have b (x) (hx : H x) := (g x hx).2
  have i := bothSlope cf cl h a
  have k := bothSlope cf cr h b
  have z : Both H (fun _ => 0) := Both.zero
  have m : Both H (fun x => scale (f x) (l x) (r x)) := (i.sub k).square
  have n : Both H (fun x => time (f x) (l x) (r x)) :=
    ((bothVal cf cr 0 h b).sub (bothVal cf cl 0 h a)).mul (i.sub k)
  have u : Both H (fun x => height (f x) (l x) (r x) (l x)) :=
    (m.mul (bothVal cf cl 0 h a)).add (n.mul i)
  unfold test
  refine Semi.and (((Eff.compare i.2 z.1).and (Eff.compare z.2 k.1)).or
    ((Eff.compare z.2 i.1).and (Eff.compare k.2 z.1)))
    ((Eff.compare z.2 n.1).and ((Eff.compare n.2 m.1).and ?_))
  apply semi_all_lt (fst.comp (snd.comp cf))
  apply Semi.or (semi_of_comp (Eff.eq snd (cl.comp fst)))
  apply Semi.or (semi_of_comp (Eff.eq snd (cr.comp fst)))
  let G := fun x : X × ℕ => H x.1 ∧ x.2 < (f x.1).2.1
  have p (x) (hx : G x) := h x.1 hx.1
  have q (x) (hx : G x) := hx.2
  have j : Both G (fun x => height (f x.1) (l x.1) (r x.1) x.2) :=
    ((m.comp fst (fun _ hx => hx.1)).mul (bothVal (cf.comp fst) snd 0 p q)).add
      ((n.comp fst (fun _ hx => hx.1)).mul (bothSlope (cf.comp fst) snd p q))
  exact Eff.compare j.2 (u.1.comp fst (fun _ hx => hx.1))

theorem semiActive (cf : Computable f) (cl : Computable l) (cr : Computable r)
    (h : ∀ x, H x → criticalData (f x)) : Semi H fun x => active (f x) (l x) (r x) := by
  have c : ComputablePred fun x => l x < r x ∧ r x < (f x).2.1 := by fun_prop
  exact ((semi_of_comp (D := H) c).guarded
    (semiTest cf cl cr (fun x hx => h x hx.1) (fun _ hx => hx.2))).iff
      (fun _ hx => (test_iff (h _ hx)).symm)

theorem locate : decides (fun t : Input × ℕ × ℕ => criticalData t.1)
    (fun t => active t.1 t.2.1 t.2.2) := by
  let G := fun t : Input × ℕ × ℕ => criticalData t.1
  apply semi_both (semiActive fst (fst.comp snd) (snd.comp snd) (fun _ => id))
  have alt : Semi G (fun x => ∃ a b, active x.1 a b ∧ ¬(a = x.2.1 ∧ b = x.2.2)) := by
    apply semi_exists
    apply semi_exists
    apply Semi.and (semiActive (fst.comp (fst.comp fst)) (snd.comp fst) snd (fun _ => id))
    apply semi_of_comp
    apply ComputablePred.not
    fun_prop
  exact alt.iff fun x hx => by
    constructor
    · rintro ⟨a,b,c,g⟩ e
      exact g (unique c e)
    intro ne
    obtain ⟨a,b,k⟩ := hx.2
    exact ⟨a,b,⟨a,b,k,rfl,rfl⟩,fun e => ne ⟨a,b,k,e⟩⟩

end Locate
end FeedbackProof
end
