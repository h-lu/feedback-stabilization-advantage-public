module

public import FeedbackRates.Proofs.EnvelopeRows

/-!
# Uniform searches for strict comparisons of two-endpoint games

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

variable {f g : X → ℕ → ℝ} {n : X → ℕ} {r t : X → ℝ}

theorem CostsOK.atN (h : CostsOK D f) (cn : Computable n) : Both D (fun x => f x (n x)) :=
  Both.comp h (Computable.id.pair cn) (fun _ => id)

theorem semi_cross {a b c d : X → ℝ} (ha : Both D a) (hb : Both D b) (hc : Both D c)
    (hd : Both D d) (hr : Both D r) :
    Semi D fun x => crosses (a x) (b x) (c x) (d x) (r x) :=
  (Eff.compare hb.2 ha.1).and ((Eff.compare hc.2 hd.1).and (Eff.compare Both.zero.2
    ((((hd.sub hc).mul (ha.sub hr)).add ((ha.sub hb).mul (hc.sub hr))).1)))

theorem exists_lt {R : X → ℕ → Prop} (cn : Computable n)
    (b : Semi (fun x : X × ℕ => D x.1) (fun x => R x.1 x.2)) :
    Semi D fun x => ∃ i < n x, R x i :=
  semi_exists (r := fun x i => i < n x ∧ R x i)
    ((semi_of_comp (natLt snd (cn.comp fst))).and b)

theorem semi_high (cn : Computable n) (a : CostsOK D f) (b : CostsOK D g) (hr : Both D r) :
    Semi D fun x => high (n x) (f x) (g x) (r x) := by
  unfold high
  apply exists_lt cn
  have h := hr.comp (R := fun x : X × ℕ => D x.1) fst (fun _ => id)
  apply ((Eff.compare h.2 a.1).and (Eff.compare h.2 b.1)).or
  apply exists_lt (cn.comp fst)
  exact semi_cross (Both.comp a fst (fun _ => id)) (Both.comp b fst (fun _ => id))
    (Both.comp a ((fst.comp fst).pair snd) (fun _ => id))
    (Both.comp b ((fst.comp fst).pair snd) (fun _ => id)) (h.comp fst (fun _ => id))

theorem both_interpolate {a b : X → ℝ} (h : Both D a) (g : Both D b) (c : Both D t) :
    Both D fun x => interpolate (a x) (b x) (t x) :=
  ((Both.one.sub c).mul h).add (c.mul g)

theorem semi_low (cn : Computable n) (a : CostsOK D f) (b : CostsOK D g) (hr : Both D r) :
    Semi D fun x => low (n x) (f x) (g x) (r x) := by
  unfold low
  apply semi_Q
  apply (semi_of_comp (qLe (const 0) snd)).and
  apply (semi_of_comp (qLe snd (const 1))).and
  apply semi_all_lt (cn.comp fst)
  apply Eff.compare _ (hr.1.comp (fst.comp fst) (fun _ h => h.1))
  exact (both_interpolate (Both.comp a ((fst.comp fst).pair snd) (fun _ h => h.1))
    (Both.comp b ((fst.comp fst).pair snd) (fun _ h => h.1))
    (rational_both (snd.comp fst))).2

end Cut
end FeedbackProof
end
