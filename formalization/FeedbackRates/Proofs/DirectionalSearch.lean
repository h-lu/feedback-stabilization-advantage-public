module

public import FeedbackRates.Proofs.EffectiveGrid
public import FeedbackRates.Proofs.Directions

/-!
# Semideciding directional covers with a common word for both inequalities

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
variable {M : X → ℕ → Mat 2} {C : X → ℕ → ℝ} {q : X → ℝ} {n k' : X → ℕ}

def passes (m k : ℕ) (M : ℕ → Mat 2) (r : Letters → ℝ) :=
  hits {w | w ∈ catalog m k} (times M) r

theorem passes_iff (m k : ℕ) (M : ℕ → Mat 2) (r : Letters → ℝ) :
    passes m k M r ↔ ∀ x, eucl x = 1 → ∃ w : Word m, w ≠ [] ∧ w.length ≤ k ∧
      eucl ((prod (letters m M) w).mulVec x) < r (spell w) := by
  constructor
  · intro h x hx
    obtain ⟨l,e,u⟩ := h x hx
    obtain ⟨w,b,c,rfl⟩ := (catalog_iff l m k).mp e
    exact ⟨w,b,c,by rwa [times_eq] at u⟩
  intro h x hx
  obtain ⟨w,b,c,u⟩ := h x hx
  exact ⟨spell w,(catalog_iff _ _ _).mpr ⟨w,b,c,rfl⟩,by rwa [times_eq]⟩

theorem some_passes (m : ℕ) (M : ℕ → Mat 2) (r : Letters → ℝ) :
    (∃ k, passes m k M r) ↔ ∀ x, eucl x = 1 → ∃ w : Word m, w ≠ [] ∧
      eucl ((prod (letters m M) w).mulVec x) < r (spell w) := by
  constructor
  · rintro ⟨k,h⟩ x hx
    obtain ⟨w,b,_,u⟩ := (passes_iff _ _ _ _).mp h x hx
    exact ⟨w,b,u⟩
  intro h
  let U (i : {w : Word m // w ≠ []}) :=
    {x | eucl ((prod (letters m M) i.val).mulVec x) < r (spell i.val)}
  have ho (i) : IsOpen (U i) :=
    isOpen_lt (eucl_norm.continuous.comp (continuous_const.matrix_mulVec continuous_id)) continuous_const
  have hs : {x | eucl x = 1} ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨w,hw,bw⟩ := h x hx
    exact mem_iUnion.mpr ⟨⟨w,hw⟩,bw⟩
  obtain ⟨f,hf⟩ := eucl_norm.sphere_compact.elim_finite_subcover U ho hs
  refine ⟨f.sup (fun i => i.val.length),(passes_iff _ _ _ _).mpr fun x hx => ?_⟩
  obtain ⟨i,hi,b⟩ := mem_iUnion₂.mp (hf hx)
  exact ⟨i.val,i.property,Finset.le_sup (f := fun i => i.val.length) hi,b⟩

theorem semi_passes {r : X → Letters → ℝ} (cn : Computable n) (ck : Computable k')
    (h : LettersOK D M) (b : Both (fun x : X × Letters => D x.1) (fun x => r x.1 x.2))
    (p : ∀ x, D x → ∀ w, 0 ≤ r x w) :
    Semi D fun x => passes (n x) (k' x) (M x) (r x) :=
  semi_hits (ccatalog cn ck) h.products b (fun x hx w _ => p x hx w)

def boundK (C : ℕ → ℝ) (q : ℝ) (w : Letters) :=
  min 1 (exp (q * w.length - totalCost C w))

theorem K_passes {M : ℕ → Mat 2} (g : unimod (letters m M)) (C : ℕ → ℝ) (q : ℝ) :
    K (letters m M) (prices m C) < (q:EReal) ↔ ∃ k, passes m k M (boundK C q) := by
  rw [some_passes,K_lt g]
  refine forall_congr' fun x => forall_congr' fun hx => exists_congr fun w => ?_
  have p := dir_pos g hx w
  rw [lowers,boundK,total_eq,lt_min_iff,← Real.log_lt_iff_lt_exp p,← Real.log_lt_log_iff p zero_lt_one, Real.log_one]
  simp only [directional,spell,List.length_map]
  constructor <;> rintro ⟨n,l,b⟩ <;> exact ⟨n,l,by linarith⟩

theorem semi_K (cn : Computable n) (h : LettersOK D M) (b : CostsOK D C)
    (a : Both D q) (g : ∀ x, D x → unimod (letters (n x) (M x))) :
    Semi D fun x => K (letters (n x) (M x)) (prices (n x) (C x)) < (q x:EReal) := by
  have s : Both (fun x : X × Letters => D x.1)
      (fun x => boundK (C x.1) (q x.1) x.2) :=
    Both.one.min ((((a.comp fst (fun _ => id)).mul (Both.nat (len snd))).sub b.total).exponential)
  refine Semi.iff (p := fun x => ∃ k, passes (n x) k (M x) (boundK (C x) (q x)))
    ?_ (fun _ hx => (K_passes (g _ hx) _ _).symm)
  apply semi_exists
  apply semi_passes (by fun_prop) snd (h.comp fst (fun _ => id))
  · exact s.comp (f := fun x : (X × ℕ) × Letters => (x.1.1,x.2)) (by fun_prop) (fun _ => id)
  exact fun _ _ _ => le_min zero_le_one (Real.exp_pos _).le

end Cut
end FeedbackProof
end
