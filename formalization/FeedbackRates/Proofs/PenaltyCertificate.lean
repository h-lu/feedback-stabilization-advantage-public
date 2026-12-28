module

public import FeedbackRates.Proofs.DirectionalSearch
public import FeedbackRates.Proofs.Penalty

/-!
# Finite rational certificates for the penalty criterion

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

def good (m : ℕ) (M : ℕ → Mat 2) (δ : ℚ) (k : ℕ) :=
  0 < δ ∧ δ < 1 ∧ passes m k M (fun _ => δ)

theorem good_cover {M : ℕ → Mat 2} {δ : ℚ} (u : good m M δ k) :
    ∀ x, eucl x = 1 → ∃ w : Word m, w ≠ [] ∧ w.length ≤ k ∧
      eucl ((prod (letters m M) w).mulVec x) ≤ δ := by
  intro x hx
  obtain ⟨w,b,l,p⟩ := (passes_iff _ _ _ _).mp u.2.2 x hx
  exact ⟨w,b,l,p.le⟩

theorem contracts_good (hm : 0 < m) (M : ℕ → Mat 2) :
    F (letters m M) < 1 ↔ ∃ δ k, good m M δ k := by
  let : NeZero m := ⟨hm.ne'⟩
  constructor
  · intro h
    obtain ⟨s,p,k,_,b⟩ := cover_small eucl_norm zero_lt_one (F_contract eucl_norm h)
    obtain ⟨δ,a,c⟩ := exists_rat_btwn p.2
    refine ⟨δ,k,Rat.cast_pos.mp (p.1.trans a),by exact_mod_cast c,(passes_iff _ _ _ _).mpr ?_⟩
    intro x hx
    obtain ⟨w,z,l,u⟩ := b x hx
    exact ⟨w,z,l,u.trans ((pow_le_of_le_one p.1.le p.2.le
      (List.length_pos_iff.mpr z).ne').trans_lt a)⟩
  rintro ⟨δ,k,b⟩
  apply (F_iff eucl_norm zero_lt_one).mpr
  intro x hx
  obtain ⟨w,a,_,l⟩ := good_cover b x hx
  exact ⟨w,a,by rw [one_pow]; exact l.trans_lt (by exact_mod_cast b.2.1)⟩

theorem semi_good {δ : X → ℚ} (cn : Computable n) (h : LettersOK D M)
    (a : Computable δ) (ck : Computable k') :
    Semi D fun x => good (n x) (M x) (δ x) (k' x) := by
  apply (semi_of_comp (qLt (const 0) a)).guarded
  apply (semi_of_comp (qLt a (const 1))).and
  exact semi_passes cn ck (h.comp Computable.id (fun _ b => b.1))
    (rational_both (a.comp fst)) (fun _ b _ => (Rat.cast_pos.mpr b.2).le)

theorem semi_contract (cn : Computable n) (pn : ∀ x, D x → 0 < n x) (h : LettersOK D M) :
    Semi D fun x => F (letters (n x) (M x)) < 1 := by
  refine Semi.iff (p := fun x => ∃ δ k, good (n x) (M x) δ k) ?_
    (fun _ b => (contracts_good (pn _ b) _).symm)
  apply semi_Q
  apply semi_exists
  exact semi_good (cn.comp (fst.comp fst)) (h.comp (fst.comp fst) (fun _ => id))
    (snd.comp fst) snd

def enough (m : ℕ) (C : ℕ → ℝ) (δ : ℚ) (k d : ℕ) :=
  0 < d ∧ ∀ i < m, 4*k*|C i| < d*(1-(δ:ℝ))

def cheap (M : ℕ → Mat 2) (C : ℕ → ℝ) (q : ℝ) (d : ℕ) (w : Letters) :=
  op eucl (times M w) < exp ((q*w.length - totalCost C w) / d)

theorem cheap_iff {M : ℕ → Mat 2} (g : unimod (letters m M))
    (C : ℕ → ℝ) (q : ℝ) (pd : 0 < d) (w : Word m) (nw : w ≠ []) :
    cheap M C q d (spell w) ↔
      (cost (prices m C) w + d * distortion (letters m M) w) / w.length < q := by
  rw [cheap,times_eq,total_eq,← Real.log_lt_iff_lt_exp (op_pos g w),
    lt_div_iff₀ (by exact_mod_cast pd : (0:ℝ) < d),div_lt_iff₀ (length_pos nw)]
  simp only [spell,List.length_map,distortion]
  constructor <;> intro <;> linarith

theorem penalty_value {M : ℕ → Mat 2} {C : ℕ → ℝ} {δ : ℚ} (hm : 0 < m)
    (g : unimod (letters m M)) (u : good m M δ k) (b : enough m C δ k d) (q : ℝ) :
    H (letters m M) (prices m C) < (q:EReal) ↔
      ∃ j, ∃ w ∈ catalog m j, cheap M C q d w := by
  have a : (δ:ℝ) < 1 := by exact_mod_cast u.2.1
  have e := prove_penalty m hm _ g k δ (Rat.cast_pos.mpr u.1).le a (good_cover u) (prices m C) d
    (fun i => by rw [div_mul_eq_mul_div]; exact ((div_lt_iff₀ (sub_pos.mpr a)).mpr
      (b.2 i i.isLt)).le)
  rw [e,sInf_lt_iff]
  constructor
  · rintro ⟨_,⟨w,n,rfl⟩,c⟩
    exact ⟨w.length,spell w,(catalog_iff _ _ _).mpr ⟨w,n,le_rfl,rfl⟩,
      (cheap_iff g C q b.1 w n).mpr (EReal.coe_lt_coe_iff.mp c)⟩
  rintro ⟨j,l,hl,c⟩
  obtain ⟨w,n,_,rfl⟩ := (catalog_iff _ _ _).mp hl
  exact ⟨_,⟨w,n,rfl⟩,EReal.coe_lt_coe ((cheap_iff g C q b.1 w n).mp c)⟩

theorem enough_exists {M : ℕ → Mat 2} {δ : ℚ} (hm : 0 < m) (u : good m M δ k) (C : ℕ → ℝ) :
    ∃ d, enough m C δ k d := by
  let V (i : Fin m) := 4*k*|C i|/(1-(δ:ℝ))
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image V Finset.univ_nonempty
  obtain ⟨d,l⟩ := exists_nat_gt (max 0 (V i))
  refine ⟨d,by exact_mod_cast (le_max_left _ _).trans_lt l,fun j hj => ?_⟩
  have p : (δ:ℝ) < 1 := by exact_mod_cast u.2.1
  exact (div_lt_iff₀ (sub_pos.mpr p)).mp ((hi ⟨j,hj⟩
    (Finset.mem_univ _)).trans_lt ((le_max_right _ _).trans_lt l))

end Cut
end FeedbackProof
end
