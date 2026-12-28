module

public import FeedbackRates.Proofs.Norms

/-!
# Time order, roots and finite extrema

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {N : Vec d → ℝ} {A : Family m d} {x : Vec d}

@[simp] theorem prod_nil (A : Family m d) : prod A [] = 1 := rfl

@[simp] theorem prod_cons (A : Family m d) (i : Fin m) (w : Word m) :
    prod A (i :: w) = prod A w * A i := by
  simp [prod]

theorem prod_append (A : Family m d) (u v : Word m) :
    prod A (u ++ v) = prod A v * prod A u := by
  simp [prod]

theorem prod_act (A : Family m d) (u v : Word m) (x : Vec d) :
    (prod A (u ++ v)).mulVec x = (prod A v).mulVec ((prod A u).mulVec x) := by
  rw [prod_append, Matrix.mulVec_mulVec]

@[simp] theorem length_first (σ : ℕ → Fin m) (n) : (first σ n).length = n := by
  simp [first]

@[simp] theorem first_zero (σ : ℕ → Fin m) : first σ 0 = [] := rfl

theorem first_succ (σ : ℕ → Fin m) (n) :
    first σ (n+1) = first σ n ++ [σ n] := by
  simp [first, List.range_succ]

theorem first_step (A : Family m d) (σ : ℕ → Fin m) (n) :
    prod A (first σ (n+1)) = A (σ n) * prod A (first σ n) := by
  rw [first_succ, prod_append]
  simp

theorem continuous_prod (w : Word m) : Continuous (fun A : Family m d => prod A w) := by
  induction w with
  | nil => exact continuous_const
  | cons i w ih =>
    simp only [prod_cons]
    exact ih.matrix_mul (continuous_apply i)

theorem continuous_eval (h : IsNorm N) (w : Word m) :
    Continuous (fun z : Family m d × Vec d => N ((prod z.1 w).mulVec z.2)) :=
  h.continuous.comp (((continuous_prod w).comp continuous_fst).matrix_mulVec continuous_snd)

theorem root_nn {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ root n a :=
  Real.rpow_nonneg ha _

theorem root_le_root {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    root n a ≤ root n b := Real.rpow_le_rpow ha hab (by positivity)

theorem root_pow {a : ℝ} {n : ℕ} (ha : 0 ≤ a) (hn : 0 < n) : root n (a^n) = a := by
  rw [root, one_div, Real.pow_rpow_inv_natCast ha hn.ne']

theorem pow_root {a : ℝ} {n : ℕ} (ha : 0 ≤ a) (hn : 0 < n) : (root n a)^n = a := by
  rw [root, one_div, Real.rpow_inv_natCast_pow ha hn.ne']

theorem root_lt {a b : ℝ} {n : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 < n) :
    root n a < b ↔ a < b^n := by
  rw [← pow_lt_pow_iff_left₀ (root_nn ha _) hb hn.ne', pow_root ha hn]

theorem le_root {a b : ℝ} {n : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 < n) :
    b ≤ root n a ↔ b^n ≤ a := le_iff_le_iff_lt_iff_lt.mpr (root_lt ha hb hn)

def words (m n : ℕ) : Finset (Word m) :=
  Finset.univ.image (fun f : Fin n → Fin m => List.ofFn f)

@[simp] theorem mem_words {n : ℕ} {w : Word m} : w ∈ words m n ↔ w.length = n := by
  simp only [words, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f,rfl⟩
    exact List.length_ofFn
  · rintro rfl
    exact ⟨w.get, List.ofFn_get w⟩

theorem words_ne [NeZero m] (n) : (words m n).Nonempty :=
  ⟨List.replicate n 0, mem_words.mpr List.length_replicate⟩

def short (m n : ℕ) : Finset (Word m) :=
  (Finset.range (n+1)).biUnion (words m)

@[simp] theorem mem_short {n : ℕ} {w : Word m} : w ∈ short m n ↔ w.length ≤ n := by
  simp [short]

section
variable [NeZero m]

theorem word_min (f : Word m → ℝ) (n : ℕ) :
    IsLeast {a | ∃ w : Word m, w.length = n ∧ a = f w} ((words m n).inf' (words_ne n) f) := by
  obtain ⟨w,hw,e⟩ := Finset.exists_mem_eq_inf' (words_ne n) f
  refine ⟨⟨w, mem_words.mp hw, e⟩, ?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact Finset.inf'_le f (mem_words.mpr hv)

theorem minOp_least (A : Family m d) (N : Vec d → ℝ) (n : ℕ) :
    IsLeast {a | ∃ w : Word m, w.length = n ∧ a = op N (prod A w)} (minOp A N n) := by
  have h := word_min (fun w => op N (prod A w)) n
  rw [minOp, h.csInf_eq]
  exact h

def reach (A : Family m d) (N : Vec d → ℝ) (n : ℕ) : Vec d → ℝ :=
  (words m n).inf' (words_ne n) fun w x => N ((prod A w).mulVec x)

theorem reach_least (A : Family m d) (N : Vec d → ℝ) (n : ℕ) (x : Vec d) :
    IsLeast {a | ∃ w : Word m, w.length = n ∧ a = N ((prod A w).mulVec x)} (reach A N n x) := by
  rw [reach, Finset.inf'_apply]
  exact word_min _ _

theorem reach_continuous (h : IsNorm N) (n : ℕ) :
    Continuous (fun z : Family m d × Vec d => reach z.1 N n z.2) := by
  have hf := Continuous.finset_inf' (words_ne (m := m) n) (fun w _ => continuous_eval h w)
  simpa only [reach, show (fun z : Family m d × Vec d =>
      ((words m n).inf' (words_ne n) (fun w x => N ((prod z.1 w).mulVec x))) z.2) =
      (words m n).inf' (words_ne n) (fun w z : _ => N ((prod z.1 w).mulVec z.2)) from by
        ext; simp only [Finset.inf'_apply]] using hf

theorem ball_max [NeZero d] (A : Family m d) (h : IsNorm N) (n : ℕ) :
    IsGreatest {a | ∃ x, N x = 1 ∧ a = reach A N n x} (ballRadius A N n) := by
  have hc : Continuous (reach A N n) :=
    (reach_continuous (m := m) h n).comp (f := fun x : Vec d => (A,x))
      (continuous_const.prodMk continuous_id)
  have e := h.max_on hc
  unfold ballRadius
  simp_rw [(reach_least A N n _).csInf_eq]
  exact e

theorem ball_nn [NeZero d] (A : Family m d) (h : IsNorm N) (n : ℕ) :
    0 ≤ ballRadius A N n := by
  obtain ⟨x,_,e⟩ := (ball_max A h n).1
  obtain ⟨w,_,t⟩ := (reach_least A N n x).1
  rw [e,t]
  exact h.nn _

theorem ball_word [NeZero d] (A : Family m d) (h : IsNorm N) (n : ℕ) (hx : N x = 1) :
    ∃ w : Word m, w.length = n ∧ N ((prod A w).mulVec x) ≤ ballRadius A N n := by
  obtain ⟨w,hw,e⟩ := (reach_least A N n x).1
  exact ⟨w,hw,(ball_max A h n).2 ⟨x,hx,e.symm⟩⟩

end

theorem prove_extrema :
  ∀ (m d : ℕ), 0 < m → 0 < d → IsNorm (eucl (d := d)) ∧
    ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
      (∀ P : Mat d, IsGreatest {v | ∃ x, N x = 1 ∧ v = N (P.mulVec x)} (op N P)) ∧
      (∀ w : Word m, w ≠ [] →
        IsGreatest {v | ∃ x, N x = 1 ∧ v = root w.length (N ((prod A w).mulVec x))}
          (root w.length (op N (prod A w)))) ∧
      ∀ n : ℕ,
        IsLeast {v | ∃ w : Word m, w.length = n ∧ v = op N (prod A w)} (minOp A N n) ∧
        (∀ x : Vec d, ∃ v, IsLeast
          {a | ∃ w : Word m, w.length = n ∧ a = N ((prod A w).mulVec x)} v) ∧
        IsGreatest {v | ∃ x, N x = 1 ∧ IsLeast
          {a | ∃ w : Word m, w.length = n ∧ a = N ((prod A w).mulVec x)} v} (ballRadius A N n) := by
  intro m d hm hd
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  refine ⟨eucl_norm, ?_⟩
  intro A N h
  refine ⟨h.op_max, ?_, ?_⟩
  · intro w _
    obtain ⟨x,hx,e⟩ := (h.op_max (prod A w)).1
    refine ⟨⟨x,hx,congrArg _ e⟩, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact root_le_root (h.nn _) ((h.op_max _).2 ⟨y,hy,rfl⟩) _
  · intro n
    refine ⟨minOp_least A N n, fun x => ⟨_,reach_least A N n x⟩, ?_⟩
    have b := ball_max A h n
    obtain ⟨x,hx,e⟩ := b.1
    refine ⟨⟨x,hx,e.symm ▸ reach_least A N n x⟩, ?_⟩
    rintro v ⟨y,hy,hv⟩
    exact b.2 ⟨y,hy,hv.unique (reach_least A N n y)⟩

end FeedbackProof
end
