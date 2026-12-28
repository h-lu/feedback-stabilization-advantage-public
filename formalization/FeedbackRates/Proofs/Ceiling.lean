module

public import FeedbackRates.Proofs.Regroup
public import FeedbackRates.Proofs.Attainment
public import FeedbackRates.Proofs.TaggedModes

/-!
# A rational triangular block close to the endpoint and a scalar floor

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Direct
open Block
variable {A : Family m d} {B : Family m k} {P : Mat d} {Q : Mat k} {x : Vec d} {y : Vec k} {s : ℝ}

theorem choose_triangular {c : ℝ} (hm : 2 ≤ m) (h : 1 / (m : ℝ) < c) :
    ∃ A : Family m 2, Function.Injective A ∧ rational A ∧ regular A ∧ upper A ∧
      L A = 1 ∧ F A < c := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hc : 0 < c := (one_div_pos.mpr hm').trans h
  have z := (prove_range m 2 (by omega) (by decide)).2 hm le_rfl
  have g : (m : ℝ) ∈ closure (values m 2
      (fun A => rational A ∧ regular A ∧ upper A ∧ L A = 1)) := by
    rw [z.2.2.2]
    exact ⟨by exact_mod_cast (by omega : 1 ≤ m),le_rfl⟩
  obtain ⟨_,a,A,i,⟨r,v,u,l⟩,p,rfl⟩ := mem_closure_iff.mp g (Ioi (1/c))
    isOpen_Ioi ((one_div_lt hm' hc).mp h)
  have b : 0 < F A := ((prove_strictEndpoint _ _ (by omega) (by decide) A).2.1 p).1
  rw [mem_Ioi,l,one_div_lt hc (by positivity),one_div_one_div] at a
  exact ⟨A,i,r,v,u,l,a⟩

variable [NeZero m] {T : Family 2 d}

theorem select_onto (hm : 2 ≤ m) : Function.Surjective (select (m := m)) := by
  intro i
  fin_cases i
  · exact ⟨0,by simp [select]⟩
  exact ⟨⟨1,hm⟩,by simp [select,Fin.ext_iff]⟩

theorem select_put (T : Family 2 d) {u : Slot 2 d} (h : u.1 = 0) (t : ℝ) :
    put T u t ∘ (select (m := m)) = put (T ∘ select) (0,u.2) t := by
  rcases u with ⟨i,j,l⟩
  change i = 0 at h
  subst i
  funext a
  ext b c
  by_cases e : a = 0 <;> simp [put,select,e]

def assembly (T : Family 2 d) (B : Family m k) (c : ℚ) (p : ℕ) :=
  extend (extend (pair (T ∘ select) B) (fun _ (_ : Fin 1) => (c:ℝ)))
    (fun _ (_ : Fin p) => 0)

theorem assembly_put (T : Family 2 d) (B : Family m k) (c : ℚ) (p : ℕ) {u : Slot 2 d}
    (h : u.1 = 0) : ∃ z, ∀ t, assembly (put T u t) B c p = put (assembly T B c p) z t := by
  refine ⟨(0,((u.2.1.castAdd k).castAdd 1).castAdd p,
    ((u.2.2.castAdd k).castAdd 1).castAdd p),fun t => ?_⟩
  rw [assembly,select_put T h,pair_put,put_extend,put_extend]
  rfl

theorem assembly_inj (T : Family 2 d) (h : Function.Injective B) (c : ℚ) (p : ℕ) :
    Function.Injective (assembly T B c p) :=
  injective_extend (injective_extend (pair_inj _ h) _) _

theorem assembly_rat (a : integral T) (b : rational B) (c : ℚ) (p : ℕ) :
    rational (assembly T B c p) :=
  rational_extend (rational_extend (pair_rat (fun i => Eff.int_rat a (select i)) b)
    (fun _ _ => ⟨c,rfl⟩)) (fun _ _ => ⟨0,by simp⟩)


variable [NeZero d] [NeZero k] {c : ℚ} {n : ℕ}

omit [NeZero d] in
theorem assembled (b : Bool) (T : Family 2 d) (B : Family m k) (hc : 0 < (c : ℝ)) (p : ℕ) :
    radius b (assembly T B c p) = max (radius b (pair (T ∘ select) B)) c := by
  rw [assembly,Hierarchy.zero_pad,single b _ hc]

theorem dormant (hm : 2 ≤ m) (p : ℕ) (j : T 0 ^ 2 = T 0) (q : T 1 ^ n = 1)
    (hn : 0 < n) (u : upper B) (l : L B = 1) (b : F B < c)
    (hc : 0 < (c : ℝ)) (h : (c : ℝ) < 1) (a : integral T) (i : lattice x)
    (e : ℕ) (v : halt e ↔ ∃ w : Word 2, w ≠ [] ∧ prod T w = 0)
    (w : ¬ halt e → ∀ w, (prod T w).mulVec x ≠ 0) :
    L (assembly T B c p) = 1 ∧ (halt e → F (assembly T B c p) = c) ∧
      (¬ halt e → F (assembly T B c p) = 1) := by
  have z : L (assembly T B c p) = 1 :=
    (assembled false _ _ hc _).trans (by
      change max (L _) _ = _
      rw [synchronized j q hn u l,max_eq_left h.le])
  refine ⟨z,fun g => ?_,fun g => le_antisymm ((F_le_L _).trans z.le) ?_⟩
  · obtain ⟨t,_,r⟩ := v.mp g
    have sub : Set.range T ⊆ Set.range (T ∘ select (m := m)) := by
      rintro _ ⟨i,rfl⟩
      obtain ⟨o,rfl⟩ := select_onto hm i
      exact ⟨o,rfl⟩
    obtain ⟨s,_,f⟩ := prod_range sub t
    apply (assembled true _ _ hc _).trans
    change max (F _) _ = _
    rw [killF _ (f.trans r),max_eq_right b.le]
  have a' : 1 ≤ F (T ∘ select (m := m)) := by
    apply away (x := x) pi_norm zero_lt_one zero_lt_one
    intro t
    simp only [one_pow,one_mul,← prod_map]
    exact le_of_not_gt (fun r => w g _ (small_lattice (lattice_prod a i _) r))
  exact (a'.trans ((le_max_left _ _).trans (lower _ B).1)).trans
    ((le_max_left _ _).trans (assembled true _ _ hc _).ge)

end Direct
end FeedbackProof
end
