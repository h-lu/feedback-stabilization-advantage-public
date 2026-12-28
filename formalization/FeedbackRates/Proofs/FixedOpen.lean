module

public import FeedbackRates.Proofs.Ceiling

/-!
# Completeness for a single integer slot with fixed open-loop rate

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

open Eff Computable

theorem semi_one : REPred (fun z => valid z ∧ F (read z) < 1) := by
  simpa only [id_eq,Rat.cast_one,radius,↓reduceIte] using
    LinearTest.re_cut true (Computable.id (α := Input)) (Computable.const 1)

theorem fixed_equiv {c : ℚ} {z : Input} (h : c < 1) (b : fixedPromise m d c z) :
    (valid z ∧ F (read z) < 1) ↔ fast c z := by
  have h' : (c:ℝ) < 1 := by exact_mod_cast h
  exact ⟨fun a => b.2.2.resolve_right a.2.ne, fun a => ⟨b.1.1,(show F (read z) = c from a).trans_lt h'⟩⟩

theorem classify {c : ℚ} {f : ℕ → Input} (h : c < 1) (cf : Computable f)
    (a : ∀ e, fixedPromise m d c (f e) ∧ (halt e → F (read (f e)) = c) ∧
      (¬ halt e → F (read (f e)) = 1)) :
    complete REPred REPred (fixedPromise m d c) (fast c) ∧
    complete REPred REPred (fun z => shape m d z ∧ L (read z) = 1) strict ∧
    ∀ D : Input → Prop, (∀ e, D (f e)) →
      complete REPred REPred (fun z => D z ∧ fixedPromise m d c z) (fast c) := by
  have b (e : ℕ) : halt e ↔ fast c (f e) := by
    refine ⟨(a e).2.1,fun z => by_contra fun q => ?_⟩
    exact ((fixed_equiv h (a e).1).mpr z).2.ne ((a e).2.2 q)
  have j (z : Input) (x : shape m d z) (y : L (read z) = 1) :
      (valid z ∧ F (read z) < 1) ↔ strict z := by simp [strict,x.1,y]
  exact ⟨⟨⟨_,semi_one,fun _ => fixed_equiv h⟩,
        hard_by halt_hard cf (fun e => ⟨(a e).1,b e⟩)⟩,
    ⟨⟨_,semi_one,fun z t => j z t.1 t.2⟩,
      hard_by halt_hard cf (fun e => ⟨⟨(a e).1.1,(a e).1.2.1⟩,
        ((b e).trans (fixed_equiv h (a e).1).symm).trans (j _ (a e).1.1 (a e).1.2.1)⟩)⟩,
    fun D r => ⟨⟨_,semi_one,fun _ t => fixed_equiv h t.2⟩,
      hard_by halt_hard cf (fun e => ⟨⟨r e,(a e).1⟩,b e⟩)⟩⟩

theorem sample (hm : 2 ≤ m) : ∃ c, admissible m c := by
  have a : 1 < (m:ℚ) := by exact_mod_cast (by omega : 1 < m)
  exact exists_between ((div_lt_iff₀ (zero_lt_one.trans a)).mpr (by simpa))

end Direct

open Direct Eff

theorem prove_fixedL :
  ∃ D : ℕ, 0 < D ∧ ∀ (d m : ℕ), D ≤ d → 2 ≤ m →
    complete REPred REPred (fun z => shape m d z ∧ L (read z) = 1) strict ∧
    ∀ c : ℚ, admissible m c → fixedHardness m d c := by
  obtain ⟨k,Q,u,v,b,a,g,o,x,i,r⟩ := prove_idleCode
  refine ⟨3*(k-1)+3,by omega,fun d m hd hm => ?_⟩
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hd
  have : NeZero m := ⟨by omega⟩
  have : NeZero (3*(k-1)) := ⟨by omega⟩
  suffices ∀ c : ℚ, admissible m c →
      complete REPred REPred (fun z => shape m (3*(k-1)+3+p) z ∧ L (read z) = 1) strict ∧
        fixedHardness m (3*(k-1)+3+p) c by
    obtain ⟨c,h⟩ := sample hm
    exact ⟨(this c h).1,fun q t => (this q t).2⟩
  intro c h
  have hc : 1 / (m:ℝ) < c := by simpa using (Rat.cast_lt (K := ℝ)).mpr h.1
  have pc : 0 < (c:ℝ) := (by positivity : 0 < 1 / (m : ℝ)).trans hc
  obtain ⟨B,j,t,_,s,l,y⟩ := choose_triangular hm hc
  obtain ⟨z,e⟩ := assembly_put Q B c p g
  have rat := assembly_rat a t c p
  obtain ⟨f,cf,w⟩ := entry_record (by omega : 0 < m) (by omega) rat z (Exact.integer o)
  have present (n : ℕ) := w n (by
    rw [← e]
    exact assembly_inj _ j _ _)
  have d (n : ℕ) : fixedPromise m (3*(k-1)+3+p) c (f n) ∧
      (halt n → F (read (f n)) = c) ∧ (¬ halt n → F (read (f n)) = 1) := by
    obtain ⟨j₀,j₁,j₂,j₃⟩ := r n
    obtain ⟨a',b',c'⟩ := dormant hm p j₀ j₁ (by omega) s l y pc (by exact_mod_cast h.2)
      (integral_put a _ ⟨_,rfl⟩) i n j₂ j₃
    obtain ⟨fp,lp⟩ := same_rates (present n)
    rw [← e] at fp lp
    refine ⟨⟨same_shape (present n),lp.trans a',?_⟩,
      fun q => fp.trans (b' q),fun q => fp.trans (c' q)⟩
    exact (Classical.em (halt n)).imp (fun q => fp.trans (b' q)) (fun q => fp.trans (c' q))
  obtain ⟨t₁,t₂,t₃⟩ := classify h.2 cf d
  exact ⟨t₂,t₁,Hierarchy.undecidable t₁.2,_,z,rat,t₃ _ (fun n => ⟨_,present n⟩),
    f,v,cf,o,fun n => ⟨present n,d n⟩⟩

end FeedbackProof
end
