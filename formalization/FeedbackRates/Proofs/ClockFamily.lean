module

public import FeedbackRates.Proofs.ClockSamples

/-!
# A single algebraic matrix and a large family of conjugates with separated numerical ranks

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Clock
open Matrix Estimate Window Window.Fourier
variable {B K Y R δ σ ρ : ℝ} {u v : ℂ}

variable {X M N U V : Matrix (Fin n) (Fin n) ℂ}

variable {g : G} {c : Fin n} {h h' : ι → Fin n} {H : Subgroup G}

variable {f τ : G} {Z W : Matrix (Fin n) (Fin n) A}

def distinguishes (F : Family H n D r) (Z : Matrix (Fin n) (Fin n) A)
    (m : ℕ) (σ : ℝ) : Prop :=
  ∀ i j, (i = j → small (conjugate Z (F.move i j)) (allowance n m) (exp (-(σ*n)))) ∧
    (i ≠ j → ∀ k, small (conjugate Z (F.move i j)) k (exp (-(σ*n))) →
      n ≤ k + allowance n m)

theorem separates_family {q : Shape ι} (p : 0 < n) (a : (z:ℂ) = primitive n)
    (u : marked n t r) (b : resolves q n z r m σ) (l : faces n z g c)
    (F : Family H n D r) : distinguishes F (pair q n z r c g g) m σ := by
  intro i j
  have e := F.preserves i j
  have d := b _ _ _ (l.mult p a e) (l.mult p a (cycl_mirror e))
  rw [same_mirror p e u g,F.square u] at d
  simp only [pair_at]
  exact d

theorem distinguishes.large (F : Family H n D r) (s : distinguishes F Z m σ)
    {i j : Samples ι D n} (b : i ≠ j) :
    n ≤ Z.rank + allowance n m := by
  rw [← conjugate_rank Z (F.move i j)]
  exact (s i j).2 b _ ⟨_,le_rfl,fun _ _ => by rw [sub_self,norm_zero]; positivity⟩

theorem different_samples (a : 0 < D) (h : 2*(2*D) ≤ n) (q : Shape ι) :
    ∃ i j : Samples ι D n, i ≠ j := by
  have b := (Nat.le_div_iff_mul_le (by positivity : 0 < 2*D)).mpr h
  exact ⟨fun _ => ⟨0,by omega⟩,fun _ => ⟨1,by omega⟩,fun e =>
    Nat.zero_ne_one (congrArg (fun i : Samples ι D n => (i q.a).val) e)⟩

theorem large_orbit (q : Shape ι) [Fintype ι] (v : covers q)
    (p : ∀ i, rationalExp (t i)) (u : LinearIndependent ℚ t)
    (e : q.quad t = 0) (m : ℕ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ (H : Subgroup G) [H.FiniteIndex],
      ∃ D : ℕ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
        ∃ (z : A) (r : ι → A) (F : Family H n D r),
          (z:ℂ) = primitive n ∧ marked n t r ∧
          ∀ (g : G) (c : Fin n), faces n z g c →
            controlled (pair q n z r c g g) (16*log n) ∧
            n ≤ (pair q n z r c g g).rank + allowance n m ∧
            distinguishes F (pair q n z r c g g) m σ := by
  obtain ⟨σ,l,b⟩ := resolves_of_zero q v p u e m
  refine ⟨σ,l,fun H _ => ?_⟩
  obtain ⟨D,d,f⟩ := family (H:=H) p u
  refine ⟨D,d,?_⟩
  filter_upwards [b,eventually_gt_atTop 0,eventually_ge_atTop (2*(2*D)),pair_cost q p]
    with n h y w a
  obtain ⟨z,s,_⟩ := primitive_lift y
  obtain ⟨r,j⟩ := marking y p
  obtain ⟨F⟩ := f y j
  refine ⟨z,r,F,s,j,fun g c r => ?_⟩
  obtain ⟨i,j',b'⟩ := different_samples d w q
  have t := separates_family y s j (h s j) r F
  exact ⟨a s j _ _ _,t.large _ b',t⟩

end Clock

end Kummer
end FeedbackProof
end
