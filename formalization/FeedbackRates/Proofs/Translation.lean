module

public import FeedbackRates.Proofs.Middle

/-!
# Products converging to translations after completion of letter counts

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Couple
open Real (exp log)
open Pivot Tri
variable {A : Family 2 d} {a b i j : Fin d} {X Y w v : Word 2} {l x y : Vec d}
  {P Q : Mat d} {p q t s u : ℝ}

variable {u v : ℕ → ℕ}

/-- The order of the four pieces is the order in which they act. -/
def sandwich (X Y P R : Word 2) (u v : ℕ) :=
  R ++ (repeatWord Y v ++ (P ++ repeatWord X u))

theorem sandwich_D (h : upper A) (a b : Fin d) (X Y P R : Word 2) (u v : ℕ) :
    D A a b (sandwich X Y P R u v) =
      D A a b X^u * D A a b P * D A a b Y^v * D A a b R := by
  simp only [sandwich,append h,(multiplicity h _ _ _ _).1]

theorem sandwich_ratio (h : upper A) (a b : Fin d) (X Y P R : Word 2) (u v : ℕ) :
    ratio A a b (sandwich X Y P R u v) =
      ratio A a b X^u * ratio A a b Y^v * (ratio A a b P * ratio A a b R) := by
  simp only [sandwich,ratio_append h,(multiplicity h _ _ _ _).2.1]
  ring

theorem sandwich_g (h : upper A) (a b : Fin d) (X Y P R : Word 2) (u v : ℕ) :
    factor A b (sandwich X Y P R u v) =
      factor A b X^u * factor A b Y^v * (factor A b P * factor A b R) := by
  simp only [sandwich,factor_append h,(multiplicity h a _ _ _).2.2]
  ring

def shifted (a b : Fin d) (y : Vec d) (s t : ℝ) :=
  Matrix.vecMulVec (s • axis a + y) (axis b) + t • E a

theorem translates [NeZero d] (z : Data A a b X Y l x) (t : Times A a b X Y u v) :
    ∃ y : Vec d, y a = 0 ∧ y b = 1 ∧ ∀ P R : Word 2,
      realized (family A a b X u) ((factor A b P * factor A b R) •
        shifted a b y (pairing A a b l x P) (ratio A a b P * ratio A a b R)) := by
  obtain ⟨y,h,f,c⟩ := expanding_limit z
  refine ⟨y,h,f,fun P R => ⟨fun j => sandwich X Y P R (u j) (v j),?_⟩⟩
  have first_part := (((c.comp t.left).mul_const (D A a b P)).mul
    (z.follow_lim.comp t.right)).mul_const (D A a b R)
  rw [product_limit z] at first_part
  have g := t.size.mul_const (factor A b P * factor A b R)
  have q : Tendsto (fun j => (ratio A a b X ^ u j)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans z.high).le)
        (inv_lt_one_of_one_lt₀ z.high)).comp t.left
  have s := ((q.const_sub 1).mul (t.back.mul_const (ratio A a b P * ratio A a b R))).smul_const (E a)
  have r := g.smul (first_part.add s)
  simp only [family_prod z.tri z.high,sandwich_D z.tri,sandwich_ratio z.tri,
    sandwich_g z.tri a,← Matrix.mul_assoc,shifted]
  simpa only [Function.comp_def,sub_zero,one_mul] using r

theorem shifted_apply (a b : Fin d) (y w : Vec d) (s : ℝ) :
    (shifted a b y s 1).mulVec w = (w a + s*w b) • axis a + w b • y := by
  rw [shifted,one_smul,Matrix.add_mulVec,pair_col,axis_coord,E_col,smul_add,smul_smul,
    add_smul,mul_comm s]
  abel

theorem pure [NeZero d] (z : Data A a b X Y l x) (t : Times A a b X Y u v)
    {M : Set (Vec d)} (closed : IsClosed M)
    (b' : ∀ P, realized (family A a b X u) P → MapsTo P.mulVec M M) :
    ∃ y : Vec d, y a = 0 ∧ y b = 1 ∧ ∀ P : Word 2, ∀ w ∈ M,
      (w a + pairing A a b l x P * w b) • axis a + w b • y ∈ M := by
  obtain ⟨y,p,q,e⟩ := translates z t
  refine ⟨y,p,q,fun P w m => ?_⟩
  obtain ⟨R,p',q'⟩ := complete_ratio z t P
  have h := q'.smul ((tendsto_const_nhds (x := Matrix.vecMulVec
    (pairing A a b l x P • axis a + y) (axis b))).add (p'.smul_const (E a)))
  rw [one_smul] at h
  rw [← shifted_apply]
  exact closed.mem_of_tendsto (apply_lim h (tendsto_const_nhds (x := w)))
    (Eventually.of_forall fun n => b' _ (e P (R n)) m)

end Couple
end FeedbackProof
end
