module

public import FeedbackRates.Arithmetic.Statement
public import FeedbackRates.Proofs.LogReductions
public import FeedbackRates.Proofs.RegisteredRigidity

/-!
# Feedback rates · Arithmetic

Haibo Lu, *When does state feedback improve the rate of a linear switched system?*
Proofs for the frozen R3 statements.
Generated from Statement.lean. Original Lean source licensed under Apache-2.0.
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace Feedback
variable {m d k : ℕ}

/-- Proposition 7.4. A computable list of at most k queries, or immediate rejection.
A single scalar and determinant modulus one suffice in the reverse direction. -/
theorem logReductions :
  (∃ f : BlockInput → Option (List Query), Computable f ∧ ∀ x, lineData x →
    match f x with
    | none => ¬ blockStrict x
    | some qs => qs.length ≤ x.2.length ∧ (∀ q ∈ qs, queryData q) ∧
        (blockStrict x ↔ ∀ q ∈ qs, lessLog q)) ∧
  ∃ g : Query → BlockInput, Computable g ∧ ∀ q, queryData q →
    lineData (g q) ∧ (g q).2.length = 1 ∧ unimod (plane (g q).1) ∧
      (lessLog q ↔ blockStrict (g q)) := by
  exact FeedbackProof.prove_logReductions

/-- Corollary 7.5. The arithmetic rigidity needed for exact tie detection.
Four exponentials is a proof dependency, with no extra assumption here. -/
theorem logRigidity :
  ∀ x y u v : ℚ, 1 < x → 1 < y → 1 < u → 1 < v →
    Real.log u / Real.log x = Real.log v / Real.log y →
    Irrational (Real.log u / Real.log x) → ∃ q : ℚ, Real.log x / Real.log y = q := by
  exact FeedbackProof.prove_logRigidity

/-- Corollary 7.5. Exact decisions for the planar and augmented invariant-line classes. -/
theorem lineAlgorithm :
  decides queryData lessLog ∧
  decides queryData (fun q => Real.log (rat q.2.2.1) / Real.log (rat q.1) =
    Real.log (rat q.2.2.2) / Real.log (rat q.2.1)) ∧
  decides (fun z => invPair z ∧ commonLine (plane z)) planeStrict ∧
  decides lineData blockStrict ∧
  decides lineData (fun x => F (extend (plane x.1) (extras x)) = L (extend (plane x.1) (extras x))) := by
  exact FeedbackProof.prove_lineAlgorithm

end Feedback
end
