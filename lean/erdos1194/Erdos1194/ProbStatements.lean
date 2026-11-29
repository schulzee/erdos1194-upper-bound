import Erdos1194.Statements
import ErdosProblems.Erdos207.FiniteRealExpectation

/-!
# Erdős 1194, upper side: the probabilistic statements of milestone M3

The sample space is `{c // c ∈ D.Cand} → Bool` with the product law of independent bits
(`Erdos207.FiniteLaw.independentBits` of the reference library; finite sums, no measure theory).
This file contains definitions and statements only.
-/

namespace Erdos1194Log

open Finset Erdos207
open scoped NNReal

noncomputable section

/-- The keep probability `p = D₀ / W`, cut at 1 (for `N ≥ N*` the cut has no effect). -/
def StageData.keepProb (D : StageData) (θ : ℝ) : ℝ≥0 := min 1 (Real.toNNReal (D.D0 θ / D.W))

/-- The law of the random thinning: every candidate is kept independently with probability `p`. -/
def StageData.thinLaw (D : StageData) (θ : ℝ) : FiniteLaw ({c // c ∈ D.Cand} → Bool) :=
  FiniteLaw.independentBits (fun _ => D.keepProb θ) (fun _ => min_le_left _ _)

/-- The set `Ω′` of kept candidates of an outcome. -/
def StageData.kept (D : StageData) (ω : {c // c ∈ D.Cand} → Bool) : Finset (ℤ × ℤ) :=
  (FiniteLaw.selectedByBits ω).map (Function.Embedding.subtype _)

/-- T4.  Lemma 4 (with the new items (h), (i)): the thinned system is good with probability
at least `3/4`. -/
def Lemma4 (T : ThinParams) (σ : ℝ) : Prop :=
  ∀ C₁ : ℝ, 0 < C₁ → ∃ Nstar : ℕ, ∀ D : StageData, D.Hyp C₁ Nstar σ → D.I.Nonempty →
    (3 / 4 : ℝ) ≤ ((D.thinLaw T.θ).probability (fun ω => D.ThinnedGood T (D.kept ω)) : ℝ≥0)

/-- T5.  Lemma 5: with probability at least `3/4`, Lemma 4(a) holds and the increment of the
invariant is at most `N^τ` for the random set that contains the block. -/
def Lemma5 (T : ThinParams) (σ τ : ℝ) : Prop :=
  ∀ C₁ : ℝ, 0 < C₁ → ∃ Nstar : ℕ, ∀ D : StageData, D.Hyp C₁ Nstar σ → D.I.Nonempty →
    (3 / 4 : ℝ) ≤ ((D.thinLaw T.θ).probability (fun ω =>
      (∀ d ∈ D.I, D.D0 T.θ / 2 ≤ (((D.kept ω).filter (fun c => c.1 = d)).card : ℝ) ∧
        (((D.kept ω).filter (fun c => c.1 = d)).card : ℝ) ≤ 2 * D.D0 T.θ) ∧
      ∀ u : ℤ, u ≠ 0 →
        (rep (D.A ∪ (pts (D.kept ω)).image (fun b => b + D.L)) u : ℝ) ≤
          rep D.A u + (D.N : ℝ) ^ τ) : ℝ≥0)

end

end Erdos1194Log
