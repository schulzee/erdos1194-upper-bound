import Erdos1194.Skeleton

/-!
# Erdős Problem 1194, upper side: the final theorem

There is a perfect difference set `A` of positive integers with `a_n ≤ C · n^3 / log n` for all
`n ≥ 2`, where `a_n` is the larger element of the unique pair of `A` with difference `n`.

This file has: (1) the definitions of the statement, copied from the formal-conjectures file
`FormalConjectures/ErdosProblems/1194.lean` (and the file that it uses), with a kernel check that
the copies are the imported definitions; (2) the final theorem in these definitions; (3) the same
theorem with every definition unfolded (no project definition and no formal-conjectures
definition in the statement).
-/

namespace Erdos1194Final

/- ## 1. The definitions (verbatim copies, for the reader) -/

/-- Copy of `IsPerfectDifferenceSet` (`FormalConjecturesForMathlib/Data/ZMod/PerfectDifferenceSet.lean`):
the map `(a, b) ↦ a - b` from the pairs of distinct elements of `D` to the non-zero elements of
`ZMod n` is a bijection.  For `n = 0`, `ZMod 0 = ℤ`. -/
def IsPerfectDifferenceSet' (D : Set ℕ) (n : ℕ) : Prop :=
  D.offDiag.BijOn (fun (a, b) => (a - b : ZMod n)) {x : ZMod n | x ≠ 0}

/-- Copy of `Erdos1194.IsPerfectDifferenceSetInt`: a set of positive integers such that every
non-zero integer is `a - b` for exactly one pair `(a, b)` of distinct elements. -/
def IsPerfectDifferenceSetInt' (A : Set ℕ) : Prop :=
  0 ∉ A ∧ IsPerfectDifferenceSet' A 0

/-- Copy of `Erdos1194.IsLargerElement`: `a` is the larger element of a representation
`n = a - b` with `a, b ∈ A`. -/
def IsLargerElement' (A : Set ℕ) (n a : ℕ) : Prop :=
  a ∈ A ∧ ∃ b ∈ A, a = b + n

/-- The copies are the definitions of the formal-conjectures files (checked by the kernel). -/
theorem defs_agree :
    @IsPerfectDifferenceSet' = @IsPerfectDifferenceSet ∧
    @IsPerfectDifferenceSetInt' = @Erdos1194.IsPerfectDifferenceSetInt ∧
    @IsLargerElement' = @Erdos1194.IsLargerElement :=
  ⟨rfl, rfl, rfl⟩

/- ## 2. The final theorem, in the vocabulary of formal-conjectures

The formal-conjectures file has the variant
`erdos_1194.variants.greedy_upper_bound :
   ∃ A : Set ℕ, IsPerfectDifferenceSetInt A ∧ ∃ C : ℝ, ∀ n : ℕ, 0 < n →
     ∀ a, IsLargerElement A n a → (a : ℝ) ≤ C * (n : ℝ) ^ 3`.
The theorem below has the same shape, with `2 ≤ n` and the bound divided by `Real.log n`. -/

/-- **Erdős 1194, upper side.**  A perfect difference set of positive integers with
`a_n ≤ C · n^3 / log n` for every `n ≥ 2`. -/
theorem erdos_1194_upper_log :
    ∃ A : Set ℕ, Erdos1194.IsPerfectDifferenceSetInt A ∧ ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
      ∀ a, Erdos1194.IsLargerElement A n a → (a : ℝ) ≤ C * (n : ℝ) ^ 3 / Real.log n :=
  Erdos1194Log.erdos_1194_upper_log

/- ## 3. The same theorem with all definitions unfolded -/

/-- The final theorem in elementary terms: `A` is a set of natural numbers without `0`; every
non-zero integer `m` is `a - b` for exactly one pair `(a, b)` of elements of `A`; and there is one
real constant `C` such that for every `n ≥ 2` and all `a, b ∈ A` with `a = b + n`:
`a ≤ C · n^3 / log n` (real division, natural logarithm). -/
theorem erdos_1194_upper_log_elementary :
    ∃ A : Set ℕ, 0 ∉ A ∧
      (∀ m : ℤ, m ≠ 0 → ∃! p : ℕ × ℕ, p.1 ∈ A ∧ p.2 ∈ A ∧ (p.1 : ℤ) - (p.2 : ℤ) = m) ∧
      ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ a b : ℕ, a ∈ A → b ∈ A → a = b + n →
        (a : ℝ) ≤ C * (n : ℝ) ^ 3 / Real.log n := by
  obtain ⟨A, ⟨h0, hbij⟩, C, hC⟩ := erdos_1194_upper_log
  refine ⟨A, h0, ?_, C, fun n hn a b ha hb hab => hC n hn a ⟨ha, b, hb, hab⟩⟩
  intro m hm
  obtain ⟨⟨a, b⟩, hp, hpm⟩ := hbij.surjOn (show (m : ZMod 0) ∈ {x : ZMod 0 | x ≠ 0} from hm)
  have hpm' : ((a : ℤ) - (b : ℤ)) = m := hpm
  obtain ⟨ha, hb, -⟩ := Set.mem_offDiag.1 hp
  refine ⟨(a, b), ⟨ha, hb, hpm'⟩, ?_⟩
  rintro ⟨c, d⟩ ⟨hc, hd, hcd⟩
  have hcd' : ((c : ℤ) - (d : ℤ)) = m := hcd
  have hne : c ≠ d := by
    rintro rfl
    exact hm (by rw [← hcd']; simp)
  have hq : (c, d) ∈ A.offDiag := Set.mem_offDiag.2 ⟨hc, hd, hne⟩
  have heq : ((c : ℤ) - (d : ℤ)) = (a : ℤ) - (b : ℤ) := by rw [hcd', hpm']
  exact hbij.injOn hq hp heq

end Erdos1194Final
