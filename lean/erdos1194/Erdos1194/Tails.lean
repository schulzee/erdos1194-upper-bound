import Mathlib
import ErdosProblems.Erdos207.FiniteRealExpectation

/-!
# Erdős 1194, upper side: tail bounds in the finite product space (early test T-d; no `sorry`)

Framework: `Erdos207.FiniteLaw.independentBits` of the reference library (product of independent
Bernoulli bits on `I → Bool`; probabilities are finite sums in `ℝ≥0`).

* `chernoff_weighted`: tool B3 / (T1) of the paper, in the form that the paper uses:
  `P(X ≥ e²·μ + b·s) ≤ e^{-s}` for a weighted sum with weights in `[0, b]` and mean at most `μ`.
* `prob_disjoint_family_le`: tool B4 / (T2) of the paper:
  `P(there are t pairwise disjoint members of the family inside the random set) ≤ μ^t / t!`.
-/

namespace Erdos1194Log

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

section Product

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The expectation of a product of functions of the single bits. -/
theorem expectationReal_prod (p : I → ℝ≥0) (hp : ∀ i, p i ≤ 1) (f : I → Bool → ℝ) :
    (independentBits p hp).expectationReal (fun ω => ∏ i, f i (ω i)) =
      ∏ i, ((1 - (p i : ℝ)) * f i false + (p i : ℝ) * f i true) := by
  have h := Fintype.prod_sum
    (fun (i : I) (b : Bool) => ((bernoulliBitMass (p i) b : ℝ≥0) : ℝ) * f i b)
  have e : (independentBits p hp).expectationReal (fun ω => ∏ i, f i (ω i)) =
      ∑ ω : I → Bool, ∏ i, ((bernoulliBitMass (p i) (ω i) : ℝ≥0) : ℝ) * f i (ω i) := by
    unfold expectationReal
    apply Finset.sum_congr rfl
    intro ω _
    rw [independentBits_mass, NNReal.coe_prod, Finset.prod_mul_distrib]
  rw [e, ← h]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  show ((p i : ℝ≥0) : ℝ) * f i true + ((1 - p i : ℝ≥0) : ℝ) * f i false = _
  rw [NNReal.coe_sub (hp i)]
  simp only [NNReal.coe_one]
  ring

/-- The weighted sum `X = Σ a_i · 1[bit i]`. -/
def wsum (a : I → ℝ) (ω : I → Bool) : ℝ := ∑ i, if ω i then a i else 0

theorem exp_le_one_add_two_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ 1 + 2 * x := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg h0]; exact h1)
  have h2 := (abs_le.mp h).2
  nlinarith

/-- The moment generating function of a weighted sum at `1 / b`. -/
theorem mgf_wsum_le (p : I → ℝ≥0) (hp : ∀ i, p i ≤ 1) (a : I → ℝ) (b : ℝ) (hb : 0 < b)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ b) :
    (independentBits p hp).expectationReal (fun ω => Real.exp (wsum a ω / b)) ≤
      Real.exp (2 * (∑ i, a i * (p i : ℝ)) / b) := by
  have e : (fun ω : I → Bool => Real.exp (wsum a ω / b)) =
      fun ω => ∏ i, (fun (i : I) (β : Bool) => if β then Real.exp (a i / b) else 1) i (ω i) := by
    funext ω
    unfold wsum
    rw [Finset.sum_div, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : ω i <;> simp [h]
  rw [e, expectationReal_prod p hp
    (fun (i : I) (β : Bool) => if β then Real.exp (a i / b) else 1)]
  have e2 : 2 * (∑ i, a i * (p i : ℝ)) / b = ∑ i, 2 * (a i * (p i : ℝ)) / b := by
    rw [Finset.mul_sum, Finset.sum_div]
  rw [e2, Real.exp_sum]
  have hterm : ∀ i, 0 ≤ (1 - (p i : ℝ)) * 1 + (p i : ℝ) * Real.exp (a i / b) ∧
      (1 - (p i : ℝ)) * 1 + (p i : ℝ) * Real.exp (a i / b) ≤
        Real.exp (2 * (a i * (p i : ℝ)) / b) := by
    intro i
    have hp0 : (0 : ℝ) ≤ p i := (p i).coe_nonneg
    have hp1 : (p i : ℝ) ≤ 1 := by exact_mod_cast hp i
    have hx0 : 0 ≤ a i / b := div_nonneg (ha i).1 hb.le
    have hx1 : a i / b ≤ 1 := (div_le_one hb).mpr (ha i).2
    have h1 := exp_le_one_add_two_mul hx0 hx1
    have hexp : 0 < Real.exp (a i / b) := Real.exp_pos _
    have h3 : (p i : ℝ) * Real.exp (a i / b) ≤ p i * (1 + 2 * (a i / b)) :=
      mul_le_mul_of_nonneg_left h1 hp0
    have e3 : 2 * (a i * (p i : ℝ)) / b = (p i : ℝ) * (2 * (a i / b)) := by ring
    have h4 := Real.add_one_le_exp (2 * (a i * (p i : ℝ)) / b)
    constructor
    · have : 0 ≤ (p i : ℝ) * Real.exp (a i / b) := mul_nonneg hp0 hexp.le
      linarith
    · rw [e3] at h4 ⊢
      linarith
  apply Finset.prod_le_prod
  · intro i _
    simpa using (hterm i).1
  · intro i _
    simpa using (hterm i).2

/-- Tool B3, (T1) of the paper: `P(X ≥ e²·μ + b·s) ≤ e^{-s}`. -/
theorem chernoff_weighted (p : I → ℝ≥0) (hp : ∀ i, p i ≤ 1) (a : I → ℝ) (b : ℝ) (hb : 0 < b)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ b) (μ s : ℝ) (hμ : ∑ i, a i * (p i : ℝ) ≤ μ) :
    ((independentBits p hp).probability
      (fun ω => Real.exp 2 * μ + b * s ≤ wsum a ω) : ℝ) ≤ Real.exp (-s) := by
  have hmono : (independentBits p hp).probability
        (fun ω => Real.exp 2 * μ + b * s ≤ wsum a ω) ≤
      (independentBits p hp).probability
        (fun ω => Real.exp ((Real.exp 2 * μ + b * s) / b) ≤ Real.exp (wsum a ω / b)) :=
    (independentBits p hp).probability_mono (fun ω h => Real.exp_le_exp.mpr (by gcongr))
  have hmarkov := (independentBits p hp).probability_coe_le_expectationReal_div
    (fun ω => Real.exp (wsum a ω / b)) (Real.exp ((Real.exp 2 * μ + b * s) / b))
    (Real.exp_pos _) (fun ω => (Real.exp_pos _).le)
  have hmgf := mgf_wsum_le p hp a b hb ha
  have hμ0 : 0 ≤ μ :=
    le_trans (Finset.sum_nonneg fun i _ => mul_nonneg (ha i).1 (p i).coe_nonneg) hμ
  have h3 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have h5 : 2 * μ ≤ Real.exp 2 * μ := mul_le_mul_of_nonneg_right h3 hμ0
  calc ((independentBits p hp).probability
        (fun ω => Real.exp 2 * μ + b * s ≤ wsum a ω) : ℝ)
      ≤ ((independentBits p hp).probability
        (fun ω => Real.exp ((Real.exp 2 * μ + b * s) / b) ≤ Real.exp (wsum a ω / b)) : ℝ) := by
        exact_mod_cast hmono
    _ ≤ (independentBits p hp).expectationReal (fun ω => Real.exp (wsum a ω / b)) /
          Real.exp ((Real.exp 2 * μ + b * s) / b) := hmarkov
    _ ≤ Real.exp (2 * (∑ i, a i * (p i : ℝ)) / b) / Real.exp ((Real.exp 2 * μ + b * s) / b) := by
        gcongr
    _ = Real.exp (2 * (∑ i, a i * (p i : ℝ)) / b - (Real.exp 2 * μ + b * s) / b) :=
        (Real.exp_sub _ _).symm
    _ ≤ Real.exp (-s) := by
        apply Real.exp_le_exp.mpr
        rw [← sub_div, div_le_iff₀ hb]
        linarith

end Product

section Disjoint

/-- `(μ + w)^{n+1} ≥ μ^{n+1} + (n+1)·w·μ^n`. -/
theorem add_pow_succ_ge {μ w : ℝ} (hμ : 0 ≤ μ) (hw : 0 ≤ w) (n : ℕ) :
    μ ^ (n + 1) + ((n : ℝ) + 1) * w * μ ^ n ≤ (μ + w) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (μ + w) * (μ ^ (n + 1) + ((n : ℝ) + 1) * w * μ ^ n) ≤
        (μ + w) * (μ + w) ^ (n + 1) := mul_le_mul_of_nonneg_left ih (by positivity)
    have h2 : 0 ≤ ((n : ℝ) + 1) * w ^ 2 * μ ^ n := by positivity
    have e : (μ + w) ^ (n + 1 + 1) = (μ + w) * (μ + w) ^ (n + 1) := by ring
    have e2 : (μ + w) * (μ ^ (n + 1) + ((n : ℝ) + 1) * w * μ ^ n) =
        μ ^ (n + 1 + 1) + ((n : ℝ) + 1 + 1) * w * μ ^ (n + 1) + ((n : ℝ) + 1) * w ^ 2 * μ ^ n := by
      ring
    rw [e]
    push_cast
    linarith

variable {J : Type*} [DecidableEq J]

/-- The elementary symmetric sum of degree `t` of the weights on `S`. -/
def esymmW (w : J → ℝ) (S : Finset J) (t : ℕ) : ℝ := ∑ T ∈ S.powersetCard t, ∏ j ∈ T, w j

/-- `e_t(w) ≤ (Σ w)^t / t!`. -/
theorem esymmW_le (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (S : Finset J) :
    ∀ t : ℕ, esymmW w S t * (t.factorial : ℝ) ≤ (∑ j ∈ S, w j) ^ t := by
  induction S using Finset.induction_on with
  | empty =>
    intro t
    cases t with
    | zero => simp [esymmW]
    | succ t =>
      have h0 : powersetCard (t + 1) (∅ : Finset J) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      simp [esymmW, h0]
  | insert x S hx ih =>
    intro t
    cases t with
    | zero => simp [esymmW]
    | succ t =>
      have hsplit : esymmW w (insert x S) (t + 1) =
          esymmW w S (t + 1) + w x * esymmW w S t := by
        unfold esymmW
        rw [Finset.powersetCard_succ_insert hx, Finset.sum_union, Finset.sum_image]
        · congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro T hT
          have hxT : x ∉ T := fun h => hx ((Finset.mem_powersetCard.mp hT).1 h)
          rw [Finset.prod_insert hxT]
        · intro T hT T' hT' h
          have hxT : x ∉ T := fun h => hx ((Finset.mem_powersetCard.mp hT).1 h)
          have hxT' : x ∉ T' := fun h => hx ((Finset.mem_powersetCard.mp hT').1 h)
          calc T = (insert x T).erase x := (Finset.erase_insert hxT).symm
            _ = (insert x T').erase x := by rw [h]
            _ = T' := Finset.erase_insert hxT'
        · rw [Finset.disjoint_left]
          intro U hU hU'
          obtain ⟨T, -, rfl⟩ := Finset.mem_image.mp hU'
          exact hx ((Finset.mem_powersetCard.mp hU).1 (Finset.mem_insert_self x T))
      have h1 := ih (t + 1)
      have h2 := ih t
      have hμ : 0 ≤ ∑ j ∈ S, w j := Finset.sum_nonneg fun j _ => hw j
      have h3 := add_pow_succ_ge hμ (hw x) t
      rw [hsplit, Finset.sum_insert hx, Nat.factorial_succ]
      rw [Nat.factorial_succ] at h1
      push_cast at h1 ⊢
      have hc : ((t : ℝ) + 1) * w x * (esymmW w S t * (t.factorial : ℝ)) ≤
          ((t : ℝ) + 1) * w x * (∑ j ∈ S, w j) ^ t :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity) (hw x))
      have e : (esymmW w S (t + 1) + w x * esymmW w S t) * (((t : ℝ) + 1) * (t.factorial : ℝ)) =
          esymmW w S (t + 1) * (((t : ℝ) + 1) * (t.factorial : ℝ)) +
            ((t : ℝ) + 1) * w x * (esymmW w S t * (t.factorial : ℝ)) := by ring
      rw [e, add_comm (w x)]
      linarith

/-- Tool B4, (T2) of the paper.  `F j` are the members of the family (index set `S`); the event
is: there are `t` members, pairwise disjoint, all inside the random set. -/
theorem prob_disjoint_family_le {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ≥0) (hp : ∀ i, p i ≤ 1) (S : Finset J) (F : J → Finset I) (t : ℕ) :
    ((independentBits p hp).probability (fun ω => ∃ T ∈ S.powersetCard t,
        (T : Set J).PairwiseDisjoint F ∧ ∀ j ∈ T, F j ⊆ selectedByBits ω) : ℝ) ≤
      (∑ j ∈ S, ∏ i ∈ F j, (p i : ℝ)) ^ t / (t.factorial : ℝ) := by
  have hunion := (independentBits p hp).probability_exists_le (S.powersetCard t)
    (fun T ω => (T : Set J).PairwiseDisjoint F ∧ ∀ j ∈ T, F j ⊆ selectedByBits ω)
  have hterm : ∀ T ∈ S.powersetCard t, (((independentBits p hp).probability
      (fun ω => (T : Set J).PairwiseDisjoint F ∧ ∀ j ∈ T, F j ⊆ selectedByBits ω) : ℝ≥0) : ℝ) ≤
        ∏ j ∈ T, ∏ i ∈ F j, (p i : ℝ) := by
    intro T _
    by_cases hd : (T : Set J).PairwiseDisjoint F
    · have e : (fun ω : I → Bool => (T : Set J).PairwiseDisjoint F ∧
          ∀ j ∈ T, F j ⊆ selectedByBits ω) = fun ω => T.biUnion F ⊆ selectedByBits ω := by
        funext ω
        apply propext
        rw [Finset.biUnion_subset]
        exact ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩
      rw [e, independentBits_probability_subset_selected p hp (T.biUnion F),
        Finset.prod_biUnion hd]
      push_cast
      exact le_rfl
    · have e : (fun ω : I → Bool => (T : Set J).PairwiseDisjoint F ∧
          ∀ j ∈ T, F j ⊆ selectedByBits ω) = fun _ => False := by
        funext ω
        apply propext
        exact ⟨fun h => hd h.1, False.elim⟩
      rw [e, (independentBits p hp).probability_false]
      simp only [NNReal.coe_zero]
      exact Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun i _ => (p i).coe_nonneg
  have hsum : (((independentBits p hp).probability (fun ω => ∃ T ∈ S.powersetCard t,
        (T : Set J).PairwiseDisjoint F ∧ ∀ j ∈ T, F j ⊆ selectedByBits ω) : ℝ≥0) : ℝ) ≤
      esymmW (fun j => ∏ i ∈ F j, (p i : ℝ)) S t := by
    have h1 : (((independentBits p hp).probability (fun ω => ∃ T ∈ S.powersetCard t,
        (T : Set J).PairwiseDisjoint F ∧ ∀ j ∈ T, F j ⊆ selectedByBits ω) : ℝ≥0) : ℝ) ≤
        ((∑ T ∈ S.powersetCard t, (independentBits p hp).probability
          (fun ω => (T : Set J).PairwiseDisjoint F ∧ ∀ j ∈ T, F j ⊆ selectedByBits ω) : ℝ≥0) : ℝ) :=
      by exact_mod_cast hunion
    rw [NNReal.coe_sum] at h1
    exact h1.trans (Finset.sum_le_sum hterm)
  have hes := esymmW_le (fun j => ∏ i ∈ F j, (p i : ℝ))
    (fun j => Finset.prod_nonneg fun i _ => (p i).coe_nonneg) S t
  have hfact : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  rw [le_div_iff₀ hfact]
  exact le_trans (mul_le_mul_of_nonneg_right hsum hfact.le) hes

end Disjoint

end Erdos1194Log
