import Erdos1194.ToolStatements

/-!
# Erdős 1194, upper side: Bernstein tails (tools (P1), (P1′), (P2) of STT_PROOF §2)

Main results: `bernsteinUpper : BernsteinUpper`, `bernsteinUpperSimple : BernsteinUpperSimple`,
`bernsteinLower : BernsteinLower`.

Reusable lemmas (all for the product space `independentBits p hp` and `X = wsum a ω`):

* `bern_mgf_le`: `E exp(c·X) ≤ exp(Σ p_i (exp(c·a_i) − 1))` for every real `c`.
* `bern_markov`: `P(s ≤ c·X) ≤ exp(Σ p_i (exp(c·a_i) − 1) − s)` for all real `c`, `s`.
* `bern_upper_gen`: `P(E X + t ≤ X) ≤ exp(c·(c·b/(2(1 − c·b/3)))·E X − c·t)` for `0 ≤ c`, `c·b < 3`.
* `bern_lower_gen`: `P(X ≤ E X − t) ≤ exp(c²·b/2·E X − c·t)` for `0 ≤ c`.
* `bern_exp_pade`, `bern_exp_sub_le`, `bern_exp_neg_le`: the real inequalities.
-/

namespace Erdos1194Log

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

/- ## 1. Real inequalities -/

/-- `e^{-x} ≤ 1 − x + x²/2` for `x ≥ 0`. -/
theorem bern_exp_neg_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have hpos : 0 < 1 + x + x ^ 2 / 2 := by positivity
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp (-x) := Real.exp_pos _
  have h4 : Real.exp (-x) * (1 + x + x ^ 2 / 2) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left h1 h3.le).trans_eq h2
  have h5 : 1 ≤ (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) := by
    nlinarith [sq_nonneg (x ^ 2)]
  have h6 : Real.exp (-x) * (1 + x + x ^ 2 / 2) ≤ (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) :=
    h4.trans h5
  exact le_of_mul_le_mul_right h6 hpos

/-- `(1 + y + y²/2)·e^{-y} ≤ 1` for `y ≥ 0`. -/
theorem bern_quadratic_mul_exp_neg_le {y : ℝ} (hy : 0 ≤ y) :
    (1 + y + y ^ 2 / 2) * Real.exp (-y) ≤ 1 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hy
  have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq h2

/-- The Padé bound `e^x·(1 − x/3) ≤ 1 + 2x/3 + x²/6` for `x ≥ 0`. -/
theorem bern_exp_pade {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x * (1 - x / 3) ≤ 1 + 2 / 3 * x + 1 / 6 * x ^ 2 := by
  have hd : ∀ y : ℝ, HasDerivAt
      (fun y : ℝ => (1 + 2 / 3 * y + 1 / 6 * y ^ 2) * Real.exp (-y) + 1 / 3 * y)
      (1 / 3 - (1 / 3 + y / 3 + y ^ 2 / 6) * Real.exp (-y)) y := by
    intro y
    have hid : HasDerivAt (fun y : ℝ => y) 1 y := hasDerivAt_id' y
    have hA : HasDerivAt (fun y : ℝ => 1 + 2 / 3 * y + 1 / 6 * y ^ 2) (2 / 3 + y / 3) y := by
      have h := ((hid.const_mul (2 / 3 : ℝ)).const_add 1).add
        ((hasDerivAt_pow 2 y).const_mul (1 / 6 : ℝ))
      refine HasDerivAt.congr_deriv h ?_
      simp
      ring
    have hE : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-y) * (-1)) y := hid.neg.exp
    have h := (hA.mul hE).add (hid.const_mul (1 / 3 : ℝ))
    refine HasDerivAt.congr_deriv h ?_
    ring
  have hmono : MonotoneOn
      (fun y : ℝ => (1 + 2 / 3 * y + 1 / 6 * y ^ 2) * Real.exp (-y) + 1 / 3 * y) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hd y).deriv]
      have h := bern_quadratic_mul_exp_neg_le (le_of_lt hy)
      nlinarith
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [neg_zero, Real.exp_zero] at h
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 < Real.exp x := Real.exp_pos _
  have h4 : 1 - x / 3 ≤ (1 + 2 / 3 * x + 1 / 6 * x ^ 2) * Real.exp (-x) := by
    norm_num at h
    linarith
  calc Real.exp x * (1 - x / 3)
      ≤ Real.exp x * ((1 + 2 / 3 * x + 1 / 6 * x ^ 2) * Real.exp (-x)) :=
        mul_le_mul_of_nonneg_left h4 h3.le
    _ = (1 + 2 / 3 * x + 1 / 6 * x ^ 2) * (Real.exp x * Real.exp (-x)) := by ring
    _ = 1 + 2 / 3 * x + 1 / 6 * x ^ 2 := by rw [h2, mul_one]

/-- `e^x − 1 − x ≤ x·y / (2(1 − y/3))` for `0 ≤ x ≤ y < 3`.  For `y = x` this is the inequality
`e^x − 1 − x ≤ x² / (2(1 − x/3))` of the proof of (P1). -/
theorem bern_exp_sub_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 3) :
    Real.exp x - 1 - x ≤ x * y / (2 * (1 - y / 3)) := by
  have hD : 0 < 1 - y / 3 := by linarith
  have hE : 0 ≤ Real.exp x - 1 - x := by linarith [Real.add_one_le_exp x]
  have hP := bern_exp_pade hx
  have h1 : (Real.exp x - 1 - x) * (1 - x / 3) ≤ x ^ 2 / 2 := by nlinarith
  have h2 : (Real.exp x - 1 - x) * (1 - y / 3) ≤ (Real.exp x - 1 - x) * (1 - x / 3) :=
    mul_le_mul_of_nonneg_left (by linarith) hE
  have h3 : x ^ 2 ≤ x * y := by nlinarith
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/- ## 2. The moment generating function and Markov's inequality -/

section Bernstein

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- `E exp(c·X) ≤ exp(Σ p_i·(exp(c·a_i) − 1))` for `X = wsum a ω`; `c` is any real number. -/
theorem bern_mgf_le (p : I → ℝ≥0) (hp : ∀ i, p i ≤ 1) (a : I → ℝ) (c : ℝ) :
    (independentBits p hp).expectationReal (fun ω => Real.exp (c * wsum a ω)) ≤
      Real.exp (∑ i, (p i : ℝ) * (Real.exp (c * a i) - 1)) := by
  have e : (fun ω : I → Bool => Real.exp (c * wsum a ω)) =
      fun ω => ∏ i, (fun (i : I) (β : Bool) => if β then Real.exp (c * a i) else 1) i (ω i) := by
    funext ω
    unfold wsum
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : ω i <;> simp [h]
  rw [e, expectationReal_prod p hp
    (fun (i : I) (β : Bool) => if β then Real.exp (c * a i) else 1), Real.exp_sum]
  have hterm : ∀ i, 0 ≤ (1 - (p i : ℝ)) * 1 + (p i : ℝ) * Real.exp (c * a i) ∧
      (1 - (p i : ℝ)) * 1 + (p i : ℝ) * Real.exp (c * a i) ≤
        Real.exp ((p i : ℝ) * (Real.exp (c * a i) - 1)) := by
    intro i
    have hp0 : (0 : ℝ) ≤ p i := (p i).coe_nonneg
    have hp1 : (p i : ℝ) ≤ 1 := by exact_mod_cast hp i
    have hexp : 0 < Real.exp (c * a i) := Real.exp_pos _
    have h4 := Real.add_one_le_exp ((p i : ℝ) * (Real.exp (c * a i) - 1))
    constructor
    · have : 0 ≤ (p i : ℝ) * Real.exp (c * a i) := mul_nonneg hp0 hexp.le
      linarith
    · linarith
  apply Finset.prod_le_prod
  · intro i _
    simpa using (hterm i).1
  · intro i _
    simpa using (hterm i).2

/-- Markov's inequality for `exp(c·X)`: `P(s ≤ c·X) ≤ exp(Σ p_i·(exp(c·a_i) − 1) − s)`. -/
theorem bern_markov (p : I → ℝ≥0) (hp : ∀ i, p i ≤ 1) (a : I → ℝ) (c s : ℝ) :
    ((independentBits p hp).probability (fun ω => s ≤ c * wsum a ω) : ℝ) ≤
      Real.exp (∑ i, (p i : ℝ) * (Real.exp (c * a i) - 1) - s) := by
  have hmono : (independentBits p hp).probability (fun ω => s ≤ c * wsum a ω) ≤
      (independentBits p hp).probability
        (fun ω => Real.exp s ≤ Real.exp (c * wsum a ω)) :=
    (independentBits p hp).probability_mono (fun ω h => Real.exp_le_exp.mpr h)
  have hmarkov := (independentBits p hp).probability_coe_le_expectationReal_div
    (fun ω => Real.exp (c * wsum a ω)) (Real.exp s)
    (Real.exp_pos _) (fun ω => (Real.exp_pos _).le)
  have hmgf := bern_mgf_le p hp a c
  calc ((independentBits p hp).probability (fun ω => s ≤ c * wsum a ω) : ℝ)
      ≤ ((independentBits p hp).probability
        (fun ω => Real.exp s ≤ Real.exp (c * wsum a ω)) : ℝ) := by
        exact_mod_cast hmono
    _ ≤ (independentBits p hp).expectationReal (fun ω => Real.exp (c * wsum a ω)) /
          Real.exp s := hmarkov
    _ ≤ Real.exp (∑ i, (p i : ℝ) * (Real.exp (c * a i) - 1)) / Real.exp s := by
        gcongr
    _ = Real.exp (∑ i, (p i : ℝ) * (Real.exp (c * a i) - 1) - s) :=
        (Real.exp_sub _ _).symm

/- ## 3. The tails with a free parameter -/

/-- Upper tail with a free parameter `c`, `0 ≤ c`, `c·b < 3`:
`P(E X + t ≤ X) ≤ exp(c·(c·b/(2(1 − c·b/3)))·E X − c·t)`. -/
theorem bern_upper_gen (p : I → ℝ≥0) (hp : ∀ i, p i ≤ 1) (a : I → ℝ) (b : ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ b) (c : ℝ) (hc : 0 ≤ c) (hcb : c * b < 3) (t : ℝ) :
    ((independentBits p hp).probability
      (fun ω => (∑ i, a i * (p i : ℝ)) + t ≤ wsum a ω) : ℝ) ≤
      Real.exp (c * (c * b / (2 * (1 - c * b / 3))) * (∑ i, a i * (p i : ℝ)) - c * t) := by
  have hmono : (independentBits p hp).probability
        (fun ω => (∑ i, a i * (p i : ℝ)) + t ≤ wsum a ω) ≤
      (independentBits p hp).probability
        (fun ω => c * ((∑ i, a i * (p i : ℝ)) + t) ≤ c * wsum a ω) :=
    (independentBits p hp).probability_mono (fun ω h => mul_le_mul_of_nonneg_left h hc)
  have hmarkov := bern_markov p hp a c (c * ((∑ i, a i * (p i : ℝ)) + t))
  have hsum : ∑ i, (p i : ℝ) * (Real.exp (c * a i) - 1) ≤
      (c + c * (c * b / (2 * (1 - c * b / 3)))) * ∑ i, a i * (p i : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hp0 : (0 : ℝ) ≤ p i := (p i).coe_nonneg
    have hx0 : 0 ≤ c * a i := mul_nonneg hc (ha i).1
    have hxy : c * a i ≤ c * b := mul_le_mul_of_nonneg_left (ha i).2 hc
    have h1 := bern_exp_sub_le hx0 hxy hcb
    have h2 : Real.exp (c * a i) - 1 ≤ c * a i + c * a i * (c * b) / (2 * (1 - c * b / 3)) := by
      linarith
    calc (p i : ℝ) * (Real.exp (c * a i) - 1)
        ≤ (p i : ℝ) * (c * a i + c * a i * (c * b) / (2 * (1 - c * b / 3))) :=
          mul_le_mul_of_nonneg_left h2 hp0
      _ = (c + c * (c * b / (2 * (1 - c * b / 3)))) * (a i * (p i : ℝ)) := by ring
  calc ((independentBits p hp).probability
        (fun ω => (∑ i, a i * (p i : ℝ)) + t ≤ wsum a ω) : ℝ)
      ≤ ((independentBits p hp).probability
        (fun ω => c * ((∑ i, a i * (p i : ℝ)) + t) ≤ c * wsum a ω) : ℝ) := by
        exact_mod_cast hmono
    _ ≤ Real.exp (∑ i, (p i : ℝ) * (Real.exp (c * a i) - 1) -
          c * ((∑ i, a i * (p i : ℝ)) + t)) := hmarkov
    _ ≤ Real.exp (c * (c * b / (2 * (1 - c * b / 3))) * (∑ i, a i * (p i : ℝ)) - c * t) := by
        apply Real.exp_le_exp.mpr
        linarith

/-- Lower tail with a free parameter `c ≥ 0`: `P(X ≤ E X − t) ≤ exp(c²·b/2·E X − c·t)`. -/
theorem bern_lower_gen (p : I → ℝ≥0) (hp : ∀ i, p i ≤ 1) (a : I → ℝ) (b : ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ b) (c : ℝ) (hc : 0 ≤ c) (t : ℝ) :
    ((independentBits p hp).probability
      (fun ω => wsum a ω ≤ (∑ i, a i * (p i : ℝ)) - t) : ℝ) ≤
      Real.exp (c ^ 2 * b / 2 * (∑ i, a i * (p i : ℝ)) - c * t) := by
  have hmono : (independentBits p hp).probability
        (fun ω => wsum a ω ≤ (∑ i, a i * (p i : ℝ)) - t) ≤
      (independentBits p hp).probability
        (fun ω => -c * ((∑ i, a i * (p i : ℝ)) - t) ≤ -c * wsum a ω) :=
    (independentBits p hp).probability_mono
      (fun ω h => mul_le_mul_of_nonpos_left h (by linarith))
  have hmarkov := bern_markov p hp a (-c) (-c * ((∑ i, a i * (p i : ℝ)) - t))
  have hsum : ∑ i, (p i : ℝ) * (Real.exp (-c * a i) - 1) ≤
      (-c + c ^ 2 * b / 2) * ∑ i, a i * (p i : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hp0 : (0 : ℝ) ≤ p i := (p i).coe_nonneg
    have hx0 : 0 ≤ c * a i := mul_nonneg hc (ha i).1
    have h1 := bern_exp_neg_le hx0
    have e1 : -c * a i = -(c * a i) := by ring
    have h3 : (c * a i) ^ 2 ≤ c ^ 2 * b * a i := by
      have : a i * a i ≤ b * a i := mul_le_mul_of_nonneg_right (ha i).2 (ha i).1
      have := mul_le_mul_of_nonneg_left this (sq_nonneg c)
      nlinarith
    have h2 : Real.exp (-c * a i) - 1 ≤ -c * a i + c ^ 2 * b * a i / 2 := by
      rw [e1]
      linarith
    calc (p i : ℝ) * (Real.exp (-c * a i) - 1)
        ≤ (p i : ℝ) * (-c * a i + c ^ 2 * b * a i / 2) :=
          mul_le_mul_of_nonneg_left h2 hp0
      _ = (-c + c ^ 2 * b / 2) * (a i * (p i : ℝ)) := by ring
  calc ((independentBits p hp).probability
        (fun ω => wsum a ω ≤ (∑ i, a i * (p i : ℝ)) - t) : ℝ)
      ≤ ((independentBits p hp).probability
        (fun ω => -c * ((∑ i, a i * (p i : ℝ)) - t) ≤ -c * wsum a ω) : ℝ) := by
        exact_mod_cast hmono
    _ ≤ Real.exp (∑ i, (p i : ℝ) * (Real.exp (-c * a i) - 1) -
          -c * ((∑ i, a i * (p i : ℝ)) - t)) := hmarkov
    _ ≤ Real.exp (c ^ 2 * b / 2 * (∑ i, a i * (p i : ℝ)) - c * t) := by
        apply Real.exp_le_exp.mpr
        linarith

end Bernstein

/- ## 4. The frozen statements -/

/-- (P1) of STT_PROOF §2: the Bernstein upper tail. -/
theorem bernsteinUpper : BernsteinUpper := by
  intro I _ _ p hp a b μ t hb ha hμ ht
  have hS0 : 0 ≤ ∑ i, a i * (p i : ℝ) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (ha i).1 (p i).coe_nonneg
  have hμ0 : 0 ≤ μ := hS0.trans hμ
  rcases hμ0.lt_or_eq with hμpos | hμz
  · -- `μ > 0`: the parameter is `c = t / (b (μ + t/3))`.
    have hm : 0 < μ + t / 3 := by linarith
    obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = t / (b * (μ + t / 3)) := ⟨_, rfl⟩
    have hc : 0 < c := by rw [hcdef]; exact div_pos ht (mul_pos hb hm)
    have hcb : c * b = t / (μ + t / 3) := by
      rw [hcdef]
      field_simp
    have hone : 1 - c * b / 3 = μ / (μ + t / 3) := by
      rw [hcb]
      field_simp
      ring
    have hlt : c * b < 3 := by
      rw [hcb, div_lt_iff₀ hm]
      linarith
    have hK : c * b / (2 * (1 - c * b / 3)) = t / (2 * μ) := by
      rw [hone, hcb]
      field_simp
    have h := bern_upper_gen p hp a b ha c hc.le hlt t
    refine h.trans (Real.exp_le_exp.mpr ?_)
    rw [hK]
    have h1 : c * (t / (2 * μ)) * (∑ i, a i * (p i : ℝ)) ≤ c * (t / (2 * μ)) * μ :=
      mul_le_mul_of_nonneg_left hμ (mul_nonneg hc.le (div_nonneg ht.le (by linarith)))
    have h2 : c * (t / (2 * μ)) * μ - c * t = -(t ^ 2) / (2 * b * (μ + t / 3)) := by
      rw [hcdef]
      field_simp
      ring
    linarith
  · -- `μ = 0`: then `E X = 0`, and the parameter is `c = 3 / (2b)`.
    subst hμz
    have hS : ∑ i, a i * (p i : ℝ) = 0 := le_antisymm hμ hS0
    have hcb : 3 / (2 * b) * b = 3 / 2 := by field_simp
    have h := bern_upper_gen p hp a b ha (3 / (2 * b)) (by positivity)
      (by rw [hcb]; norm_num) t
    refine h.trans (Real.exp_le_exp.mpr (le_of_eq ?_))
    rw [hS, mul_zero, zero_sub]
    field_simp
    ring

/-- (P1′) of STT_PROOF §2: if `t ≥ μ` then `P(X ≥ μ + t) ≤ exp(-3t/(8b))`. -/
theorem bernsteinUpperSimple : BernsteinUpperSimple := by
  intro I _ _ p hp a b μ t hb ha hμ ht hμt
  have hS0 : 0 ≤ ∑ i, a i * (p i : ℝ) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (ha i).1 (p i).coe_nonneg
  have hμ0 : 0 ≤ μ := hS0.trans hμ
  have hm : 0 < μ + t / 3 := by linarith
  have hmono : (independentBits p hp).probability (fun ω => μ + t ≤ wsum a ω) ≤
      (independentBits p hp).probability
        (fun ω => (∑ i, a i * (p i : ℝ)) + t ≤ wsum a ω) :=
    (independentBits p hp).probability_mono (fun ω h => by linarith)
  have h := bernsteinUpper I p hp a b μ t hb ha hμ ht
  have hexp : -(t ^ 2) / (2 * b * (μ + t / 3)) ≤ -(3 * t) / (8 * b) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_pos ht hb).le (sub_nonneg.mpr hμt)]
  calc ((independentBits p hp).probability (fun ω => μ + t ≤ wsum a ω) : ℝ)
      ≤ ((independentBits p hp).probability
        (fun ω => (∑ i, a i * (p i : ℝ)) + t ≤ wsum a ω) : ℝ) := by exact_mod_cast hmono
    _ ≤ Real.exp (-(t ^ 2) / (2 * b * (μ + t / 3))) := h
    _ ≤ Real.exp (-(3 * t) / (8 * b)) := Real.exp_le_exp.mpr hexp

/-- (P2) of STT_PROOF §2: the lower tail. -/
theorem bernsteinLower : BernsteinLower := by
  intro I _ _ p hp a b μ t hb ha hμ ht
  have hS0 : 0 ≤ ∑ i, a i * (p i : ℝ) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (ha i).1 (p i).coe_nonneg
  have hμ0 : 0 ≤ μ := hS0.trans hμ
  rcases hμ0.lt_or_eq with hμpos | hμz
  · -- `μ > 0`: the parameter is `c = t / (b μ)`.
    obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = t / (b * μ) := ⟨_, rfl⟩
    have hc : 0 < c := by rw [hcdef]; exact div_pos ht (mul_pos hb hμpos)
    have h := bern_lower_gen p hp a b ha c hc.le t
    refine h.trans (Real.exp_le_exp.mpr ?_)
    have h1 : c ^ 2 * b / 2 * (∑ i, a i * (p i : ℝ)) ≤ c ^ 2 * b / 2 * μ :=
      mul_le_mul_of_nonneg_left hμ (by positivity)
    have h2 : c ^ 2 * b / 2 * μ - c * t = -(t ^ 2) / (2 * b * μ) := by
      rw [hcdef]
      field_simp
      ring
    linarith
  · -- `μ = 0`: the right side is `exp 0 = 1`.
    subst hμz
    have h1 : (independentBits p hp).probability
        (fun ω => wsum a ω ≤ (∑ i, a i * (p i : ℝ)) - t) ≤ 1 :=
      (independentBits p hp).probability_le_one _
    have h2 : ((independentBits p hp).probability
        (fun ω => wsum a ω ≤ (∑ i, a i * (p i : ℝ)) - t) : ℝ) ≤ 1 := by exact_mod_cast h1
    simpa using h2

end Erdos1194Log
