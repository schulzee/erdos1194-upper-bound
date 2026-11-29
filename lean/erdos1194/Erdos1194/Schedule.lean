import Erdos1194.Statements

/-!
# Erdős 1194, upper side: module L3, the schedule (complete proof, no `sorry`)

`N_j = 2^j N₀`, `P_j = ⌈C₁ N_j^3 / log N_j⌉`, and the inequalities (i)–(iv) of §7 of the paper.
All thresholds are explicit: `N₀ ≥ max(N*, 8, C₁, 100 / C₁)`.
-/

namespace Erdos1194Log

open Finset

/-- The real inequalities of one stage, for `x = N_j`. -/
theorem sched_real {C₁ x : ℝ} (hC : 0 < C₁) (hx8 : 8 ≤ x) (hxC : C₁ ≤ x)
    (hx100 : 100 ≤ C₁ * x) :
    C₁ * x ^ 3 / Real.log x ≤ x ^ 4 ∧ 100 ≤ C₁ * x ^ 3 / Real.log x ∧
    2 * x + 1 ≤ C₁ * x ^ 3 / Real.log x ∧
    6 * (C₁ * x ^ 3 / Real.log x) ≤ C₁ * (2 * x) ^ 3 / Real.log (2 * x) := by
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx0).mpr (by have := Real.exp_one_lt_d9; linarith)
  have hlogx : Real.log x ≤ x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have hl0 : 0 < Real.log x := by linarith
  have hx2 : 0 ≤ x ^ 2 := by positivity
  have hx3 : 0 ≤ x ^ 3 := by positivity
  have hx4 : 0 ≤ x ^ 4 := by positivity
  have hxx : x ≤ x ^ 2 := by nlinarith
  have h1 : 100 * x ^ 2 ≤ C₁ * x * x ^ 2 := mul_le_mul_of_nonneg_right hx100 hx2
  have e1 : C₁ * x * x ^ 2 = C₁ * x ^ 3 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hl0]
    have a : C₁ * x ^ 3 ≤ x * x ^ 3 := mul_le_mul_of_nonneg_right hxC hx3
    have b : x ^ 4 * 1 ≤ x ^ 4 * Real.log x := mul_le_mul_of_nonneg_left hlog1 hx4
    have e : x * x ^ 3 = x ^ 4 * 1 := by ring
    linarith
  · rw [le_div_iff₀ hl0]
    linarith
  · rw [le_div_iff₀ hl0]
    have h3 : (2 * x + 1) * Real.log x ≤ (2 * x + 1) * x :=
      mul_le_mul_of_nonneg_left hlogx (by linarith)
    have e2 : (2 * x + 1) * x = 2 * x ^ 2 + x := by ring
    linarith
  · have hlog8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have hl8 : Real.log 8 ≤ Real.log x := Real.log_le_log (by norm_num) hx8
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hmul : Real.log (2 * x) = Real.log 2 + Real.log x :=
      Real.log_mul (by norm_num) (ne_of_gt hx0)
    have hl2x : 0 < Real.log (2 * x) := by rw [hmul]; linarith
    have hle : Real.log (2 * x) ≤ 4 / 3 * Real.log x := by rw [hmul]; linarith
    rw [le_div_iff₀ hl2x]
    have hq : 0 ≤ 6 * (C₁ * x ^ 3 / Real.log x) := by positivity
    have h5 : 6 * (C₁ * x ^ 3 / Real.log x) * Real.log (2 * x) ≤
        6 * (C₁ * x ^ 3 / Real.log x) * (4 / 3 * Real.log x) :=
      mul_le_mul_of_nonneg_left hle hq
    have e3 : 6 * (C₁ * x ^ 3 / Real.log x) * (4 / 3 * Real.log x) = C₁ * (2 * x) ^ 3 := by
      field_simp
      ring
    linarith

/-- Inequality (iv): the geometric sum of the increments. -/
theorem geom_sum_le {σ τ : ℝ} (hpar : StageParams σ τ) {N₀ : ℕ} (hN : 1 ≤ N₀) (j : ℕ) :
    ∑ i ∈ range (j + 1), (Nseq N₀ i : ℝ) ^ τ ≤ (Nseq N₀ (j + 1) : ℝ) ^ σ := by
  obtain ⟨hτ, hτσ, hK⟩ := hpar
  set q : ℝ := (2 : ℝ) ^ (-τ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq2 : q * (2 : ℝ) ^ τ = 1 := by
    rw [hq, ← Real.rpow_add (by norm_num)]; simp
  have h1q : 0 < 1 - q := by linarith
  set K : ℝ := 1 / (1 - q) with hKdef
  have hKq : K * (1 - q) = 1 := by rw [hKdef]; field_simp
  have hK1 : 1 ≤ K := by rw [hKdef, le_div_iff₀ h1q]; linarith
  have hcast : ∀ i, (Nseq N₀ (i + 1) : ℝ) = 2 * (Nseq N₀ i : ℝ) := by
    intro i; rw [Nseq_succ]; push_cast; ring
  have hpos : ∀ i, (1 : ℝ) ≤ (Nseq N₀ i : ℝ) := fun i => by exact_mod_cast Nseq_pos hN i
  have hsucc : ∀ i, (Nseq N₀ (i + 1) : ℝ) ^ τ = (2 : ℝ) ^ τ * (Nseq N₀ i : ℝ) ^ τ := by
    intro i
    rw [hcast, Real.mul_rpow (by norm_num) (by linarith [hpos i])]
  have key : ∀ j, ∑ i ∈ range (j + 1), (Nseq N₀ i : ℝ) ^ τ ≤ K * (Nseq N₀ j : ℝ) ^ τ := by
    intro j
    induction j with
    | zero =>
      have h0 : (0 : ℝ) ≤ (Nseq N₀ 0 : ℝ) ^ τ := Real.rpow_nonneg (by linarith [hpos 0]) _
      simp only [zero_add, range_one, sum_singleton]
      nlinarith
    | succ j ih =>
      rw [sum_range_succ]
      have h0 : (0 : ℝ) ≤ (Nseq N₀ j : ℝ) ^ τ := Real.rpow_nonneg (by linarith [hpos j]) _
      have e : K * (Nseq N₀ (j + 1) : ℝ) ^ τ =
          K * (Nseq N₀ j : ℝ) ^ τ + (Nseq N₀ (j + 1) : ℝ) ^ τ := by
        rw [hsucc j]
        have : K = K * q + 1 := by linarith
        calc K * ((2 : ℝ) ^ τ * (Nseq N₀ j : ℝ) ^ τ)
            = (K * q + 1) * ((2 : ℝ) ^ τ * (Nseq N₀ j : ℝ) ^ τ) := by rw [← this]
          _ = K * (q * (2 : ℝ) ^ τ) * (Nseq N₀ j : ℝ) ^ τ +
              (2 : ℝ) ^ τ * (Nseq N₀ j : ℝ) ^ τ := by ring
          _ = K * (Nseq N₀ j : ℝ) ^ τ + (2 : ℝ) ^ τ * (Nseq N₀ j : ℝ) ^ τ := by
              rw [hq2, mul_one]
      linarith
  have h0 : (0 : ℝ) ≤ (Nseq N₀ j : ℝ) ^ τ := Real.rpow_nonneg (by linarith [hpos j]) _
  have hστ : (Nseq N₀ j : ℝ) ^ τ ≤ (Nseq N₀ j : ℝ) ^ σ :=
    Real.rpow_le_rpow_of_exponent_le (hpos j) hτσ
  have h2σ : (0 : ℝ) ≤ (2 : ℝ) ^ σ := Real.rpow_nonneg (by norm_num) _
  calc ∑ i ∈ range (j + 1), (Nseq N₀ i : ℝ) ^ τ ≤ K * (Nseq N₀ j : ℝ) ^ τ := key j
    _ ≤ (2 : ℝ) ^ σ * (Nseq N₀ j : ℝ) ^ τ := mul_le_mul_of_nonneg_right hK h0
    _ ≤ (2 : ℝ) ^ σ * (Nseq N₀ j : ℝ) ^ σ := mul_le_mul_of_nonneg_left hστ h2σ
    _ = (Nseq N₀ (j + 1) : ℝ) ^ σ := by
        rw [hcast, Real.mul_rpow (by norm_num) (by linarith [hpos j])]

/-- Module L3. -/
theorem schedule : Schedule := by
  intro C₁ Nstar σ τ hC hpar
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (max C₁ (100 / C₁))
  have hn₁C : C₁ ≤ (n₁ : ℝ) := le_trans (le_max_left _ _) hn₁
  have hn₁100 : 100 / C₁ ≤ (n₁ : ℝ) := le_trans (le_max_right _ _) hn₁
  refine ⟨max (max Nstar 8) n₁, le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _),
    fun j => ⌈C₁ * (Nseq (max (max Nstar 8) n₁) j : ℝ) ^ 3 /
      Real.log (Nseq (max (max Nstar 8) n₁) j)⌉₊, fun j => ?_⟩
  set N₀ : ℕ := max (max Nstar 8) n₁ with hN₀
  have h8 : 8 ≤ N₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hfacts : ∀ i, 8 ≤ (Nseq N₀ i : ℝ) ∧ C₁ ≤ (Nseq N₀ i : ℝ) ∧ 100 ≤ C₁ * (Nseq N₀ i : ℝ) := by
    intro i
    have hle : (N₀ : ℝ) ≤ (Nseq N₀ i : ℝ) := by exact_mod_cast le_Nseq N₀ i
    have h8' : (8 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast h8
    have hn : (n₁ : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_max_right (max Nstar 8) n₁
    refine ⟨by linarith, by linarith, ?_⟩
    have : 100 / C₁ ≤ (Nseq N₀ i : ℝ) := by linarith
    rw [div_le_iff₀ hC] at this
    linarith
  obtain ⟨hx8, hxC, hx100⟩ := hfacts j
  obtain ⟨f1, f2, f3, f4⟩ := sched_real hC hx8 hxC hx100
  obtain ⟨gx8, gxC, gx100⟩ := hfacts (j + 1)
  obtain ⟨-, g2, -, -⟩ := sched_real hC gx8 gxC gx100
  have hcast : (Nseq N₀ (j + 1) : ℝ) = 2 * (Nseq N₀ j : ℝ) := by
    rw [Nseq_succ]; push_cast; ring
  set y : ℝ := C₁ * (Nseq N₀ j : ℝ) ^ 3 / Real.log (Nseq N₀ j) with hy
  have hy0 : 0 ≤ y := by linarith
  have hceil : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0
  refine ⟨Nat.le_ceil y, ?_, ?_, ?_, ?_, geom_sum_le hpar (by omega) j⟩
  · apply Nat.ceil_le.mpr
    push_cast
    exact f1
  · have e : 1.01 * C₁ * (Nseq N₀ j : ℝ) ^ 3 / Real.log (Nseq N₀ j) = 1.01 * y := by
      rw [hy]; ring
    rw [e]
    linarith
  · have hlt : ((5 * ⌈y⌉₊ : ℕ) : ℝ) <
        ((⌈C₁ * (Nseq N₀ (j + 1) : ℝ) ^ 3 / Real.log (Nseq N₀ (j + 1))⌉₊ : ℕ) : ℝ) := by
      have h6 := Nat.le_ceil (C₁ * (Nseq N₀ (j + 1) : ℝ) ^ 3 / Real.log (Nseq N₀ (j + 1)))
      push_cast
      rw [hcast] at h6 ⊢
      linarith
    exact Nat.cast_lt.mp hlt
  · have hle : ((2 * Nseq N₀ j + 1 : ℕ) : ℝ) ≤ ((⌈y⌉₊ : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil y]
    exact Nat.cast_le.mp hle

/-- The exponents of the paper satisfy the conditions of Theorem R. -/
theorem stageParams_paper : StageParams (6 / 5) (23 / 20) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have h1 : (2 : ℝ) ^ (-(23 / 20 : ℝ)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h1' : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
    rw [Real.rpow_neg_one]; norm_num
  have h2 : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (6 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [Real.rpow_one] at h2
  rw [h1'] at h1
  have hpos : (0 : ℝ) < 1 - (2 : ℝ) ^ (-(23 / 20 : ℝ)) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

end Erdos1194Log
