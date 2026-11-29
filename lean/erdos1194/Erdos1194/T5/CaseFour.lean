import Erdos1194.T5.CaseFourCount
import Erdos1194.Asymptotics

/-!
# Erdős 1194, upper side: Lemma 5 (module T5) — the case `i = 4` (no `sorry`)

`caseItem_40 : CaseItem paperThin (6 / 5) 4 0` (paper §6, "i = 4").

Lemma T (`c7c_lemT`, `T5/CaseFourCount.lean`) with `s = 100·log N` for every `u ∈ uRange D`.
The means are `µ_l ≤ 4096·n^(4-l)·D₀^(4-l)/W`, hence with `η_N = N³/W ≤ E·log N`, `E = 1.02/C₁`:
`µ₀ ≤ 65536·N·D₀⁴·E·log N`, `µ₁ ≤ 32768·D₀³·E·log N`, `µ₂ ≤ 16384·E·log N`,
`µ₃ ≤ 8192·E·log N`.  The bound of Lemma T is at most `K(C₁)·N·D₀⁷·(log N)⁴ =
K(C₁)·N^(1+7θ)·(log N)⁴ ≤ N^(1+15θ/2)` for large `N`.  (The paper has the pattern factor
`Λ₈ = 4096` in the multiplicity and in the means, as here; the constants `16Λ₈`, `8Λ₈` of the
paper are `16·4096`, `8·4096`.)
-/

namespace Erdos1194Log

namespace T5

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

/- ## 1. Numerical lemmas (plain variables) -/

theorem c7c_mu0 {N d w nn : ℝ} (hN : 0 ≤ N) (hd : 0 ≤ d) (hw : 0 < w) (hn0 : 0 ≤ nn)
    (hn : nn ≤ 2 * N) :
    4096 * nn * (nn * w) ^ 3 * (d / w) ^ 4 ≤ 65536 * (N * d ^ 4) * (N ^ 3 / w) := by
  have e1 : 4096 * nn * (nn * w) ^ 3 * (d / w) ^ 4 = 4096 * nn ^ 4 * (d ^ 4 / w) := by
    first | (field_simp; ring) | field_simp
  have e2 : 65536 * (N * d ^ 4) * (N ^ 3 / w) = 4096 * (2 * N) ^ 4 * (d ^ 4 / w) := by ring
  rw [e1, e2]
  have h4 : nn ^ 4 ≤ (2 * N) ^ 4 := pow_le_pow_left₀ hn0 hn 4
  have hq : 0 ≤ d ^ 4 / w := div_nonneg (pow_nonneg hd 4) hw.le
  exact mul_le_mul_of_nonneg_right (by linarith) hq

theorem c7c_mu1 {N d w nn : ℝ} (hN : 0 ≤ N) (hd : 0 ≤ d) (hw : 0 < w) (hn0 : 0 ≤ nn)
    (hn : nn ≤ 2 * N) :
    4096 * nn * (nn * w) ^ 2 * (d / w) ^ 3 ≤ 32768 * d ^ 3 * (N ^ 3 / w) := by
  have e1 : 4096 * nn * (nn * w) ^ 2 * (d / w) ^ 3 = 4096 * nn ^ 3 * (d ^ 3 / w) := by
    first | (field_simp; ring) | field_simp
  have e2 : 32768 * d ^ 3 * (N ^ 3 / w) = 4096 * (2 * N) ^ 3 * (d ^ 3 / w) := by ring
  rw [e1, e2]
  have h4 : nn ^ 3 ≤ (2 * N) ^ 3 := pow_le_pow_left₀ hn0 hn 3
  have hq : 0 ≤ d ^ 3 / w := div_nonneg (pow_nonneg hd 3) hw.le
  exact mul_le_mul_of_nonneg_right (by linarith) hq

theorem c7c_mu2 {N d w nn : ℝ} (hN : 0 ≤ N) (hd : 0 ≤ d) (hw : 0 < w) (hn0 : 0 ≤ nn)
    (hn : nn ≤ 2 * N) (hdN : d ^ 2 ≤ N) :
    4096 * nn * (nn * w) ^ 1 * (d / w) ^ 2 ≤ 16384 * (N ^ 3 / w) := by
  have e1 : 4096 * nn * (nn * w) ^ 1 * (d / w) ^ 2 = 4096 * nn ^ 2 * (d ^ 2 / w) := by
    first | (field_simp; ring) | field_simp
  rw [e1]
  have h4 : nn ^ 2 ≤ (2 * N) ^ 2 := pow_le_pow_left₀ hn0 hn 2
  have hq : 0 ≤ d ^ 2 / w := div_nonneg (pow_nonneg hd 2) hw.le
  have a : 4096 * nn ^ 2 * (d ^ 2 / w) ≤ 4096 * (2 * N) ^ 2 * (d ^ 2 / w) :=
    mul_le_mul_of_nonneg_right (by linarith) hq
  have c : N ^ 2 * d ^ 2 ≤ N ^ 2 * N := mul_le_mul_of_nonneg_left hdN (sq_nonneg N)
  have c' : 16384 * (N ^ 2 * d ^ 2) / w ≤ 16384 * (N ^ 2 * N) / w :=
    div_le_div_of_nonneg_right (by linarith) hw.le
  have b : 4096 * (2 * N) ^ 2 * (d ^ 2 / w) = 16384 * (N ^ 2 * d ^ 2) / w := by ring
  have b' : 16384 * (N ^ 2 * N) / w = 16384 * (N ^ 3 / w) := by ring
  linarith

theorem c7c_mu3 {N d w nn : ℝ} (hN : 1 ≤ N) (hd : 1 ≤ d) (hw : 0 < w) (hn0 : 0 ≤ nn)
    (hn : nn ≤ 2 * N) (hdN : d ^ 2 ≤ N) :
    4096 * nn * (nn * w) ^ 0 * (d / w) ^ 1 ≤ 8192 * (N ^ 3 / w) := by
  have e1 : 4096 * nn * (nn * w) ^ 0 * (d / w) ^ 1 = 4096 * nn * (d / w) := by ring
  rw [e1]
  have hq : 0 ≤ d / w := div_nonneg (by linarith) hw.le
  have a : 4096 * nn * (d / w) ≤ 4096 * (2 * N) * (d / w) :=
    mul_le_mul_of_nonneg_right (by linarith) hq
  have hdd : d ≤ d ^ 2 := by nlinarith
  have hNN : N ≤ N ^ 2 := by nlinarith
  have c : N * d ≤ N * N ^ 2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have c' : 8192 * (N * d) / w ≤ 8192 * (N * N ^ 2) / w :=
    div_le_div_of_nonneg_right (by linarith) hw.le
  have b : 4096 * (2 * N) * (d / w) = 8192 * (N * d) / w := by ring
  have b' : 8192 * (N * N ^ 2) / w = 8192 * (N ^ 3 / w) := by ring
  linarith

/-- One factor of the bound of Lemma T. -/
theorem c7c_tau {e m c E lg A s : ℝ} (he : 0 ≤ e) (hc : 0 ≤ c) (hE : 0 ≤ E)
    (hm : m ≤ c * A * (E * lg)) (hA : 1 ≤ A) (hlg : 0 ≤ lg) (hs : s = 100 * lg) :
    max (e * m) s ≤ (e * c * E + 100) * A * lg := by
  have hA0 : 0 ≤ A := by linarith
  have h1 : e * m ≤ e * (c * A * (E * lg)) := mul_le_mul_of_nonneg_left hm he
  have hAl : 0 ≤ A * lg := mul_nonneg hA0 hlg
  have h2 : (e * c * E + 100) * A * lg = e * (c * A * (E * lg)) + 100 * (A * lg) := by ring
  have h3 : lg ≤ A * lg := by
    have h := mul_nonneg (sub_nonneg.mpr hA) hlg
    linarith
  have h4 : 0 ≤ e * (c * A * (E * lg)) :=
    mul_nonneg he (mul_nonneg (mul_nonneg hc hA0) (mul_nonneg hE hlg))
  refine max_le (by linarith) ?_
  rw [hs]
  linarith

/-- The constant of the bound, as a function of `e²` and `E = 1.02/C₁`. -/
noncomputable def c7c_K (e E : ℝ) : ℝ :=
  98304 * (e * 65536 * E + 100) * (e * 32768 * E + 100) * (e * 16384 * E + 100) *
    (e * 8192 * E + 100)

/-- The bound of Lemma T is at most `K·N·D₀⁷·(log N)⁴`. -/
theorem c7c_thr {N d lg E s e m0 m1 m2 m3 : ℝ} (he : 0 ≤ e) (hE : 0 ≤ E) (hN : 1 ≤ N)
    (hd : 1 ≤ d) (hlg : 0 ≤ lg) (hs : s = 100 * lg)
    (h0 : m0 ≤ 65536 * (N * d ^ 4) * (E * lg)) (h1 : m1 ≤ 32768 * d ^ 3 * (E * lg))
    (h2 : m2 ≤ 16384 * (E * lg)) (h3 : m3 ≤ 8192 * (E * lg)) :
    4096 * 24 * (max (e * m0) s * max (e * m1) s * max (e * m2) s * max (e * m3) s) ≤
      c7c_K e E * (N * d ^ 7) * lg ^ 4 := by
  have hs0 : 0 ≤ s := by
    rw [hs]
    linarith
  have hd4 : 1 ≤ d ^ 4 := one_le_pow₀ hd
  have hA : 1 ≤ N * d ^ 4 := by nlinarith
  have t0 := c7c_tau he (by norm_num) hE h0 hA hlg hs
  have t1 := c7c_tau he (by norm_num) hE h1 (one_le_pow₀ hd) hlg hs
  have h2' : m2 ≤ 16384 * 1 * (E * lg) := by linarith
  have h3' : m3 ≤ 8192 * 1 * (E * lg) := by linarith
  have t2 := c7c_tau he (by norm_num) hE h2' le_rfl hlg hs
  have t3 := c7c_tau he (by norm_num) hE h3' le_rfl hlg hs
  have p0 : 0 ≤ max (e * m0) s := le_max_of_le_right hs0
  have p1 : 0 ≤ max (e * m1) s := le_max_of_le_right hs0
  have p2 : 0 ≤ max (e * m2) s := le_max_of_le_right hs0
  have p3 : 0 ≤ max (e * m3) s := le_max_of_le_right hs0
  have q01 := mul_le_mul t0 t1 p1 (p0.trans t0)
  have q012 := mul_le_mul q01 t2 p2 (mul_nonneg (p0.trans t0) (p1.trans t1))
  have q := mul_le_mul q012 t3 p3
    (mul_nonneg (mul_nonneg (p0.trans t0) (p1.trans t1)) (p2.trans t2))
  have e' : c7c_K e E * (N * d ^ 7) * lg ^ 4 =
      4096 * 24 * ((e * 65536 * E + 100) * (N * d ^ 4) * lg *
        ((e * 32768 * E + 100) * d ^ 3 * lg) * ((e * 16384 * E + 100) * 1 * lg) *
        ((e * 8192 * E + 100) * 1 * lg)) := by
    unfold c7c_K
    ring
  rw [e']
  exact mul_le_mul_of_nonneg_left q (by norm_num)

/-- The union bound over `u` and over the sets `T` of Lemma T. -/
theorem c7c_prob_num {N U C : ℝ} (hN : 3 ≤ N) (hU0 : 0 ≤ U) (hU : U ≤ 1296 * N ^ 20)
    (hC0 : 0 ≤ C) (hC : C ≤ 2 * N ^ 5) :
    U * ((1 + C) ^ 3 * (N ^ 100)⁻¹) ≤ 1 / 100 := by
  have hN0 : 0 ≤ N := by linarith
  have hN5 : 1 ≤ N ^ 5 := one_le_pow₀ (by linarith)
  have h1 : (1 + C) ^ 3 ≤ (3 * N ^ 5) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  have h2 : U * (1 + C) ^ 3 ≤ 1296 * N ^ 20 * (3 * N ^ 5) ^ 3 :=
    mul_le_mul hU h1 (pow_nonneg (by linarith) 3)
      (mul_nonneg (by norm_num) (pow_nonneg hN0 20))
  have hpos : 0 < N ^ 100 := pow_pos (by linarith) 100
  have h65 : (3499200 : ℝ) ≤ N ^ 65 := by
    calc (3499200 : ℝ) ≤ 3 ^ 65 := by norm_num
      _ ≤ N ^ 65 := pow_le_pow_left₀ (by norm_num) hN 65
  have h35 : 0 ≤ N ^ 35 := pow_nonneg hN0 35
  have h3 := mul_le_mul_of_nonneg_left h65 h35
  have e2 : 1296 * N ^ 20 * (3 * N ^ 5) ^ 3 = 34992 * N ^ 35 := by ring
  have e3 : N ^ 100 = N ^ 35 * N ^ 65 := by ring
  rw [← mul_assoc, ← div_eq_mul_inv, div_le_div_iff₀ hpos (by norm_num), e3]
  rw [e2] at h2
  linarith

/- ## 2. The statement -/

/-- **Lemma 5, case `i = 4`** (paper §6, "i = 4"): four candidates, one coordinate each.
Lemma T with `s = 100·log N` for every `u ∈ uRange D`. -/
theorem caseItem_40 : CaseItem paperThin (6 / 5) 4 0 := by
  apply thinItem_of_bad_events
  intro C₁ hC
  obtain ⟨N₁, hN₁⟩ := stageNumerics C₁ (6 / 5) paperThin.θ hC (by norm_num [paperThin])
    (by norm_num [paperThin])
  obtain ⟨N₂, hN₂⟩ := asymPowLog (c7c_K (Real.exp 2) (1.02 / C₁)) 1 (1 + 7 * paperThin.θ)
    (1 + 15 / 2 * paperThin.θ) 4 0 (by norm_num) (by norm_num [paperThin])
  refine ⟨max N₁ N₂, fun D hD _ => ?_⟩
  obtain ⟨h3, hlog, -, heta, -, hn, hD0W, hkp⟩ := hN₁ D (hD.mono (le_max_left _ _))
  have hα := hN₂ D.N ((le_max_right _ _).trans hD.hN)
  have hN3 : (3 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast h3
  have hNpos : (0 : ℝ) < (D.N : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ (D.N : ℝ) := by linarith
  have hD0 : 0 < D.D0 paperThin.θ := Real.rpow_pos_of_pos hNpos _
  have hWr : (0 : ℝ) < ((D.W : ℤ) : ℝ) := lt_of_lt_of_le hD0 hD0W
  have hlog0 : 0 ≤ Real.log D.N := by linarith
  have hθ : paperThin.θ = 1 / 60 := by norm_num [paperThin]
  have hd1 : 1 ≤ D.D0 paperThin.θ := by
    unfold StageData.D0
    exact Real.one_le_rpow hN1 (by rw [hθ]; norm_num)
  have hd2 : D.D0 paperThin.θ ^ 2 ≤ (D.N : ℝ) := by
    unfold StageData.D0
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    calc (D.N : ℝ) ^ (paperThin.θ * ((2 : ℕ) : ℝ)) ≤ (D.N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hθ]; norm_num)
      _ = (D.N : ℝ) := Real.rpow_one _
  have hd7 : (D.N : ℝ) * D.D0 paperThin.θ ^ 7 = (D.N : ℝ) ^ (1 + 7 * paperThin.θ) := by
    have e : paperThin.θ * ((7 : ℕ) : ℝ) = 7 * paperThin.θ := by
      push_cast
      ring
    unfold StageData.D0
    rw [Real.rpow_add hNpos, Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, e]
  have hE : (D.N : ℝ) ^ 3 / ((D.W : ℤ) : ℝ) ≤ 1.02 / C₁ * Real.log D.N := by
    have e : 1.02 * Real.log D.N / C₁ = 1.02 / C₁ * Real.log D.N := by ring
    linarith
  have hE0 : (0 : ℝ) ≤ 1.02 / C₁ := div_nonneg (by norm_num) hC.le
  have hWn : ((D.n * D.Wn : ℕ) : ℝ) = (D.n : ℝ) * ((D.W : ℤ) : ℝ) := by
    rw [Nat.cast_mul, thin_Wn_cast D (by exact_mod_cast hWr.le)]
  have hnr : (D.n : ℝ) ≤ 2 * (D.N : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ (D.n : ℝ) := Nat.cast_nonneg _
  -- the means
  have m0 : c7c_mu D paperThin.θ 0 ≤
      65536 * ((D.N : ℝ) * D.D0 paperThin.θ ^ 4) * (1.02 / C₁ * Real.log D.N) := by
    have h := c7c_mu0 hNpos.le hD0.le hWr hn0 hnr
    have e : c7c_mu D paperThin.θ 0 = 4096 * (D.n : ℝ) * ((D.n : ℝ) * ((D.W : ℤ) : ℝ)) ^ 3 *
        (D.D0 paperThin.θ / ((D.W : ℤ) : ℝ)) ^ 4 := by
      show (4096 : ℝ) * (D.n : ℝ) * ((D.n * D.Wn : ℕ) : ℝ) ^ 3 *
        ((D.keepProb paperThin.θ : ℝ≥0) : ℝ) ^ 4 = _
      rw [hWn, hkp]
    rw [e]
    exact h.trans (mul_le_mul_of_nonneg_left hE
      (mul_nonneg (by norm_num) (mul_nonneg hNpos.le (pow_nonneg hD0.le 4))))
  have m1 : c7c_mu D paperThin.θ 1 ≤
      32768 * D.D0 paperThin.θ ^ 3 * (1.02 / C₁ * Real.log D.N) := by
    have h := c7c_mu1 hNpos.le hD0.le hWr hn0 hnr
    have e : c7c_mu D paperThin.θ 1 = 4096 * (D.n : ℝ) * ((D.n : ℝ) * ((D.W : ℤ) : ℝ)) ^ 2 *
        (D.D0 paperThin.θ / ((D.W : ℤ) : ℝ)) ^ 3 := by
      show (4096 : ℝ) * (D.n : ℝ) * ((D.n * D.Wn : ℕ) : ℝ) ^ 2 *
        ((D.keepProb paperThin.θ : ℝ≥0) : ℝ) ^ 3 = _
      rw [hWn, hkp]
    rw [e]
    exact h.trans (mul_le_mul_of_nonneg_left hE
      (mul_nonneg (by norm_num) (pow_nonneg hD0.le 3)))
  have m2 : c7c_mu D paperThin.θ 2 ≤ 16384 * (1.02 / C₁ * Real.log D.N) := by
    have h := c7c_mu2 hNpos.le hD0.le hWr hn0 hnr hd2
    have e : c7c_mu D paperThin.θ 2 = 4096 * (D.n : ℝ) * ((D.n : ℝ) * ((D.W : ℤ) : ℝ)) ^ 1 *
        (D.D0 paperThin.θ / ((D.W : ℤ) : ℝ)) ^ 2 := by
      show (4096 : ℝ) * (D.n : ℝ) * ((D.n * D.Wn : ℕ) : ℝ) ^ 1 *
        ((D.keepProb paperThin.θ : ℝ≥0) : ℝ) ^ 2 = _
      rw [hWn, hkp]
    rw [e]
    linarith
  have m3 : c7c_mu D paperThin.θ 3 ≤ 8192 * (1.02 / C₁ * Real.log D.N) := by
    have h := c7c_mu3 hN1 hd1 hWr hn0 hnr hd2
    have e : c7c_mu D paperThin.θ 3 = 4096 * (D.n : ℝ) * ((D.n : ℝ) * ((D.W : ℤ) : ℝ)) ^ 0 *
        (D.D0 paperThin.θ / ((D.W : ℤ) : ℝ)) ^ 1 := by
      show (4096 : ℝ) * (D.n : ℝ) * ((D.n * D.Wn : ℕ) : ℝ) ^ 0 *
        ((D.keepProb paperThin.θ : ℝ≥0) : ℝ) ^ 1 = _
      rw [hWn, hkp]
    rw [e]
    linarith
  -- the bound of Lemma T is at most `N^(1 + 15θ/2)`
  have hthr : ((4096 : ℕ) : ℝ) * ((4 : ℕ).factorial : ℝ) *
      ∏ l ∈ Finset.range 4, max (Real.exp 2 * c7c_mu D paperThin.θ l) (100 * Real.log D.N) ≤
      (D.N : ℝ) ^ (1 + 15 / 2 * paperThin.θ) := by
    have h := c7c_thr (Real.exp_pos 2).le hE0 hN1 hd1 hlog0 rfl m0 m1 m2 m3
    rw [hd7] at h
    have hf : (4 : ℕ).factorial = 24 := rfl
    have e : ((4096 : ℕ) : ℝ) * ((4 : ℕ).factorial : ℝ) *
        ∏ l ∈ Finset.range 4, max (Real.exp 2 * c7c_mu D paperThin.θ l) (100 * Real.log D.N) =
        4096 * 24 * (max (Real.exp 2 * c7c_mu D paperThin.θ 0) (100 * Real.log D.N) *
          max (Real.exp 2 * c7c_mu D paperThin.θ 1) (100 * Real.log D.N) *
          max (Real.exp 2 * c7c_mu D paperThin.θ 2) (100 * Real.log D.N) *
          max (Real.exp 2 * c7c_mu D paperThin.θ 3) (100 * Real.log D.N)) := by
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_one, hf]
      norm_num
    rw [e]
    have e4 : Real.log D.N ^ (4 : ℝ) = Real.log D.N ^ (4 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (Real.log D.N) 4
    rw [e4, Real.rpow_zero, mul_one, one_mul] at hα
    exact h.trans hα
  refine ⟨ℤ, uRange D, fun u ω => ((4096 : ℕ) : ℝ) * ((4 : ℕ).factorial : ℝ) *
      ∏ l ∈ Finset.range 4, max (Real.exp 2 * c7c_mu D paperThin.θ l) (100 * Real.log D.N) <
      ((c7c_sel D u ω).card : ℝ), ?_, ?_⟩
  · intro ω hω
    unfold CaseEvent at hω
    push Not at hω
    obtain ⟨-, u, -, hu⟩ := hω
    have hmem : u ∈ uRange D := by
      by_contra hno
      have h0 := caseCount_eq_zero (D.kept_subset ω) hno 4 0
      rw [h0, Nat.cast_zero] at hu
      have hp := Real.rpow_nonneg hNpos.le (1 + 15 / 2 * paperThin.θ)
      linarith
    refine ⟨u, hmem, ?_⟩
    have hc : (caseCount D (D.kept ω) u 4 0 : ℝ) ≤ ((c7c_sel D u ω).card : ℝ) := by
      exact_mod_cast c7c_caseCount_le D ω u
    exact lt_of_le_of_lt hthr (lt_of_lt_of_le hu hc)
  · have hprob : ∀ u ∈ uRange D, (((D.thinLaw paperThin.θ).probability (fun ω =>
        ((4096 : ℕ) : ℝ) * ((4 : ℕ).factorial : ℝ) *
            ∏ l ∈ Finset.range 4,
              max (Real.exp 2 * c7c_mu D paperThin.θ l) (100 * Real.log D.N) <
          ((c7c_sel D u ω).card : ℝ)) : ℝ≥0) : ℝ) ≤
        (1 + (Fintype.card {c // c ∈ D.Cand} : ℝ)) ^ (4 - 1) *
          Real.exp (-(100 * Real.log D.N)) :=
      fun u _ => c7c_lemT D paperThin.θ u (100 * Real.log D.N) (by linarith)
    refine (Finset.sum_le_sum hprob).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hWn4 : D.Wn ≤ D.N ^ 4 := by
      have h1 : D.Wn ≤ D.P := by
        unfold StageData.Wn StageData.W
        omega
      exact h1.trans hD.hPhi
    have hb : D.A.card + 2 * (D.n * D.Wn) ≤ 6 * D.N ^ 5 := by
      have h1 : D.n * D.Wn ≤ 2 * D.N * D.N ^ 4 := Nat.mul_le_mul hn hWn4
      have h2 : D.N ≤ D.N ^ 5 := Nat.le_self_pow (by norm_num) _
      have h3 : 2 * D.N * D.N ^ 4 = 2 * D.N ^ 5 := by ring
      have h4 := hD.card
      linarith
    have hcardN : (uRange D).card ≤ (6 * D.N ^ 5) ^ 4 :=
      (uRange_card_le D).trans (Nat.pow_le_pow_left hb 4)
    have hcard : ((uRange D).card : ℝ) ≤ 1296 * (D.N : ℝ) ^ 20 := by
      have h : ((uRange D).card : ℝ) ≤ ((6 * D.N ^ 5) ^ 4 : ℕ) := by exact_mod_cast hcardN
      push_cast at h
      have e : (6 * (D.N : ℝ) ^ 5) ^ 4 = 1296 * (D.N : ℝ) ^ 20 := by ring
      linarith
    have hC : ((Fintype.card {c // c ∈ D.Cand} : ℕ) : ℝ) ≤ 2 * (D.N : ℝ) ^ 5 := by
      rw [Fintype.card_coe, thin_card_cand]
      have h1 : D.n * D.Wn ≤ 2 * D.N * D.N ^ 4 := Nat.mul_le_mul hn hWn4
      have h2 : ((D.n * D.Wn : ℕ) : ℝ) ≤ ((2 * D.N * D.N ^ 4 : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2 ⊢
      have e : 2 * (D.N : ℝ) * (D.N : ℝ) ^ 4 = 2 * (D.N : ℝ) ^ 5 := by ring
      linarith
    have hexp : Real.exp (-(100 * Real.log D.N)) = ((D.N : ℝ) ^ 100)⁻¹ := by
      have e1 : (D.N : ℝ) ^ (100 : ℝ) = (D.N : ℝ) ^ (100 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (D.N : ℝ) 100
      rw [← e1, ← Real.rpow_neg hNpos.le, Real.rpow_def_of_pos hNpos]
      congr 1
      ring
    rw [hexp]
    exact c7c_prob_num hN3 (Nat.cast_nonneg _) hcard (Nat.cast_nonneg _) hC

end T5

end Erdos1194Log
