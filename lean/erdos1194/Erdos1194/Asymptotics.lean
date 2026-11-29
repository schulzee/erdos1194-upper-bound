import Erdos1194.ToolStatements

/-!
# Erdős 1194, upper side: the asymptotic inequalities (module F1)

Proofs of the three frozen statements of `ToolStatements.lean`, section 2:

* `asymPowLog : AsymPowLog` — `c·N^a·(log N)^b ≤ c'·N^a'·(log N)^b'` for large `N`, if `a < a'`, `c' > 0`;
* `asymExp : AsymExp` — `exp(-c·N^b) ≤ N^(-m)` for large `N`, if `c, b > 0`;
* `stageNumerics : StageNumerics` — the numerical facts of PAPER_G §3–§4 on the data of a stage.

Helpers (prefix `asym_`):

* `asym_log_le_rpow` — `log N ≤ ε·N^δ` for large `N`;
* `asym_log_rpow_le_rpow` — `(log N)^r ≤ ε·N^δ` for large `N` (every real `r`);
* `asym_and` — two "for large `N`" statements hold together from the maximum of the thresholds;
* `asym_stage_*` — the stage facts with explicit thresholds (`41 ≤ N`, `200 ≤ N·C₁`), so that a
  later module can use them without the existential threshold of `StageNumerics`.
-/

namespace Erdos1194Log

open Finset
open scoped NNReal

/- ## 1. Thresholds -/

/-- Two statements "for all `N ≥ N₀`" hold together from the maximum of the two thresholds. -/
theorem asym_and {p q : ℕ → Prop} (hp : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → p N)
    (hq : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → q N) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → p N ∧ q N := by
  obtain ⟨N₁, h₁⟩ := hp
  obtain ⟨N₂, h₂⟩ := hq
  exact ⟨max N₁ N₂, fun N hN =>
    ⟨h₁ N (le_trans (le_max_left _ _) hN), h₂ N (le_trans (le_max_right _ _) hN)⟩⟩

/-- A property of real numbers that holds eventually holds for all natural numbers from a
threshold `N₀ ≥ k` on. -/
theorem asym_nat_of_eventually {p : ℝ → Prop} (h : ∀ᶠ x in Filter.atTop, p x) (k : ℕ) :
    ∃ N₀ : ℕ, k ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → p (N : ℝ) := by
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 h
  refine ⟨max k ⌈x₀⌉₊, le_max_left _ _, fun N hN => hx₀ N ?_⟩
  have h1 : (⌈x₀⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
  exact le_trans (Nat.le_ceil x₀) h1

/-- `(log N)^r ≤ ε·N^δ` for large `N` (`ε, δ > 0`, every real `r`); the threshold is at least 3. -/
theorem asym_log_rpow_le_rpow (r : ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Real.log N ^ r ≤ ε * (N : ℝ) ^ δ := by
  obtain ⟨N₀, h3, hN₀⟩ := asym_nat_of_eventually ((isLittleO_log_rpow_rpow_atTop r hδ).bound hε) 3
  refine ⟨N₀, h3, fun N hN => ?_⟩
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans h3 hN
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hb := hN₀ N hN
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hb
  exact hb

/-- `log N ≤ ε·N^δ` for large `N` (`ε, δ > 0`); the threshold is at least 1. -/
theorem asym_log_le_rpow {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Real.log N ≤ ε * (N : ℝ) ^ δ := by
  obtain ⟨N₀, h1, hN₀⟩ := asym_nat_of_eventually ((isLittleO_log_rpow_atTop hδ).bound hε) 1
  refine ⟨N₀, h1, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans h1 hN
  have hb := hN₀ N hN
  rw [Real.norm_of_nonneg (Real.log_nonneg hN1),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hb
  exact hb

/-- `|c|·(c'/(|c|+1)) ≤ c'` for `c' > 0`: the choice of `ε` in the two asymptotic statements. -/
theorem asym_abs_mul_div_le (c : ℝ) {c' : ℝ} (hc' : 0 < c') : |c| * (c' / (|c| + 1)) ≤ c' := by
  have h0 : 0 ≤ |c| := abs_nonneg c
  have h1 : 0 < |c| + 1 := by linarith
  rw [← mul_div_assoc, div_le_iff₀ h1]
  nlinarith

/- ## 2. `AsymPowLog` -/

/-- The algebra of `AsymPowLog`. -/
theorem asym_aux {c c' ε A Q R B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (h : Q ≤ ε * R) (hcε : |c| * ε ≤ c') : c * A * (Q * B) ≤ c' * (A * R) * B := by
  have hnn : 0 ≤ A * (Q * B) := mul_nonneg hA (mul_nonneg hQ hB)
  have h1 : c * (A * (Q * B)) ≤ |c| * (A * (Q * B)) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) hnn
  have h2 : Q * B ≤ ε * R * B := mul_le_mul_of_nonneg_right h hB
  have h3 : |c| * (A * (Q * B)) ≤ |c| * (A * (ε * R * B)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hA) (abs_nonneg c)
  have h4 : |c| * ε * (A * R * B) ≤ c' * (A * R * B) :=
    mul_le_mul_of_nonneg_right hcε (mul_nonneg (mul_nonneg hA hR) hB)
  calc c * A * (Q * B) = c * (A * (Q * B)) := by ring
    _ ≤ |c| * (A * (Q * B)) := h1
    _ ≤ |c| * (A * (ε * R * B)) := h3
    _ = |c| * ε * (A * R * B) := by ring
    _ ≤ c' * (A * R * B) := h4
    _ = c' * (A * R) * B := by ring

/-- Module F1, first statement. -/
theorem asymPowLog : AsymPowLog := by
  intro c c' a a' b b' hc' haa
  have hδ : 0 < a' - a := sub_pos.2 haa
  have hε : 0 < c' / (|c| + 1) := div_pos hc' (by positivity)
  obtain ⟨N₀, h3, hN₀⟩ := asym_log_rpow_le_rpow (b - b') hε hδ
  refine ⟨N₀, fun N hN => ?_⟩
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans h3 hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have e1 : Real.log N ^ b = Real.log N ^ (b - b') * Real.log N ^ b' := by
    rw [← Real.rpow_add hL]; congr 1; ring
  have e2 : (N : ℝ) ^ a' = (N : ℝ) ^ a * (N : ℝ) ^ (a' - a) := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  rw [e1, e2]
  exact asym_aux (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hL.le _)
    (Real.rpow_nonneg hL.le _) (Real.rpow_nonneg hNpos.le _) (hN₀ N hN)
    (asym_abs_mul_div_le c hc')

/- ## 3. `AsymExp` -/

/-- `m·log N ≤ c·N^b` for large `N` (`c, b > 0`, every real `m`); the threshold is at least 1. -/
theorem asym_mul_log_le (m : ℝ) {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → m * Real.log N ≤ c * (N : ℝ) ^ b := by
  have hε : 0 < c / (|m| + 1) := div_pos hc (by positivity)
  obtain ⟨N₀, h1, hN₀⟩ := asym_log_le_rpow hε hb
  refine ⟨N₀, h1, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans h1 hN
  have hL : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hR : 0 ≤ (N : ℝ) ^ b := Real.rpow_nonneg (by linarith) _
  calc m * Real.log N ≤ |m| * Real.log N := mul_le_mul_of_nonneg_right (le_abs_self m) hL
    _ ≤ |m| * (c / (|m| + 1) * (N : ℝ) ^ b) :=
        mul_le_mul_of_nonneg_left (hN₀ N hN) (abs_nonneg m)
    _ = |m| * (c / (|m| + 1)) * (N : ℝ) ^ b := by ring
    _ ≤ c * (N : ℝ) ^ b := mul_le_mul_of_nonneg_right (asym_abs_mul_div_le m hc) hR

/-- Module F1, second statement. -/
theorem asymExp : AsymExp := by
  intro c b m hc hb
  obtain ⟨N₀, h1, hN₀⟩ := asym_mul_log_le m hc hb
  refine ⟨N₀, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans h1 hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have h := hN₀ N hN
  rw [Real.rpow_def_of_pos hNpos (-m), Real.exp_le_exp]
  have e : Real.log N * -m = -(m * Real.log N) := by ring
  rw [e]
  linarith

/- ## 4. `StageNumerics`: the facts with explicit thresholds -/

/-- `W = P - 2N` as a real number. -/
theorem asym_stage_W_cast (D : StageData) : (D.W : ℝ) = (D.P : ℝ) - 2 * (D.N : ℝ) := by
  unfold StageData.W; push_cast; ring

/-- `log N ≥ 1` for `N ≥ 3`. -/
theorem asym_one_le_log {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log N := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h := Real.exp_one_lt_d9
  have h' : (2.7182818286 : ℝ) ≤ 3 := by norm_num
  linarith

/-- `P ≥ C₁·N²` from `P ≥ C₁·N³/log N` (`N ≥ 3`). -/
theorem asym_stage_P_ge (D : StageData) {C₁ : ℝ} (hN : 3 ≤ D.N)
    (hPlo : C₁ * (D.N : ℝ) ^ 3 / Real.log D.N ≤ D.P) : C₁ * (D.N : ℝ) ^ 2 ≤ D.P := by
  have hN3 : (3 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (D.N : ℝ) := by linarith
  have hL : 0 < Real.log D.N := Real.log_pos (by linarith)
  have hLN : Real.log D.N ≤ (D.N : ℝ) := by
    have := Real.log_le_sub_one_of_pos hNpos
    linarith
  have h1 : C₁ * (D.N : ℝ) ^ 3 ≤ (D.P : ℝ) * Real.log D.N := (div_le_iff₀ hL).1 hPlo
  have h2 : (D.P : ℝ) * Real.log D.N ≤ (D.P : ℝ) * (D.N : ℝ) :=
    mul_le_mul_of_nonneg_left hLN (Nat.cast_nonneg _)
  have h3 : (D.N : ℝ) * (C₁ * (D.N : ℝ) ^ 2) ≤ (D.N : ℝ) * (D.P : ℝ) := by
    have e : (D.N : ℝ) * (C₁ * (D.N : ℝ) ^ 2) = C₁ * (D.N : ℝ) ^ 3 := by ring
    rw [e]; linarith
  exact le_of_mul_le_mul_left h3 hNpos

/-- `P ≥ 200·N` if `N ≥ 3` and `N·C₁ ≥ 200`. -/
theorem asym_stage_P_ge_200 (D : StageData) {C₁ : ℝ} (hN : 3 ≤ D.N)
    (hNC : 200 ≤ (D.N : ℝ) * C₁) (hPlo : C₁ * (D.N : ℝ) ^ 3 / Real.log D.N ≤ D.P) :
    200 * (D.N : ℝ) ≤ D.P := by
  have h1 := asym_stage_P_ge D hN hPlo
  have h2 : 200 * (D.N : ℝ) ≤ (D.N : ℝ) * C₁ * (D.N : ℝ) :=
    mul_le_mul_of_nonneg_right hNC (Nat.cast_nonneg _)
  have e : (D.N : ℝ) * C₁ * (D.N : ℝ) = C₁ * (D.N : ℝ) ^ 2 := by ring
  linarith

/-- `|Φ₀| ≤ |A|² + 4N + 1` (no Sidon hypothesis). -/
theorem asym_stage_card_Phi0_le (D : StageData) :
    D.Phi0.card ≤ D.A.card * D.A.card + (4 * D.N + 1) := by
  unfold StageData.Phi0
  refine (card_union_le _ _).trans (add_le_add ?_ ?_)
  · unfold diffs
    refine card_image_le.trans ?_
    rw [offDiag_card]
    exact Nat.sub_le _ _
  · rw [Int.card_Icc]
    omega

/-- `|Φ₀| ≤ 4.1·N²` if `|A| ≤ 2N` and `N ≥ 41`. -/
theorem asym_stage_card_Phi0 (D : StageData) (hN : 41 ≤ D.N) (hA : D.A.card ≤ 2 * D.N) :
    (D.Phi0.card : ℝ) ≤ 4.1 * (D.N : ℝ) ^ 2 := by
  have hN41 : (41 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast hN
  have hNnn : (0 : ℝ) ≤ (D.N : ℝ) := Nat.cast_nonneg _
  have hc : (D.Phi0.card : ℝ) ≤ (D.A.card : ℝ) * (D.A.card : ℝ) + (4 * (D.N : ℝ) + 1) := by
    exact_mod_cast asym_stage_card_Phi0_le D
  have hAc : (D.A.card : ℝ) ≤ 2 * (D.N : ℝ) := by exact_mod_cast hA
  have h1 : (D.A.card : ℝ) * (D.A.card : ℝ) ≤ 2 * (D.N : ℝ) * (2 * (D.N : ℝ)) :=
    mul_le_mul hAc hAc (Nat.cast_nonneg _) (by linarith)
  have h2 : (D.N : ℝ) * 41 ≤ (D.N : ℝ) * (D.N : ℝ) := mul_le_mul_of_nonneg_left hN41 hNnn
  have e : (4.1 : ℝ) = 41 / 10 := by norm_num
  rw [e]
  nlinarith

/-- `n = |I| ≤ 2N` if every class is in `[1, 2N]`. -/
theorem asym_stage_n_le (D : StageData) (hI : ∀ d ∈ D.I, 1 ≤ d ∧ d ≤ 2 * (D.N : ℤ)) :
    D.n ≤ 2 * D.N := by
  have hsub : D.I ⊆ Finset.Icc (1 : ℤ) (2 * (D.N : ℤ)) := fun d hd =>
    Finset.mem_Icc.2 (hI d hd)
  have h := card_le_card hsub
  rw [Int.card_Icc] at h
  unfold StageData.n
  omega

/-- `D₀ = N^θ ≤ N` for `θ ≤ 1`, `N ≥ 1`. -/
theorem asym_stage_D0_le_N (D : StageData) {θ : ℝ} (hθ : θ ≤ 1) (hN : 1 ≤ D.N) :
    D.D0 θ ≤ (D.N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast hN
  unfold StageData.D0
  calc (D.N : ℝ) ^ θ ≤ (D.N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hθ
    _ = (D.N : ℝ) := Real.rpow_one _

/-- The cut at 1 in `keepProb` is inactive if `0 < W` and `D₀ ≤ W`. -/
theorem asym_stage_keepProb (D : StageData) {θ : ℝ} (hW : (0 : ℝ) < D.W) (h : D.D0 θ ≤ D.W) :
    ((D.keepProb θ : ℝ≥0) : ℝ) = D.D0 θ / D.W := by
  have hq0 : 0 ≤ D.D0 θ / D.W :=
    div_nonneg (by unfold StageData.D0; exact Real.rpow_nonneg (Nat.cast_nonneg _) _) hW.le
  have hq1 : D.D0 θ / D.W ≤ 1 := (div_le_one hW).2 h
  unfold StageData.keepProb
  rw [NNReal.coe_min, Real.coe_toNNReal _ hq0, NNReal.coe_one, min_eq_right hq1]

/-- `η_N = N³/W ≤ 1.02·log N/C₁` if `W ≥ 0.99·P > 0` and `P ≥ C₁·N³/log N`. -/
theorem asym_stage_eta (D : StageData) {C₁ : ℝ} (hC : 0 < C₁) (hN : 3 ≤ D.N)
    (hW : (0 : ℝ) < D.W) (hW99 : 99 / 100 * (D.P : ℝ) ≤ D.W)
    (hPlo : C₁ * (D.N : ℝ) ^ 3 / Real.log D.N ≤ D.P) :
    (D.N : ℝ) ^ 3 / D.W ≤ 1.02 * Real.log D.N / C₁ := by
  have hN3 : (3 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast hN
  have hL : 0 < Real.log D.N := Real.log_pos (by linarith)
  have h1 : C₁ * (D.N : ℝ) ^ 3 ≤ (D.P : ℝ) * Real.log D.N := (div_le_iff₀ hL).1 hPlo
  have h2 : Real.log D.N * (99 / 100 * (D.P : ℝ)) ≤ Real.log D.N * (D.W : ℝ) :=
    mul_le_mul_of_nonneg_left hW99 hL.le
  have h3 : 0 ≤ C₁ * (D.N : ℝ) ^ 3 := by positivity
  have key : (D.N : ℝ) ^ 3 * C₁ ≤ 51 / 50 * (Real.log D.N * (D.W : ℝ)) := by nlinarith
  have e : (1.02 : ℝ) = 51 / 50 := by norm_num
  rw [e, div_le_iff₀ hW]
  have e2 : 51 / 50 * Real.log D.N / C₁ * (D.W : ℝ) =
      51 / 50 * (Real.log D.N * (D.W : ℝ)) / C₁ := by ring
  rw [e2, le_div_iff₀ hC]
  exact key

/- ## 5. `StageNumerics` -/

/-- Module F1, third statement.  The threshold is `N* = max(41, ⌈200/C₁⌉)`; it does not depend
on `θ` or `σ`. -/
theorem stageNumerics : StageNumerics := by
  intro C₁ σ θ hC _ hθ1
  refine ⟨max 41 ⌈200 / C₁⌉₊, fun D h => ?_⟩
  have hN41 : 41 ≤ D.N := le_trans (le_max_left _ _) h.hN
  have hN3 : 3 ≤ D.N := by omega
  have hNC0 : 200 / C₁ ≤ (D.N : ℝ) := by
    have h1 : (⌈200 / C₁⌉₊ : ℝ) ≤ (D.N : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) h.hN
    exact le_trans (Nat.le_ceil _) h1
  have hNC : 200 ≤ (D.N : ℝ) * C₁ := (div_le_iff₀ hC).1 hNC0
  have hNR : (41 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast hN41
  have hP200 := asym_stage_P_ge_200 D hN3 hNC h.hPlo
  have hWc := asym_stage_W_cast D
  have hW99 : 99 / 100 * (D.P : ℝ) ≤ D.W := by rw [hWc]; linarith
  have hWN : (D.N : ℝ) ≤ D.W := by rw [hWc]; linarith
  have hWpos : (0 : ℝ) < D.W := by linarith
  have hD0 : D.D0 θ ≤ D.W := le_trans (asym_stage_D0_le_N D hθ1.le (by omega)) hWN
  have e : (0.99 : ℝ) = 99 / 100 := by norm_num
  refine ⟨hN3, asym_one_le_log hN3, ?_, asym_stage_eta D hC hN3 hWpos hW99 h.hPlo,
    asym_stage_card_Phi0 D hN41 h.card,
    asym_stage_n_le D (fun d hd => ⟨(h.hI d hd).1, (h.hI d hd).2.1⟩), hD0,
    asym_stage_keepProb D hWpos hD0⟩
  rw [e]
  exact hW99

end Erdos1194Log
