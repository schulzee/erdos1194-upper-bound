import Erdos1194.STT.Statements

/-!
# Erdős 1194, upper side: the weight recursion (STT_PROOF §7, Lemma R6)

`weightRecursion_of`: Lemma R0 (c) (`RoundDeterministic`) and the conditions (n1), (n2)
(`Numerics`) give `WeightRecursion`: for an outcome with Claim B, a new state has (J3).

The proof needs only (B-i) for `j ∈ {2, 3, 4}`, (B-ii) for `j ∈ {2, 3}` and (B-iii) for `j = 2`.
It does not use Claim A (the lists of the new state are a hypothesis: `IsNext`), and the threshold
is `ℓ₀ = 0`.

Sections:

* §1  real arithmetic: `weight_inv_pow_le` (`(1 - θ)^{-m} ≤ 1 + mθ + 11θ²` for `m ≤ 3`),
      `weight_factor`, `weight_arith` (the normalized recursion), `weight_real` (the recursion
      with the degrees and the two list sizes);
* §2  combinatorial facts: `weight_listed_next`, `weight_Rj_empty` (no residue has 5 or more
      members), `weight_d_zero`, `weight_S1_zero`, `weight_S2_zero`;
* §3  the theorem.
-/

namespace Erdos1194Log
namespace STT

open Finset

/- ## 1. Real arithmetic -/

/-- `(1 - θ)^{-m} ≤ 1 + m·θ + 11·θ²` for `m ∈ {1, 2, 3}` and `0 ≤ θ ≤ 1/10`. -/
theorem weight_inv_pow_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 10) :
    (1 - θ)⁻¹ ≤ 1 + θ + 11 * θ ^ 2 ∧ ((1 - θ)⁻¹) ^ 2 ≤ 1 + 2 * θ + 11 * θ ^ 2 ∧
      ((1 - θ)⁻¹) ^ 3 ≤ 1 + 3 * θ + 11 * θ ^ 2 := by
  have hpos : 0 < 1 - θ := by linarith
  have hinv : (1 - θ)⁻¹ * (1 - θ) = 1 := inv_mul_cancel₀ hpos.ne'
  have hsq : θ ^ 2 ≤ 1 / 100 := by nlinarith
  have hcu : θ ^ 3 ≤ 1 / 1000 := by nlinarith [mul_nonneg h0 h0]
  have hsq0 : 0 ≤ θ ^ 2 := sq_nonneg θ
  have hcu0 : 0 ≤ θ ^ 3 := pow_nonneg h0 3
  refine ⟨?_, ?_, ?_⟩
  · refine le_of_mul_le_mul_right ?_ hpos
    rw [hinv]
    nlinarith [mul_nonneg hsq0 (by linarith : (0 : ℝ) ≤ 10 - 11 * θ)]
  · refine le_of_mul_le_mul_right ?_ (pow_pos hpos 2)
    rw [← mul_pow, hinv, one_pow]
    nlinarith [mul_nonneg hsq0 (by linarith : (0 : ℝ) ≤ 8 - 20 * θ + 11 * θ ^ 2)]
  · refine le_of_mul_le_mul_right ?_ (pow_pos hpos 3)
    rw [← mul_pow, hinv, one_pow]
    nlinarith [mul_nonneg hsq0 (by linarith : (0 : ℝ) ≤ 5 - 25 * θ + 30 * θ ^ 2 - 11 * θ ^ 3)]

/-- `t ≤ 1 + b`, `0 ≤ a ≤ 1`, `0 ≤ b` and `a + b ≤ q` give `t·a ≤ q`. -/
theorem weight_factor {t a b q : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (ht : t ≤ 1 + b)
    (hq : a + b ≤ q) : t * a ≤ q := by
  nlinarith [mul_le_mul_of_nonneg_right ht ha0, mul_nonneg hb (sub_nonneg.2 ha1)]

/-- The normalized weight recursion.  `x_j = d_j/λ^(j-1)`, `y_j = d′_j/λ^(j-1)`, `γ = 1/100`,
`δ = 1/1000`, `θ = ε·ω + γ·ε`. -/
theorem weight_arith {ε ω θ x2 x3 x4 y2 y3 y4 : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hω : 0 < ω)
    (hθ : θ = ε * ω + ε / 100) (hθ1 : θ ≤ 1 / 10) (h1b : 3 * (ε * ω) + ε ≤ 1)
    (hn2 : 11 * θ ^ 2 ≤ ε / 100)
    (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hx4 : 0 ≤ x4) (hw : x2 + 2 * x3 + 3 * x4 ≤ ω)
    (hy2 : y2 ≤ x2 * (1 - (ε * ω + ε)) + 2 * ε * x3 + 8 * (ε * ω / 1000))
    (hy3 : y3 ≤ x3 * (1 - 2 * (ε * ω + ε)) + 3 * ε * x4 + 8 * (ε * ω / 1000))
    (hy4 : y4 ≤ x4 * (1 - 3 * (ε * ω + ε)) + 8 * (ε * ω / 1000)) :
    (1 - θ)⁻¹ * y2 + 2 * ((1 - θ)⁻¹) ^ 2 * y3 + 3 * ((1 - θ)⁻¹) ^ 3 * y4 ≤ ω * (1 - ε / 2) := by
  have hκ : 0 ≤ ε * ω := (mul_pos hε0 hω).le
  have hθ0 : 0 ≤ θ := by rw [hθ]; linarith
  obtain ⟨hT1, hT2, hT3⟩ := weight_inv_pow_le hθ0 hθ1
  have hsq0 : 0 ≤ θ ^ 2 := sq_nonneg θ
  have hpos : 0 < 1 - θ := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 - θ)⁻¹ := ⟨_, rfl⟩
  rw [← ht] at hT1 hT2 hT3 ⊢
  have ht1 : 1 ≤ t := by rw [ht]; exact (one_le_inv₀ hpos).2 (by linarith)
  have ht0 : 0 ≤ t := by linarith
  have ht12 : t ≤ t ^ 2 := by nlinarith
  have ht23 : t ^ 2 ≤ t ^ 3 := by nlinarith [sq_nonneg t]
  -- the factors `t^m·(1 - m·κ - ε) ≤ 1 - ε + 4·γ·ε`
  have hc1 : t * (1 - (ε * ω + ε)) ≤ 1 - ε + ε / 25 :=
    weight_factor (b := θ + 11 * θ ^ 2) (by linarith) (by linarith) (by linarith)
      (by linarith) (by rw [hθ] at hn2 ⊢; linarith)
  have hc2 : t ^ 2 * (1 - 2 * (ε * ω) - ε) ≤ 1 - ε + ε / 25 :=
    weight_factor (b := 2 * θ + 11 * θ ^ 2) (by linarith) (by linarith) (by linarith)
      (by linarith) (by rw [hθ] at hn2 ⊢; linarith)
  have hc3 : t ^ 3 * (1 - 3 * (ε * ω) - ε) ≤ 1 - ε + ε / 25 :=
    weight_factor (b := 3 * θ + 11 * θ ^ 2) (by linarith) (by linarith) (by linarith)
      (by linarith) (by rw [hθ] at hn2 ⊢; linarith)
  -- the products
  have p2 := mul_le_mul_of_nonneg_left hc1 hx2
  have p3 := mul_le_mul_of_nonneg_left hc2 hx3
  have p4 := mul_le_mul_of_nonneg_left hc3 hx4
  have s3 := mul_le_mul_of_nonneg_left ht12 (mul_nonneg hx3 hε0.le)
  have s4 := mul_le_mul_of_nonneg_left ht23 (mul_nonneg hx4 hε0.le)
  have e1 := mul_le_mul_of_nonneg_left (by linarith : t ≤ 141 / 100) hκ
  have e2 := mul_le_mul_of_nonneg_left (by linarith : t ^ 2 ≤ 141 / 100) hκ
  have e3 := mul_le_mul_of_nonneg_left (by linarith : t ^ 3 ≤ 141 / 100) hκ
  have q2 := mul_le_mul_of_nonneg_left hy2 ht0
  have q3 := mul_le_mul_of_nonneg_left hy3 (sq_nonneg t)
  have q4 := mul_le_mul_of_nonneg_left hy4 (pow_nonneg ht0 3)
  have hq := mul_le_mul_of_nonneg_left hw (by linarith : (0 : ℝ) ≤ 1 - ε + ε / 25)
  linarith [p2, p3, p4, s3, s4, e1, e2, e3, q2, q3, q4, hq, hκ]

/-- The weight recursion with the degrees: `D_j = d_j(c)`, `E_j = d′_j(c)`, `lam = λ`,
`lam' = λ′ ≥ λ·(1 - θ)`. -/
theorem weight_real {ε ω θ lam lam' D2 D3 D4 E2 E3 E4 : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hω : 0 < ω) (hθ : θ = ε * ω + ε / 100) (hθ1 : θ ≤ 1 / 10) (h1b : 3 * (ε * ω) + ε ≤ 1)
    (hn2 : 11 * θ ^ 2 ≤ ε / 100) (hlam : 0 < lam) (hlam' : lam * (1 - θ) ≤ lam')
    (hD2 : 0 ≤ D2) (hD3 : 0 ≤ D3) (hD4 : 0 ≤ D4) (hE2 : 0 ≤ E2) (hE3 : 0 ≤ E3) (hE4 : 0 ≤ E4)
    (hw : D2 / lam + 2 * D3 / lam ^ 2 + 3 * D4 / lam ^ 3 ≤ ω)
    (h2 : E2 ≤ D2 * (1 - (ε * ω + ε)) + 2 * D3 * (ε / lam) + 8 * (ε * ω / 1000 * lam))
    (h3 : E3 ≤ D3 * (1 - 2 * (ε * ω + ε)) + 3 * D4 * (ε / lam) + 8 * (ε * ω / 1000 * lam ^ 2))
    (h4 : E4 ≤ D4 * (1 - 3 * (ε * ω + ε)) + 8 * (ε * ω / 1000 * lam ^ 3)) :
    E2 / lam' + 2 * E3 / lam' ^ 2 + 3 * E4 / lam' ^ 3 ≤ ω * (1 - ε / 2) := by
  have hκ : 0 ≤ ε * ω := (mul_pos hε0 hω).le
  have hpos : 0 < 1 - θ := by linarith
  have hμ : 0 < lam * (1 - θ) := mul_pos hlam hpos
  have hne : lam ≠ 0 := hlam.ne'
  have hne' : 1 - θ ≠ 0 := hpos.ne'
  -- the new list size
  have a2 : E2 / lam' ≤ (1 - θ)⁻¹ * (E2 / lam) := by
    have h := div_le_div_of_nonneg_left hE2 hμ hlam'
    have e : E2 / (lam * (1 - θ)) = (1 - θ)⁻¹ * (E2 / lam) := by field_simp
    linarith
  have a3 : 2 * E3 / lam' ^ 2 ≤ 2 * ((1 - θ)⁻¹) ^ 2 * (E3 / lam ^ 2) := by
    have h := div_le_div_of_nonneg_left (by linarith : (0 : ℝ) ≤ 2 * E3) (pow_pos hμ 2)
      (pow_le_pow_left₀ hμ.le hlam' 2)
    have e : 2 * E3 / (lam * (1 - θ)) ^ 2 = 2 * ((1 - θ)⁻¹) ^ 2 * (E3 / lam ^ 2) := by
      field_simp
    linarith
  have a4 : 3 * E4 / lam' ^ 3 ≤ 3 * ((1 - θ)⁻¹) ^ 3 * (E4 / lam ^ 3) := by
    have h := div_le_div_of_nonneg_left (by linarith : (0 : ℝ) ≤ 3 * E4) (pow_pos hμ 3)
      (pow_le_pow_left₀ hμ.le hlam' 3)
    have e : 3 * E4 / (lam * (1 - θ)) ^ 3 = 3 * ((1 - θ)⁻¹) ^ 3 * (E4 / lam ^ 3) := by
      field_simp
    linarith
  -- the normalized inequalities
  have y2 : E2 / lam ≤ D2 / lam * (1 - (ε * ω + ε)) + 2 * ε * (D3 / lam ^ 2) +
      8 * (ε * ω / 1000) := by
    have h := div_le_div_of_nonneg_right h2 hlam.le
    have e : (D2 * (1 - (ε * ω + ε)) + 2 * D3 * (ε / lam) + 8 * (ε * ω / 1000 * lam)) / lam =
        D2 / lam * (1 - (ε * ω + ε)) + 2 * ε * (D3 / lam ^ 2) + 8 * (ε * ω / 1000) := by
      field_simp
    linarith
  have y3 : E3 / lam ^ 2 ≤ D3 / lam ^ 2 * (1 - 2 * (ε * ω + ε)) + 3 * ε * (D4 / lam ^ 3) +
      8 * (ε * ω / 1000) := by
    have h := div_le_div_of_nonneg_right h3 (pow_pos hlam 2).le
    have e : (D3 * (1 - 2 * (ε * ω + ε)) + 3 * D4 * (ε / lam) + 8 * (ε * ω / 1000 * lam ^ 2)) /
        lam ^ 2 =
        D3 / lam ^ 2 * (1 - 2 * (ε * ω + ε)) + 3 * ε * (D4 / lam ^ 3) + 8 * (ε * ω / 1000) := by
      field_simp
    linarith
  have y4 : E4 / lam ^ 3 ≤ D4 / lam ^ 3 * (1 - 3 * (ε * ω + ε)) + 8 * (ε * ω / 1000) := by
    have h := div_le_div_of_nonneg_right h4 (pow_pos hlam 3).le
    have e : (D4 * (1 - 3 * (ε * ω + ε)) + 8 * (ε * ω / 1000 * lam ^ 3)) / lam ^ 3 =
        D4 / lam ^ 3 * (1 - 3 * (ε * ω + ε)) + 8 * (ε * ω / 1000) := by
      field_simp
    linarith
  have hw' : D2 / lam + 2 * (D3 / lam ^ 2) + 3 * (D4 / lam ^ 3) ≤ ω := by
    have e : D2 / lam + 2 * (D3 / lam ^ 2) + 3 * (D4 / lam ^ 3) =
        D2 / lam + 2 * D3 / lam ^ 2 + 3 * D4 / lam ^ 3 := by ring
    linarith
  have main := weight_arith hε0 hε1 hω hθ hθ1 h1b hn2 (div_nonneg hD2 hlam.le)
    (div_nonneg hD3 (pow_pos hlam 2).le) (div_nonneg hD4 (pow_pos hlam 3).le) hw' y2 y3 y4
  linarith

/- ## 2. Combinatorial facts -/

section Comb

variable {V K : Type} [DecidableEq V] [DecidableEq K]
variable (S : StarSystem V K) (ℓ : ℕ) (X : State V K) (o : X.Coord → Bool)

/-- A listed candidate of a new state was listed before. -/
theorem weight_listed_next {X' : State V K} (hN : X.IsNext S ℓ o X') {c : V}
    (hc : c ∈ X'.listed) : c ∈ X.listed := by
  classical
  obtain ⟨hU, -, -, hL, -, -⟩ := hN
  obtain ⟨d, hd, hcd⟩ := mem_biUnion.mp hc
  rw [hU] at hd
  have hsurv := mem_filter.mp ((hL d hd).1 hcd)
  exact mem_biUnion.mpr ⟨d, (mem_filter.mp hd).1, hsurv.1⟩

/-- No live conflict has a residue with 5 or more members. -/
theorem weight_Rj_empty {i : ℕ} (hi : 5 ≤ i) (c : V) : X.Rj S i c = ∅ := by
  refine filter_eq_empty_iff.mpr ?_
  rintro R hR ⟨-, hcard⟩
  have hconf : R ∈ S.conf := (mem_filter.mp hR).1
  have h4 := (S.conf_card R hconf).2
  have hle : (R \ X.M S).card ≤ R.card := card_le_card sdiff_subset
  have hcard' : (R \ X.M S).card = i := hcard
  omega

/-- `d_i(c) = 0` for `i ≥ 5`. -/
theorem weight_d_zero {i : ℕ} (hi : 5 ≤ i) (c : V) : X.d S i c = 0 := by
  unfold State.d
  rw [weight_Rj_empty S X hi c, card_empty]

/-- `S¹_i(c) = 0` for `i ≥ 5`. -/
theorem weight_S1_zero {i : ℕ} (hi : 5 ≤ i) (c : V) : X.S1 S o i c = 0 := by
  unfold State.S1
  rw [weight_Rj_empty S X hi c, sum_empty]

/-- `S²_i(c) = 0` for `i ≥ 5`. -/
theorem weight_S2_zero {i : ℕ} (hi : 5 ≤ i) (c : V) : X.S2 S o i c = 0 := by
  unfold State.S2
  rw [weight_Rj_empty S X hi c, sum_empty]

end Comb

/- ## 3. Lemma R6 -/

/-- **Lemma R6** (STT_PROOF §7).  The hypothesis on Claim A is not used, and only the parts of
Claim B that the paper names are used. -/
theorem weightRecursion_of_parts (hR0 : RoundDeterministic) (hNum : Numerics) :
    WeightRecursion := by
  intro k a
  refine ⟨0, ?_⟩
  intro V K _ _ S ℓ X _ ctx o X' hN _ hB c hc
  have nc := hNum k a ℓ X.lam X.om ctx.hk ctx.ha ctx.rc
  obtain ⟨-, -, -, -, hdeg⟩ := hR0 V K S ℓ X ctx.isState o X' hN
  have hcX : c ∈ X.listed := weight_listed_next S ℓ X o hN hc
  obtain ⟨-, -, hom0, -, -, hJ3⟩ := ctx.isState
  have hw : X.w S c ≤ X.om := hJ3 c hcX
  obtain ⟨-, -, -, -, hlam', hom'⟩ := hN
  -- Lemma R0 (c)
  have h2 : X'.d S 2 c + X.Xj S o 2 c ≤ X.d S 2 c + X.S1 S o 3 c + X.S2 S o 4 c :=
    hdeg c hc 2 (by norm_num) (by norm_num)
  have h3 : X'.d S 3 c + X.Xj S o 3 c ≤ X.d S 3 c + X.S1 S o 4 c + X.S2 S o 5 c :=
    hdeg c hc 3 (by norm_num) (by norm_num)
  have h4 : X'.d S 4 c + X.Xj S o 4 c ≤ X.d S 4 c + X.S1 S o 5 c + X.S2 S o 6 c :=
    hdeg c hc 4 (by norm_num) (by norm_num)
  rw [weight_S2_zero S X o (by norm_num) c] at h3
  rw [weight_S1_zero S X o (by norm_num) c, weight_S2_zero S X o (by norm_num) c] at h4
  have h2r : (X'.d S 2 c : ℝ) + X.Xj S o 2 c ≤ X.d S 2 c + X.S1 S o 3 c + X.S2 S o 4 c := by
    exact_mod_cast h2
  have h3r : (X'.d S 3 c : ℝ) + X.Xj S o 3 c ≤ X.d S 3 c + X.S1 S o 4 c := by
    exact_mod_cast h3
  have h4r : (X'.d S 4 c : ℝ) + X.Xj S o 4 c ≤ X.d S 4 c := by
    exact_mod_cast h4
  -- Claim B
  have hκ : X.kap ℓ = eps ℓ * X.om := rfl
  have hp : X.pSel ℓ = eps ℓ / X.lam := rfl
  have e2 : X.err ℓ 2 = eps ℓ * X.om / 1000 * X.lam := by
    show delta * eps ℓ * X.om * (X.lam : ℝ) ^ 1 = _
    unfold delta
    ring
  have e3 : X.err ℓ 3 = eps ℓ * X.om / 1000 * (X.lam : ℝ) ^ 2 := by
    show delta * eps ℓ * X.om * (X.lam : ℝ) ^ 2 = _
    unfold delta
    ring
  have e4 : X.err ℓ 4 = eps ℓ * X.om / 1000 * (X.lam : ℝ) ^ 3 := by
    show delta * eps ℓ * X.om * (X.lam : ℝ) ^ 3 = _
    unfold delta
    ring
  have b2 := hB c hcX 2 (by norm_num) (by norm_num)
  have b3 := hB c hcX 3 (by norm_num) (by norm_num)
  have b4 := hB c hcX 4 (by norm_num) (by norm_num)
  have b2i : (((2 : ℕ) : ℝ) - 1) * (X.kap ℓ + eps ℓ) * (X.d S 2 c : ℝ) - 6 * X.err ℓ 2 ≤
      (X.Xj S o 2 c : ℝ) := b2.1
  have b2ii : (X.S1 S o 3 c : ℝ) ≤ ((2 : ℕ) : ℝ) * (X.d S 3 c : ℝ) * X.pSel ℓ + X.err ℓ 2 :=
    b2.2.1
  have b2iii : (X.S2 S o 4 c : ℝ) ≤ X.err ℓ 2 := b2.2.2
  have b3i : (((3 : ℕ) : ℝ) - 1) * (X.kap ℓ + eps ℓ) * (X.d S 3 c : ℝ) - 6 * X.err ℓ 3 ≤
      (X.Xj S o 3 c : ℝ) := b3.1
  have b3ii : (X.S1 S o 4 c : ℝ) ≤ ((3 : ℕ) : ℝ) * (X.d S 4 c : ℝ) * X.pSel ℓ + X.err ℓ 3 :=
    b3.2.1
  have b4i : (((4 : ℕ) : ℝ) - 1) * (X.kap ℓ + eps ℓ) * (X.d S 4 c : ℝ) - 6 * X.err ℓ 4 ≤
      (X.Xj S o 4 c : ℝ) := b4.1
  push_cast at b2i b2ii b3i b3ii b4i
  rw [hκ] at b2i b3i b4i
  rw [hp] at b2ii b3ii
  rw [e2] at b2i b2ii b2iii
  rw [e3] at b3i b3ii
  rw [e4] at b4i
  -- the numerical conditions
  have hε0 : 0 < eps ℓ := nc.eps_pos
  have hlam1 : (1 : ℝ) ≤ X.lam := nc.lam_ge
  have hlam0 : (0 : ℝ) < X.lam := by linarith
  have hκ0 : 0 ≤ eps ℓ * X.om := (mul_pos hε0 hom0).le
  have hθ : eps ℓ * X.om + gamma * eps ℓ = eps ℓ * X.om + eps ℓ / 100 := by
    unfold gamma
    ring
  have hθ1 : eps ℓ * X.om + eps ℓ / 100 ≤ 1 / 10 := by
    rw [← hθ]
    exact nc.n1a
  have hn2 : 11 * (eps ℓ * X.om + eps ℓ / 100) ^ 2 ≤ eps ℓ / 100 := by
    have h := nc.n2
    rw [hθ] at h
    unfold gamma at h
    linarith
  -- the new list size
  have hceil : (X.lam : ℝ) * (1 - (eps ℓ * X.om + eps ℓ / 100)) ≤ (X'.lam : ℝ) := by
    rw [hlam']
    unfold nextLam
    refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
    unfold gamma
    ring
  have he2 : 0 ≤ eps ℓ * X.om / 1000 * (X.lam : ℝ) := by positivity
  have he3 : 0 ≤ eps ℓ * X.om / 1000 * (X.lam : ℝ) ^ 2 := by positivity
  have he4 : 0 ≤ eps ℓ * X.om / 1000 * (X.lam : ℝ) ^ 3 := by positivity
  show X'.w S c ≤ X'.om
  rw [hom']
  unfold State.w at hw ⊢
  exact weight_real hε0 nc.eps_le hom0 rfl hθ1 nc.n1b hn2 hlam0 hceil
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hw
    (by linarith) (by linarith) (by linarith)

end STT

/-- **Lemma R6**: the acceptance form. -/
theorem weightRecursion_of : STT.RoundDeterministic → STT.Numerics → STT.WeightRecursion :=
  STT.weightRecursion_of_parts

end Erdos1194Log
