import Erdos1194.Thin4ab
import Erdos1194.Cover
import Erdos1194.Asymptotics
import Erdos1194.CommonTriples

/-!
# Erdős 1194, upper side: Lemma 4⁺ (h), (i) (package B3)

Source: STT_PROOF §10.3.  Prefix of the helpers: `thinhi_`.

* §1 `thinhi_cover`: the covering step (deterministic).  If a family of non-empty sets with at most
  `r` elements has no `t + 1` pairwise disjoint members inside `Ω'`, then a set `Y ⊆ Ω'` with at
  most `r·t` elements meets every member inside `Ω'`.
* §2 `thinhi_prob_disjoint`: the probability that a family of sets of candidates has `t` pairwise
  disjoint kept members is at most `(Σ_S p^|S|)^t / t!`; `thinhi_sum_le`: the union bound.
* §3 the numerical facts of a stage (`thinhi_stage`).
* §4 the set `thinhi_reach` of the further members of the quadruples through `c` and a member of `Y`.
* §5 item (h); §6 item (i).

No `sorry`.
-/

namespace Erdos1194Log

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

/- ## 1. The covering step -/

/-- The covering step.  `Fam` is a family of non-empty sets with at most `r` elements.  If there
are no `t + 1` pairwise disjoint members inside `Ω'`, then some `Y ⊆ Ω'` with `|Y| ≤ r·t` meets
every member that is inside `Ω'`.  (`Y` is the union of a maximal disjoint subfamily.) -/
theorem thinhi_cover {α : Type*} [DecidableEq α] (Fam : Finset (Finset α)) (Ω' : Finset α)
    (r t : ℕ) (hcard : ∀ S ∈ Fam, S.card ≤ r) (hne : ∀ S ∈ Fam, S.Nonempty)
    (hno : ¬ ∃ T ∈ Fam.powersetCard (t + 1),
      (T : Set (Finset α)).PairwiseDisjoint id ∧ ∀ S ∈ T, S ⊆ Ω') :
    ∃ Y : Finset α, Y ⊆ Ω' ∧ Y.card ≤ r * t ∧ ∀ S ∈ Fam, S ⊆ Ω' → ∃ y ∈ Y, y ∈ S := by
  obtain ⟨C, hC, hCcard, hmeet⟩ := cover_exists Fam Ω' r (t + 1) hcard hno
  exact ⟨C, hC, by simpa using hCcard, fun S hS hSk => hmeet S hS hSk (hne S hS)⟩

/- ## 2. The probability of many disjoint kept members -/

/-- (T2) for a family of sets of candidates: the probability that `t` pairwise disjoint members
are kept is at most `(Σ_S p^|S|)^t / t!`. -/
theorem thinhi_prob_disjoint (D : StageData) (θ : ℝ) (Fam : Finset (Finset (ℤ × ℤ)))
    (hsub : ∀ S ∈ Fam, S ⊆ D.Cand) (t : ℕ) :
    (((D.thinLaw θ).probability (fun ω => ∃ T ∈ Fam.powersetCard t,
        (T : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id ∧ ∀ S ∈ T, S ⊆ D.kept ω) : ℝ≥0) : ℝ) ≤
      (∑ S ∈ Fam, ((D.keepProb θ : ℝ≥0) : ℝ) ^ S.card) ^ t / (t.factorial : ℝ) := by
  have h := prob_disjoint_family_le (fun _ : {c // c ∈ D.Cand} => D.keepProb θ)
    (fun _ => min_le_left _ _) Fam (fun S => S.subtype (fun c => c ∈ D.Cand)) t
  have hmono : (D.thinLaw θ).probability (fun ω => ∃ T ∈ Fam.powersetCard t,
        (T : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id ∧ ∀ S ∈ T, S ⊆ D.kept ω) ≤
      (D.thinLaw θ).probability (fun ω => ∃ T ∈ Fam.powersetCard t,
        (T : Set (Finset (ℤ × ℤ))).PairwiseDisjoint (fun S => S.subtype (fun c => c ∈ D.Cand)) ∧
        ∀ S ∈ T, S.subtype (fun c => c ∈ D.Cand) ⊆ selectedByBits ω) := by
    apply (D.thinLaw θ).probability_mono
    rintro ω ⟨T, hT, hd, hk⟩
    refine ⟨T, hT, ?_, ?_⟩
    · intro S hS S' hS' hne
      have hdis : Disjoint S S' := hd hS hS' hne
      show Disjoint (S.subtype (fun c => c ∈ D.Cand)) (S'.subtype (fun c => c ∈ D.Cand))
      rw [Finset.disjoint_left]
      intro a ha ha'
      exact Finset.disjoint_left.mp hdis (Finset.mem_subtype.mp ha) (Finset.mem_subtype.mp ha')
    · intro S hS a ha
      obtain ⟨_, hω⟩ := thin_mem_kept.mp (hk S hS (Finset.mem_subtype.mp ha))
      exact mem_selectedByBits_iff.mpr hω
  have hsum : ∑ S ∈ Fam, ∏ _i ∈ S.subtype (fun c => c ∈ D.Cand), ((D.keepProb θ : ℝ≥0) : ℝ) =
      ∑ S ∈ Fam, ((D.keepProb θ : ℝ≥0) : ℝ) ^ S.card := by
    apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.prod_const, Finset.card_subtype, Finset.filter_true_of_mem (hsub S hS)]
  rw [hsum] at h
  exact (NNReal.coe_le_coe.mpr hmono).trans h

/-- The union bound over at most `8N¹⁰` families with `µ ≤ N^{-1/2}` each: the sum of the bounds
`µ¹⁰⁰/100!` is at most `1/40`. -/
theorem thinhi_sum_le {ι : Type*} (s : Finset ι) (x μ : ι → ℝ) (N : ℝ) (hN : 3 ≤ N)
    (hs : (s.card : ℝ) ≤ 8 * N ^ 10) (hμ0 : ∀ i ∈ s, 0 ≤ μ i)
    (hμ : ∀ i ∈ s, μ i ≤ N ^ (-(1 / 2) : ℝ))
    (hx : ∀ i ∈ s, x i ≤ μ i ^ 100 / (Nat.factorial 100 : ℝ)) :
    ∑ i ∈ s, x i ≤ 1 / 40 := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hpow : (N ^ (-(1 / 2) : ℝ)) ^ 100 = (1 / N) ^ 50 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    have e : (-(1 / 2) : ℝ) * ((100 : ℕ) : ℝ) = -((50 : ℕ) : ℝ) := by norm_num
    rw [e, Real.rpow_neg hN0.le, Real.rpow_natCast, one_div, inv_pow]
  have hterm : ∀ i ∈ s, x i ≤ (1 / N) ^ 50 := by
    intro i hi
    have h1 : μ i ^ 100 ≤ (N ^ (-(1 / 2) : ℝ)) ^ 100 := pow_le_pow_left₀ (hμ0 i hi) (hμ i hi) 100
    have hf : (1 : ℝ) ≤ (Nat.factorial 100 : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos 100)
    have h2 : μ i ^ 100 / (Nat.factorial 100 : ℝ) ≤ μ i ^ 100 :=
      div_le_self (pow_nonneg (hμ0 i hi) 100) hf
    rw [hpow] at h1
    linarith [hx i hi]
  have hsum := Finset.sum_le_card_nsmul s x _ hterm
  rw [nsmul_eq_mul] at hsum
  have h0 : (0 : ℝ) ≤ (1 / N) ^ 50 := by positivity
  have h3 : (1 / N) ^ 40 ≤ (1 / 3 : ℝ) ^ 40 :=
    pow_le_pow_left₀ (by positivity) (by rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith) 40
  calc ∑ i ∈ s, x i ≤ (s.card : ℝ) * (1 / N) ^ 50 := hsum
    _ ≤ 8 * N ^ 10 * (1 / N) ^ 50 := mul_le_mul_of_nonneg_right hs h0
    _ = 8 * (1 / N) ^ 40 := by
        field_simp
    _ ≤ 8 * (1 / 3 : ℝ) ^ 40 := by linarith
    _ ≤ 1 / 40 := by norm_num

/- ## 3. Numerical facts -/

/-- The bounds for the means `µ` of the four families, in real variables: `n` classes, `w = 1/W`,
`d = D₀`, `Φ = |Φ₀|`.  All are at most `10⁷·d⁵·(N²w + N⁵w²)`. -/
theorem thinhi_real_bounds {n N w d Φ : ℝ} (hn0 : 0 ≤ n) (hn : n ≤ 2 * N) (hN : 1 ≤ N)
    (hw : 0 ≤ w) (hd : 1 ≤ d) (hΦ0 : 0 ≤ Φ) (hΦ : Φ ≤ 4.1 * N ^ 2) :
    4096 * n ^ 2 * d ^ 3 * w ≤ 10000000 * (d ^ 5 * (N ^ 2 * w + N ^ 5 * w ^ 2)) ∧
    16384 * n ^ 3 * Φ * d ^ 3 * w ^ 2 ≤ 10000000 * (d ^ 5 * (N ^ 2 * w + N ^ 5 * w ^ 2)) ∧
    9216 * (n ^ 3 * d ^ 3 * w ^ 2 + n ^ 2 * d ^ 3 * w) + 294912 * n ^ 4 * d ^ 4 * w ^ 2 +
      98304 * n ^ 5 * d ^ 5 * w ^ 2 ≤
      10000000 * (d ^ 5 * (N ^ 2 * w + N ^ 5 * w ^ 2)) := by
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hd0 : (0 : ℝ) ≤ d := by linarith
  have hn2 : n ^ 2 ≤ 4 * N ^ 2 := by
    have := pow_le_pow_left₀ hn0 hn 2
    linarith [mul_pow 2 N 2]
  have hn3 : n ^ 3 ≤ 8 * N ^ 3 := by
    have := pow_le_pow_left₀ hn0 hn 3
    linarith [mul_pow 2 N 3]
  have hn4 : n ^ 4 ≤ 16 * N ^ 4 := by
    have := pow_le_pow_left₀ hn0 hn 4
    linarith [mul_pow 2 N 4]
  have hn5 : n ^ 5 ≤ 32 * N ^ 5 := by
    have := pow_le_pow_left₀ hn0 hn 5
    linarith [mul_pow 2 N 5]
  have hd3 : d ^ 3 ≤ d ^ 5 := pow_le_pow_right₀ hd (by norm_num)
  have hd4 : d ^ 4 ≤ d ^ 5 := pow_le_pow_right₀ hd (by norm_num)
  have hN3 : N ^ 3 ≤ N ^ 5 := pow_le_pow_right₀ hN (by norm_num)
  have hN4 : N ^ 4 ≤ N ^ 5 := pow_le_pow_right₀ hN (by norm_num)
  have hd5 : (0 : ℝ) ≤ d ^ 5 := by positivity
  -- the six monomials
  have m1 : n ^ 2 * d ^ 3 * w ≤ 4 * (d ^ 5 * (N ^ 2 * w)) := by
    calc n ^ 2 * d ^ 3 * w ≤ (4 * N ^ 2) * d ^ 5 * w := by gcongr
      _ = 4 * (d ^ 5 * (N ^ 2 * w)) := by ring
  have m2 : n ^ 3 * Φ * d ^ 3 * w ^ 2 ≤ 32.8 * (d ^ 5 * (N ^ 5 * w ^ 2)) := by
    calc n ^ 3 * Φ * d ^ 3 * w ^ 2 ≤ (8 * N ^ 3) * (4.1 * N ^ 2) * d ^ 5 * w ^ 2 := by gcongr
      _ = 32.8 * (d ^ 5 * (N ^ 5 * w ^ 2)) := by ring
  have m3 : n ^ 5 * d ^ 5 * w ^ 2 ≤ 32 * (d ^ 5 * (N ^ 5 * w ^ 2)) := by
    calc n ^ 5 * d ^ 5 * w ^ 2 ≤ (32 * N ^ 5) * d ^ 5 * w ^ 2 := by gcongr
      _ = 32 * (d ^ 5 * (N ^ 5 * w ^ 2)) := by ring
  have m4 : n ^ 4 * d ^ 4 * w ^ 2 ≤ 16 * (d ^ 5 * (N ^ 5 * w ^ 2)) := by
    calc n ^ 4 * d ^ 4 * w ^ 2 ≤ (16 * N ^ 4) * d ^ 5 * w ^ 2 := by gcongr
      _ ≤ (16 * N ^ 5) * d ^ 5 * w ^ 2 := by gcongr
      _ = 16 * (d ^ 5 * (N ^ 5 * w ^ 2)) := by ring
  have m5 : n ^ 3 * d ^ 3 * w ^ 2 ≤ 8 * (d ^ 5 * (N ^ 5 * w ^ 2)) := by
    calc n ^ 3 * d ^ 3 * w ^ 2 ≤ (8 * N ^ 3) * d ^ 5 * w ^ 2 := by gcongr
      _ ≤ (8 * N ^ 5) * d ^ 5 * w ^ 2 := by gcongr
      _ = 8 * (d ^ 5 * (N ^ 5 * w ^ 2)) := by ring
  have a1 : (0 : ℝ) ≤ d ^ 5 * (N ^ 2 * w) := by positivity
  have a2 : (0 : ℝ) ≤ d ^ 5 * (N ^ 5 * w ^ 2) := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [m1, m2, m3, m4, m5, a1, a2]

/-- The asymptotic inequality behind the means: `10⁷·D₀⁵·(η/N + η²/N) ≤ N^{-1/2}` for large `N`,
if `η ≤ 1.02·log N / C₁` and `θ < 1/10`. -/
theorem thinhi_asym (hAP : AsymPowLog) (C₁ θ : ℝ) (hC : 0 < C₁) (hθ : θ < 1 / 10) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ η : ℝ, 0 ≤ η → η ≤ 1.02 * Real.log N / C₁ →
      10000000 * (((N : ℝ) ^ θ) ^ 5 * (η / N + η ^ 2 / N)) ≤ (N : ℝ) ^ (-(1 / 2) : ℝ) := by
  obtain ⟨N₁, h₁⟩ := hAP (10000000 * (1.02 / C₁)) (1 / 2) (θ * 5 - 1) (-(1 / 2)) 1 0
    (by norm_num) (by linarith)
  obtain ⟨N₂, h₂⟩ := hAP (10000000 * (1.02 / C₁) ^ 2) (1 / 2) (θ * 5 - 1) (-(1 / 2)) 2 0
    (by norm_num) (by linarith)
  refine ⟨max 3 (max N₁ N₂), fun N hN η hη0 hη => ?_⟩
  have h3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hb1 := h₁ N (((le_max_left _ _).trans (le_max_right _ _)).trans hN)
  have hb2 := h₂ N (((le_max_right _ _).trans (le_max_right _ _)).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h3
    linarith
  have hL : 1 ≤ Real.log N := asym_one_le_log h3
  rw [Real.rpow_one, Real.rpow_zero, mul_one] at hb1
  rw [Real.rpow_two, Real.rpow_zero, mul_one] at hb2
  have hpow : ((N : ℝ) ^ θ) ^ 5 = (N : ℝ) ^ (θ * 5 - 1) * N := by
    rw [Real.rpow_sub hNpos, Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    field_simp
    norm_num
  have hA : (0 : ℝ) < (N : ℝ) ^ (θ * 5 - 1) := Real.rpow_pos_of_pos hNpos _
  have hc : (0 : ℝ) ≤ 1.02 / C₁ := by positivity
  have hη' : η ≤ 1.02 / C₁ * Real.log N := by
    have e : 1.02 / C₁ * Real.log N = 1.02 * Real.log N / C₁ := by ring
    rw [e]; exact hη
  have hη2 : η ^ 2 ≤ (1.02 / C₁) ^ 2 * Real.log N ^ 2 := by
    have := pow_le_pow_left₀ hη0 hη' 2
    rwa [mul_pow] at this
  have e1 : 10000000 * (((N : ℝ) ^ θ) ^ 5 * (η / N + η ^ 2 / N)) =
      10000000 * (N : ℝ) ^ (θ * 5 - 1) * η + 10000000 * (N : ℝ) ^ (θ * 5 - 1) * η ^ 2 := by
    rw [hpow]
    field_simp
  rw [e1]
  have t1 : 10000000 * (N : ℝ) ^ (θ * 5 - 1) * η ≤
      10000000 * (1.02 / C₁) * (N : ℝ) ^ (θ * 5 - 1) * Real.log N := by
    have := mul_le_mul_of_nonneg_left hη' (show (0 : ℝ) ≤ 10000000 * (N : ℝ) ^ (θ * 5 - 1) by positivity)
    linarith
  have t2 : 10000000 * (N : ℝ) ^ (θ * 5 - 1) * η ^ 2 ≤
      10000000 * (1.02 / C₁) ^ 2 * (N : ℝ) ^ (θ * 5 - 1) * Real.log N ^ 2 := by
    have := mul_le_mul_of_nonneg_left hη2 (show (0 : ℝ) ≤ 10000000 * (N : ℝ) ^ (θ * 5 - 1) by positivity)
    linarith
  linarith

/-- The three means in the variables of a stage (`W`, `p = d / W`). -/
theorem thinhi_real_means {n N W d Φ : ℝ} (hn0 : 0 ≤ n) (hn : n ≤ 2 * N) (hN : 1 ≤ N)
    (hW : 0 < W) (hd : 1 ≤ d) (hΦ0 : 0 ≤ Φ) (hΦ : Φ ≤ 4.1 * N ^ 2) :
    4096 * n ^ 2 * W ^ 2 * (d / W) ^ 3 ≤
      10000000 * (d ^ 5 * (N ^ 3 / W / N + (N ^ 3 / W) ^ 2 / N)) ∧
    n * (4 * Φ) * (4096 * n ^ 2 * W) * (d / W) ^ 3 ≤
      10000000 * (d ^ 5 * (N ^ 3 / W / N + (N ^ 3 / W) ^ 2 / N)) ∧
    9216 * (n ^ 3 * W + n ^ 2 * W ^ 2) * (d / W) ^ 3 +
      8 * n ^ 3 * W ^ 2 * (9 * (4096 * n)) * (d / W) ^ 4 +
      8 * n ^ 3 * W ^ 2 * (3 * (4096 * n ^ 2 * W)) * (d / W) ^ 5 ≤
      10000000 * (d ^ 5 * (N ^ 3 / W / N + (N ^ 3 / W) ^ 2 / N)) := by
  obtain ⟨b1, b2, b3⟩ := thinhi_real_bounds (w := 1 / W) hn0 hn hN (by positivity) hd hΦ0 hΦ
  have hN0 : (0 : ℝ) < N := by linarith
  have eB : 10000000 * (d ^ 5 * (N ^ 3 / W / N + (N ^ 3 / W) ^ 2 / N)) =
      10000000 * (d ^ 5 * (N ^ 2 * (1 / W) + N ^ 5 * (1 / W) ^ 2)) := by
    field_simp
  have e1 : 4096 * n ^ 2 * W ^ 2 * (d / W) ^ 3 = 4096 * n ^ 2 * d ^ 3 * (1 / W) := by
    field_simp
  have e2 : n * (4 * Φ) * (4096 * n ^ 2 * W) * (d / W) ^ 3 =
      16384 * n ^ 3 * Φ * d ^ 3 * (1 / W) ^ 2 := by
    field_simp
    ring
  have e3 : 9216 * (n ^ 3 * W + n ^ 2 * W ^ 2) * (d / W) ^ 3 +
      8 * n ^ 3 * W ^ 2 * (9 * (4096 * n)) * (d / W) ^ 4 +
      8 * n ^ 3 * W ^ 2 * (3 * (4096 * n ^ 2 * W)) * (d / W) ^ 5 =
      9216 * (n ^ 3 * d ^ 3 * (1 / W) ^ 2 + n ^ 2 * d ^ 3 * (1 / W)) +
        294912 * n ^ 4 * d ^ 4 * (1 / W) ^ 2 + 98304 * n ^ 5 * d ^ 5 * (1 / W) ^ 2 := by
    field_simp
    ring
  rw [eB, e1, e2, e3]
  exact ⟨b1, b2, b3⟩

/-- The numerical facts of a stage that the items (h), (i) use.  The three means are: `mu_h` for
the family of item (h), `mu_24` for the type (2,4) and `mu_44` for the type (4,4) of item (i). -/
structure ThinhiFacts (D : StageData) (θ : ℝ) : Prop where
  hN : 3 ≤ D.N
  hW : 0 < D.W
  cr : D.ClassRange
  idx_h : ((D.n * D.Wn * D.n : ℕ) : ℝ) ≤ 8 * (D.N : ℝ) ^ 10
  idx_i : ((D.n * D.Wn * (D.n * D.Wn) * 2 : ℕ) : ℝ) ≤ 8 * (D.N : ℝ) ^ 10
  mu_h : ((K_quad * D.n ^ 2 * D.Wn ^ 2 : ℕ) : ℝ) * ((D.keepProb θ : ℝ≥0) : ℝ) ^ 3 ≤
    (D.N : ℝ) ^ (-(1 / 2) : ℝ)
  mu_24 : ((D.n * (4 * D.Phi0.card) * (K_quad * D.n ^ 2 * D.Wn) : ℕ) : ℝ) *
    ((D.keepProb θ : ℝ≥0) : ℝ) ^ 3 ≤ (D.N : ℝ) ^ (-(1 / 2) : ℝ)
  mu_44 : ((K_ct * (D.n ^ 3 * D.Wn + D.n ^ 2 * D.Wn ^ 2) : ℕ) : ℝ) *
      ((D.keepProb θ : ℝ≥0) : ℝ) ^ 3 +
    ((8 * D.n ^ 3 * D.Wn ^ 2 * (9 * (K_quad * D.n)) : ℕ) : ℝ) * ((D.keepProb θ : ℝ≥0) : ℝ) ^ 4 +
    ((8 * D.n ^ 3 * D.Wn ^ 2 * (3 * (K_quad * D.n ^ 2 * D.Wn)) : ℕ) : ℝ) *
      ((D.keepProb θ : ℝ≥0) : ℝ) ^ 5 ≤ (D.N : ℝ) ^ (-(1 / 2) : ℝ)

/-- The facts hold for `N ≥ N*(C₁)`, if `0 < θ < 1/10`. -/
theorem thinhi_stage (hSN : StageNumerics) (hAP : AsymPowLog) (σ θ : ℝ) (hθ0 : 0 < θ)
    (hθ1 : θ < 1 / 10) (C₁ : ℝ) (hC : 0 < C₁) :
    ∃ Nstar : ℕ, ∀ D : StageData, D.Hyp C₁ Nstar σ → ThinhiFacts D θ := by
  obtain ⟨N₁, hN₁⟩ := hSN C₁ σ θ hC hθ0 (by linarith)
  obtain ⟨N₂, hN₂⟩ := thinhi_asym hAP C₁ θ hC hθ1
  refine ⟨max N₁ N₂, fun D hD => ?_⟩
  obtain ⟨h3, -, -, heta, hPhi, hn, hD0W, hkp⟩ := hN₁ D (hD.mono (le_max_left _ _))
  have hNr : (3 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast h3
  have hNpos : (0 : ℝ) < (D.N : ℝ) := by linarith
  have hD0 : 0 < D.D0 θ := Real.rpow_pos_of_pos hNpos _
  have hd1 : 1 ≤ D.D0 θ := Real.one_le_rpow (by linarith) hθ0.le
  have hWr : (0 : ℝ) < ((D.W : ℤ) : ℝ) := lt_of_lt_of_le hD0 hD0W
  have hW : 0 < D.W := by exact_mod_cast hWr
  have hn' : (D.n : ℝ) ≤ 2 * (D.N : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ (D.n : ℝ) := Nat.cast_nonneg _
  have hWle : ((D.W : ℤ) : ℝ) ≤ (D.N : ℝ) ^ 4 := by
    have h1 : (D.P : ℝ) ≤ (D.N : ℝ) ^ 4 := by exact_mod_cast hD.hPhi
    rw [asym_stage_W_cast]
    linarith
  have hη0 : 0 ≤ (D.N : ℝ) ^ 3 / ((D.W : ℤ) : ℝ) := by positivity
  have hB : 10000000 * (D.D0 θ ^ 5 * ((D.N : ℝ) ^ 3 / ((D.W : ℤ) : ℝ) / (D.N : ℝ) +
      ((D.N : ℝ) ^ 3 / ((D.W : ℤ) : ℝ)) ^ 2 / (D.N : ℝ))) ≤ (D.N : ℝ) ^ (-(1 / 2) : ℝ) :=
    hN₂ D.N ((le_max_right _ _).trans hD.hN) _ hη0 heta
  obtain ⟨M1, M2, M3⟩ := thinhi_real_means (n := (D.n : ℝ)) (N := (D.N : ℝ))
    (W := ((D.W : ℤ) : ℝ)) (d := D.D0 θ) (Φ := (D.Phi0.card : ℝ)) hn0 hn' (by linarith) hWr hd1
    (Nat.cast_nonneg _) hPhi
  have hWn := thin_Wn_cast D hW.le
  have hN6 : (D.N : ℝ) ^ 6 ≤ (D.N : ℝ) ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨h3, hW, fun d hd => ⟨(hD.hI d hd).1, (hD.hI d hd).2.1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · push_cast
    rw [hWn]
    calc (D.n : ℝ) * ((D.W : ℤ) : ℝ) * (D.n : ℝ)
        ≤ (2 * (D.N : ℝ)) * (D.N : ℝ) ^ 4 * (2 * (D.N : ℝ)) := by gcongr
      _ = 4 * (D.N : ℝ) ^ 6 := by ring
      _ ≤ 8 * (D.N : ℝ) ^ 10 := by nlinarith [pow_nonneg hNpos.le 6]
  · push_cast
    rw [hWn]
    calc (D.n : ℝ) * ((D.W : ℤ) : ℝ) * ((D.n : ℝ) * ((D.W : ℤ) : ℝ)) * 2
        ≤ (2 * (D.N : ℝ)) * (D.N : ℝ) ^ 4 * ((2 * (D.N : ℝ)) * (D.N : ℝ) ^ 4) * 2 := by gcongr
      _ = 8 * (D.N : ℝ) ^ 10 := by ring
  · refine le_trans (le_of_eq ?_) (M1.trans hB)
    rw [hkp, ← hWn]
    simp only [K_quad]
    push_cast
    ring
  · refine le_trans (le_of_eq ?_) (M2.trans hB)
    rw [hkp, ← hWn]
    simp only [K_quad]
    push_cast
    ring
  · refine le_trans (le_of_eq ?_) (M3.trans hB)
    rw [hkp, ← hWn]
    simp only [K_quad, K_ct]
    push_cast
    ring

/- ## 4. The further members of the quadruples through `c` and a member of `Y` -/

/-- The candidates of `Y`, and the further members of the quadruples of `H′` through `c` and a
member `y ≠ c` of `Y`. -/
def thinhi_reach (D : StageData) (Ω' : Finset (ℤ × ℤ)) (c : ℤ × ℤ) (Y : Finset (ℤ × ℤ)) :
    Finset (ℤ × ℤ) :=
  Y ∪ (Y.erase c).biUnion (fun y =>
    ((D.H' Ω').filter (fun R => c ∈ R ∧ y ∈ R ∧ R.card = 4)).biUnion
      (fun Q => (Q.erase c).erase y))

/-- `|reach| ≤ m + m·2k₂` if `|Y| ≤ m`, on the event "quadruples through two candidates". -/
theorem thinhi_reach_card (D : StageData) (T : ThinParams) {Ω' : Finset (ℤ × ℤ)}
    (hQ2 : D.ThinQuads2 T Ω') {c : ℤ × ℤ} (hc : c ∈ D.Cand) {Y : Finset (ℤ × ℤ)}
    (hY : Y ⊆ D.Cand) {m : ℕ} (hm : Y.card ≤ m) :
    (thinhi_reach D Ω' c Y).card ≤ m + m * (T.k₂ * 2) := by
  unfold thinhi_reach
  refine (card_union_le _ _).trans (add_le_add hm ?_)
  refine (card_biUnion_le_card_mul _ _ (T.k₂ * 2) ?_).trans
    (Nat.mul_le_mul_right _ (card_erase_le.trans hm))
  intro y hy
  obtain ⟨hyc, hyY⟩ := mem_erase.mp hy
  refine (card_biUnion_le_card_mul _ _ 2 ?_).trans
    (Nat.mul_le_mul_right _ (hQ2 c hc y (hY hyY) (Ne.symm hyc)))
  intro Q hQ
  obtain ⟨-, hcQ, hyQ, h4⟩ := mem_filter.mp hQ
  rw [card_erase_of_mem (mem_erase.mpr ⟨hyc, hyQ⟩), card_erase_of_mem hcQ, h4]

/-- A member `x ≠ c` of a quadruple of `H′` through `c` and through `y ∈ Y`, `y ≠ c`. -/
theorem thinhi_reach_mem {D : StageData} {Ω' : Finset (ℤ × ℤ)} {c y x : ℤ × ℤ}
    {Y Q : Finset (ℤ × ℤ)} (hQ : Q ∈ D.H' Ω') (h4 : Q.card = 4) (hc : c ∈ Q) (hy : y ∈ Y)
    (hyQ : y ∈ Q) (hyc : y ≠ c) (hx : x ∈ Q) (hxc : x ≠ c) : x ∈ thinhi_reach D Ω' c Y := by
  unfold thinhi_reach
  by_cases hxy : x = y
  · exact mem_union_left _ (hxy ▸ hy)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨y, mem_erase.mpr ⟨hyc, hy⟩,
      mem_biUnion.mpr ⟨Q, mem_filter.mpr ⟨hQ, hc, hyQ, h4⟩,
        mem_erase.mpr ⟨hxy, mem_erase.mpr ⟨hxc, hx⟩⟩⟩⟩)

/-- The mean of a family of `k`-sets. -/
theorem thinhi_mean_const (Fam : Finset (Finset (ℤ × ℤ))) (p : ℝ) (k : ℕ)
    (h : ∀ S ∈ Fam, S.card = k) : ∑ S ∈ Fam, p ^ S.card = (Fam.card : ℝ) * p ^ k := by
  rw [Finset.sum_congr rfl (fun S hS => by rw [h S hS]), Finset.sum_const, nsmul_eq_mul]

/- ## 5. Item (h) -/

/-- The family of item (h) for the candidate `c` and the class `f`: the triples `Q ∖ {c}`, `Q` a
quadruple of `H₀` through `c` with a member `≠ c` in the class `f`. -/
def thinhi_famH (D : StageData) (c : ℤ × ℤ) (f : ℤ) : Finset (Finset (ℤ × ℤ)) :=
  (D.H0.filter (fun R => c ∈ R ∧ R.card = 4 ∧ ∃ c' ∈ R, c' ≠ c ∧ c'.1 = f)).image
    (fun R => R.erase c)

theorem thinhi_famH_spec (D : StageData) {c : ℤ × ℤ} {f : ℤ} {S : Finset (ℤ × ℤ)}
    (hS : S ∈ thinhi_famH D c f) : S ⊆ D.Cand ∧ S.card = 3 := by
  obtain ⟨R, hR, rfl⟩ := mem_image.mp hS
  obtain ⟨hRH, hcR, h4, -⟩ := mem_filter.mp hR
  exact ⟨(erase_subset _ _).trans (H0_subset_Cand D hRH), by rw [card_erase_of_mem hcR, h4]⟩

theorem thinhi_famH_card (hQC : H0QuadsClass) (D : StageData) (cr : D.ClassRange) {c : ℤ × ℤ}
    (hc : c ∈ D.Cand) (f : ℤ) : (thinhi_famH D c f).card ≤ K_quad * D.n ^ 2 * D.Wn ^ 2 :=
  card_image_le.trans (hQC D cr c hc f)

/-- Item (h), deterministic part: if no family has 100 pairwise disjoint kept members, then the
bound for the quadruples through two candidates gives the bound `297·k₂` of item (h). -/
theorem thinhi_h_det (D : StageData) (T : ThinParams) (hk : 297 * T.k₂ ≤ T.kh)
    {Ω' : Finset (ℤ × ℤ)} (hΩ : Ω' ⊆ D.Cand) (hQ2 : D.ThinQuads2 T Ω')
    (hno : ∀ c ∈ D.Cand, ∀ f ∈ D.I, ¬ ∃ T' ∈ (thinhi_famH D c f).powersetCard 100,
      (T' : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id ∧ ∀ S ∈ T', S ⊆ Ω') :
    D.ThinQuadsClass T Ω' := by
  intro c hc f
  by_cases hf : f ∈ D.I
  · obtain ⟨Y, hYΩ, hYc, hYm⟩ := thinhi_cover (thinhi_famH D c f) Ω' 3 99
      (fun S hS => (thinhi_famH_spec D hS).2.le)
      (fun S hS => card_pos.mp (by rw [(thinhi_famH_spec D hS).2]; norm_num))
      (hno c (hΩ hc) f hf)
    have hsub : (D.H' Ω').filter (fun R => c ∈ R ∧ R.card = 4 ∧ ∃ c' ∈ R, c' ≠ c ∧ c'.1 = f) ⊆
        (Y.erase c).biUnion
          (fun y => (D.H' Ω').filter (fun R => c ∈ R ∧ y ∈ R ∧ R.card = 4)) := by
      intro R hR
      obtain ⟨hRH', hcR, h4, hex⟩ := mem_filter.mp hR
      obtain ⟨hRH, hRΩ⟩ := mem_filter.mp hRH'
      obtain ⟨y, hyY, hyR⟩ := hYm (R.erase c)
        (mem_image.mpr ⟨R, mem_filter.mpr ⟨hRH, hcR, h4, hex⟩, rfl⟩)
        ((erase_subset _ _).trans hRΩ)
      obtain ⟨hyc, hyR'⟩ := mem_erase.mp hyR
      exact mem_biUnion.mpr ⟨y, mem_erase.mpr ⟨hyc, hyY⟩, mem_filter.mpr ⟨hRH', hcR, hyR', h4⟩⟩
    refine (card_le_card hsub).trans ?_
    refine (card_biUnion_le_card_mul _ _ T.k₂ ?_).trans ?_
    · intro y hy
      obtain ⟨hyc, hyY⟩ := mem_erase.mp hy
      exact hQ2 c (hΩ hc) y (hΩ (hYΩ hyY)) (Ne.symm hyc)
    · have h297 : (Y.erase c).card ≤ 297 := by
        have := card_erase_le (s := Y) (a := c)
        omega
      exact (Nat.mul_le_mul_right _ h297).trans hk
  · have hempty : (D.H' Ω').filter
        (fun R => c ∈ R ∧ R.card = 4 ∧ ∃ c' ∈ R, c' ≠ c ∧ c'.1 = f) = ∅ := by
      apply filter_eq_empty_iff.mpr
      rintro R hRH' ⟨-, -, c', hc'R, -, hf'⟩
      have hRH := (mem_filter.mp hRH').1
      have hI := (mem_product.mp (H0_subset_Cand D hRH hc'R)).1
      exact hf (hf' ▸ hI)
    rw [hempty, card_empty]
    exact Nat.zero_le _

/-- Item (h) for general parameters: `0 < θ < 1/10` and `297·k₂ ≤ kh`. -/
theorem thinhi_lemma4h_general (T : ThinParams) (σ : ℝ) (hθ0 : 0 < T.θ) (hθ1 : T.θ < 1 / 10)
    (hk : 297 * T.k₂ ≤ T.kh) :
    StageNumerics → AsymPowLog → H0QuadsClass → Lemma4h T σ := by
  intro hSN hAP hQC
  apply thinItem_of_bad_events
  intro C₁ hC
  obtain ⟨Nstar, hfacts⟩ := thinhi_stage hSN hAP σ T.θ hθ0 hθ1 C₁ hC
  refine ⟨Nstar, fun D hD _ => ?_⟩
  have F := hfacts D hD
  refine ⟨(ℤ × ℤ) × ℤ, D.Cand ×ˢ D.I,
    fun i ω => ∃ T' ∈ (thinhi_famH D i.1 i.2).powersetCard 100,
      (T' : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id ∧ ∀ S ∈ T', S ⊆ D.kept ω, ?_, ?_⟩
  · intro ω hω
    by_contra hno
    apply hω
    intro hQ2
    exact thinhi_h_det D T hk (thin_kept_subset D ω) hQ2
      (fun c hc f hf hbad => hno ⟨(c, f), mem_product.mpr ⟨hc, hf⟩, hbad⟩)
  · have hNr : (3 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast F.hN
    refine thinhi_sum_le _ _
      (fun i => ∑ S ∈ thinhi_famH D i.1 i.2, ((D.keepProb T.θ : ℝ≥0) : ℝ) ^ S.card)
      (D.N : ℝ) hNr ?_ ?_ ?_ ?_
    · rw [card_product, thin_card_cand]
      exact F.idx_h
    · intro i _
      exact Finset.sum_nonneg (fun S _ => pow_nonneg (NNReal.coe_nonneg _) _)
    · intro i hi
      obtain ⟨hc, -⟩ := mem_product.mp hi
      show ∑ S ∈ thinhi_famH D i.1 i.2, ((D.keepProb T.θ : ℝ≥0) : ℝ) ^ S.card ≤ _
      rw [thinhi_mean_const _ _ 3 (fun S hS => (thinhi_famH_spec D hS).2)]
      exact le_trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (thinhi_famH_card hQC D F.cr hc i.2))
        (pow_nonneg (NNReal.coe_nonneg _) 3)) F.mu_h
    · intro i _
      exact thinhi_prob_disjoint D T.θ _ (fun S hS => (thinhi_famH_spec D hS).1) 100

/-- **Lemma 4⁺ (h)** (STT_PROOF §10.3). -/
theorem lemma4h : Lemma4h paperThin (6 / 5) :=
  thinhi_lemma4h_general paperThin (6 / 5) (by norm_num [paperThin]) (by norm_num [paperThin])
    (by norm_num [paperThin]) stageNumerics asymPowLog h0QuadsClass

/- ## 6. Item (i) -/

/-- The pair partners of `c`. -/
def thinhi_partners (D : StageData) (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  D.Cand.filter (fun x => ({c, x} : Finset (ℤ × ℤ)) ∈ D.H0)

theorem thinhi_partners_card (hP : H0Pairs) (D : StageData) (cr : D.ClassRange) {c : ℤ × ℤ}
    (hc : c ∈ D.Cand) : (thinhi_partners D c).card ≤ D.n * (4 * D.Phi0.card) := by
  obtain ⟨-, h2, -⟩ := hP D cr
  have hsub : thinhi_partners D c ⊆ D.I.biUnion (fun f =>
      D.Cand.filter (fun c' => c'.1 = f ∧ ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0)) := by
    intro x hx
    obtain ⟨hxC, hxH⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨x.1, (mem_product.mp hxC).1, mem_filter.mpr ⟨hxC, rfl, hxH⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ (fun f _ => h2 c hc f))

/-- The family of type (2,4) for `(c₁, c₂)`: the triples `Q ∖ {c₂}`, `Q` a quadruple of `H₀`
through `c₂` that contains a pair partner `x ≠ c₂` of `c₁`. -/
def thinhi_fam24 (D : StageData) (c₁ c₂ : ℤ × ℤ) : Finset (Finset (ℤ × ℤ)) :=
  ((thinhi_partners D c₁).erase c₂).biUnion (fun x =>
    (D.H0.filter (fun R => c₂ ∈ R ∧ x ∈ R ∧ R.card = 4)).image (fun R => R.erase c₂))

theorem thinhi_fam24_spec (D : StageData) {c₁ c₂ : ℤ × ℤ} {S : Finset (ℤ × ℤ)}
    (hS : S ∈ thinhi_fam24 D c₁ c₂) : S ⊆ D.Cand ∧ S.card = 3 := by
  obtain ⟨x, -, hS⟩ := mem_biUnion.mp hS
  obtain ⟨R, hR, rfl⟩ := mem_image.mp hS
  obtain ⟨hRH, hcR, -, h4⟩ := mem_filter.mp hR
  exact ⟨(erase_subset _ _).trans (H0_subset_Cand D hRH), by rw [card_erase_of_mem hcR, h4]⟩

theorem thinhi_fam24_card (hP : H0Pairs) (hQ : H0Quads) (D : StageData) (cr : D.ClassRange)
    {c₁ c₂ : ℤ × ℤ} (hc₁ : c₁ ∈ D.Cand) (hc₂ : c₂ ∈ D.Cand) :
    (thinhi_fam24 D c₁ c₂).card ≤ D.n * (4 * D.Phi0.card) * (K_quad * D.n ^ 2 * D.Wn) := by
  obtain ⟨-, h2, -⟩ := hQ D cr
  refine (card_biUnion_le_card_mul _ _ (K_quad * D.n ^ 2 * D.Wn) ?_).trans
    (Nat.mul_le_mul_right _ (card_erase_le.trans (thinhi_partners_card hP D cr hc₁)))
  intro x hx
  obtain ⟨hxc, hxP⟩ := mem_erase.mp hx
  exact card_image_le.trans (h2 c₂ hc₂ x (mem_filter.mp hxP).1 (Ne.symm hxc))

theorem thinhi_fam24_mem (D : StageData) {c₁ c₂ x : ℤ × ℤ} {Q : Finset (ℤ × ℤ)} (hQ : Q ∈ D.H0)
    (h4 : Q.card = 4) (hc₂ : c₂ ∈ Q) (hx : x ∈ Q) (hxc : x ≠ c₂)
    (hpair : ({c₁, x} : Finset (ℤ × ℤ)) ∈ D.H0) : Q.erase c₂ ∈ thinhi_fam24 D c₁ c₂ :=
  mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxc, mem_filter.mpr ⟨H0_subset_Cand D hQ hx, hpair⟩⟩,
    mem_image.mpr ⟨Q, mem_filter.mpr ⟨hQ, hc₂, hx, h4⟩, rfl⟩⟩

/-- The family of type (4,4) for `(c₁, c₂)`: the sets `(Q₁ ∖ {c₁}) ∪ (Q₂ ∖ {c₂})` for quadruples
`Q₁ ∋ c₁`, `Q₂ ∋ c₂` of `H₀` with `c₂ ∉ Q₁`, `c₁ ∉ Q₂`, `Q₁ ∩ Q₂ ≠ ∅`. -/
def thinhi_fam44 (D : StageData) (c₁ c₂ : ℤ × ℤ) : Finset (Finset (ℤ × ℤ)) :=
  ((D.H0.filter (fun R => c₁ ∈ R ∧ R.card = 4) ×ˢ
      D.H0.filter (fun R => c₂ ∈ R ∧ R.card = 4)).filter
    (fun q => c₂ ∉ q.1 ∧ c₁ ∉ q.2 ∧ (q.1 ∩ q.2).Nonempty)).image
    (fun q => q.1.erase c₁ ∪ q.2.erase c₂)

theorem thinhi_fam44_iff (D : StageData) {c₁ c₂ : ℤ × ℤ} {S : Finset (ℤ × ℤ)} :
    S ∈ thinhi_fam44 D c₁ c₂ ↔ ∃ Q₁ ∈ D.H0, ∃ Q₂ ∈ D.H0, c₁ ∈ Q₁ ∧ Q₁.card = 4 ∧ c₂ ∈ Q₂ ∧
      Q₂.card = 4 ∧ c₂ ∉ Q₁ ∧ c₁ ∉ Q₂ ∧ (Q₁ ∩ Q₂).Nonempty ∧ S = Q₁.erase c₁ ∪ Q₂.erase c₂ := by
  unfold thinhi_fam44
  simp only [mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨Q₁, Q₂, ⟨⟨⟨h1, a, b⟩, h2, c, d⟩, e, f, g⟩, rfl⟩
    exact ⟨Q₁, h1, Q₂, h2, a, b, c, d, e, f, g, rfl⟩
  · rintro ⟨Q₁, h1, Q₂, h2, a, b, c, d, e, f, g, rfl⟩
    exact ⟨Q₁, Q₂, ⟨⟨⟨h1, a, b⟩, h2, c, d⟩, e, f, g⟩, rfl⟩

theorem thinhi_fam44_spec (D : StageData) {c₁ c₂ : ℤ × ℤ} {S : Finset (ℤ × ℤ)}
    (hS : S ∈ thinhi_fam44 D c₁ c₂) : S ⊆ D.Cand ∧ 3 ≤ S.card ∧ S.card ≤ 5 := by
  obtain ⟨Q₁, h1, Q₂, h2, a, b, c, d, e, f, ⟨x, hx⟩, rfl⟩ := (thinhi_fam44_iff D).mp hS
  have hA : (Q₁.erase c₁).card = 3 := by rw [card_erase_of_mem a, b]
  have hB : (Q₂.erase c₂).card = 3 := by rw [card_erase_of_mem c, d]
  obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
  have hxI : x ∈ Q₁.erase c₁ ∩ Q₂.erase c₂ :=
    mem_inter.mpr ⟨mem_erase.mpr ⟨fun h => f (h ▸ hx2), hx1⟩,
      mem_erase.mpr ⟨fun h => e (h ▸ hx1), hx2⟩⟩
  have hI : 1 ≤ (Q₁.erase c₁ ∩ Q₂.erase c₂).card := card_pos.mpr ⟨x, hxI⟩
  have hU := card_union_add_card_inter (Q₁.erase c₁) (Q₂.erase c₂)
  have hL := card_le_card (subset_union_left (s₁ := Q₁.erase c₁) (s₂ := Q₂.erase c₂))
  refine ⟨union_subset ((erase_subset _ _).trans (H0_subset_Cand D h1))
    ((erase_subset _ _).trans (H0_subset_Cand D h2)), by omega, by omega⟩

/-- All members: at most `8n³W²·3·4096n²W` (choose `Q₁`, a common member, `Q₂`). -/
theorem thinhi_fam44_card (hQ : H0Quads) (D : StageData) (cr : D.ClassRange) {c₁ c₂ : ℤ × ℤ}
    (hc₁ : c₁ ∈ D.Cand) (hc₂ : c₂ ∈ D.Cand) :
    (thinhi_fam44 D c₁ c₂).card ≤ 8 * D.n ^ 3 * D.Wn ^ 2 * (3 * (K_quad * D.n ^ 2 * D.Wn)) := by
  obtain ⟨h1, h2, -⟩ := hQ D cr
  have hsub : thinhi_fam44 D c₁ c₂ ⊆
      (D.H0.filter (fun R => c₁ ∈ R ∧ R.card = 4)).biUnion (fun Q₁ =>
        ((Q₁.erase c₁).erase c₂).biUnion (fun x =>
          (D.H0.filter (fun R => c₂ ∈ R ∧ x ∈ R ∧ R.card = 4)).image
            (fun Q₂ => Q₁.erase c₁ ∪ Q₂.erase c₂))) := by
    intro S hS
    obtain ⟨Q₁, hh1, Q₂, hh2, a, b, c, d, e, f, ⟨x, hx⟩, rfl⟩ := (thinhi_fam44_iff D).mp hS
    obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
    exact mem_biUnion.mpr ⟨Q₁, mem_filter.mpr ⟨hh1, a, b⟩, mem_biUnion.mpr ⟨x,
      mem_erase.mpr ⟨fun h => e (h ▸ hx1), mem_erase.mpr ⟨fun h => f (h ▸ hx2), hx1⟩⟩,
      mem_image.mpr ⟨Q₂, mem_filter.mpr ⟨hh2, c, hx2, d⟩, rfl⟩⟩⟩
  refine (card_le_card hsub).trans ?_
  refine (card_biUnion_le_card_mul _ _ (3 * (K_quad * D.n ^ 2 * D.Wn)) ?_).trans
    (Nat.mul_le_mul_right _ (h1 c₁ hc₁))
  intro Q₁ hQ₁
  obtain ⟨hh1, a, b⟩ := mem_filter.mp hQ₁
  refine (card_biUnion_le_card_mul _ _ (K_quad * D.n ^ 2 * D.Wn) ?_).trans
    (Nat.mul_le_mul_right _ ?_)
  · intro x hx
    obtain ⟨hxc₂, hx'⟩ := mem_erase.mp hx
    exact card_image_le.trans
      (h2 c₂ hc₂ x (H0_subset_Cand D hh1 (mem_erase.mp hx').2) (Ne.symm hxc₂))
  · have h3 : (Q₁.erase c₁).card = 3 := by rw [card_erase_of_mem a, b]
    exact card_erase_le.trans h3.le

/-- The members with 4 elements: at most `8n³W²·9·4096n` (choose `Q₁`, an ordered pair of common
members, `Q₂`). -/
theorem thinhi_fam44_card4 (hQ : H0Quads) (D : StageData) (cr : D.ClassRange) {c₁ c₂ : ℤ × ℤ}
    (hc₁ : c₁ ∈ D.Cand) (hc₂ : c₂ ∈ D.Cand) :
    ((thinhi_fam44 D c₁ c₂).filter (fun S => S.card = 4)).card ≤
      8 * D.n ^ 3 * D.Wn ^ 2 * (9 * (K_quad * D.n)) := by
  obtain ⟨h1, -, h3⟩ := hQ D cr
  have hsub : (thinhi_fam44 D c₁ c₂).filter (fun S => S.card = 4) ⊆
      (D.H0.filter (fun R => c₁ ∈ R ∧ R.card = 4)).biUnion (fun Q₁ =>
        ((Q₁.erase c₁).erase c₂).offDiag.biUnion (fun xy =>
          (D.H0.filter (fun R => c₂ ∈ R ∧ xy.1 ∈ R ∧ xy.2 ∈ R ∧ R.card = 4)).image
            (fun Q₂ => Q₁.erase c₁ ∪ Q₂.erase c₂))) := by
    intro S hS
    obtain ⟨hS, hS4⟩ := mem_filter.mp hS
    obtain ⟨Q₁, hh1, Q₂, hh2, a, b, c, d, e, f, -, rfl⟩ := (thinhi_fam44_iff D).mp hS
    have hA : (Q₁.erase c₁).card = 3 := by rw [card_erase_of_mem a, b]
    have hB : (Q₂.erase c₂).card = 3 := by rw [card_erase_of_mem c, d]
    have hU := card_union_add_card_inter (Q₁.erase c₁) (Q₂.erase c₂)
    obtain ⟨x, hx, x', hx', hxx⟩ := Finset.one_lt_card.mp
      (show 1 < (Q₁.erase c₁ ∩ Q₂.erase c₂).card by omega)
    obtain ⟨hxA, hxB⟩ := mem_inter.mp hx
    obtain ⟨hxA', hxB'⟩ := mem_inter.mp hx'
    exact mem_biUnion.mpr ⟨Q₁, mem_filter.mpr ⟨hh1, a, b⟩, mem_biUnion.mpr ⟨(x, x'),
      mem_offDiag.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hxB).1, hxA⟩,
        mem_erase.mpr ⟨(mem_erase.mp hxB').1, hxA'⟩, hxx⟩,
      mem_image.mpr ⟨Q₂, mem_filter.mpr ⟨hh2, c, (mem_erase.mp hxB).2, (mem_erase.mp hxB').2, d⟩,
        rfl⟩⟩⟩
  refine (card_le_card hsub).trans ?_
  refine (card_biUnion_le_card_mul _ _ (9 * (K_quad * D.n)) ?_).trans
    (Nat.mul_le_mul_right _ (h1 c₁ hc₁))
  intro Q₁ hQ₁
  obtain ⟨hh1, a, b⟩ := mem_filter.mp hQ₁
  refine (card_biUnion_le_card_mul _ _ (K_quad * D.n) ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro xy hxy
    obtain ⟨hx, hx', hxx⟩ := mem_offDiag.mp hxy
    obtain ⟨hxc₂, hxQ⟩ := mem_erase.mp hx
    obtain ⟨hxc₂', hxQ'⟩ := mem_erase.mp hx'
    exact card_image_le.trans (h3 c₂ hc₂ xy.1 (H0_subset_Cand D hh1 (mem_erase.mp hxQ).2) xy.2
      (H0_subset_Cand D hh1 (mem_erase.mp hxQ').2) (Ne.symm hxc₂) (Ne.symm hxc₂') hxx)
  · have h3 : (Q₁.erase c₁).card = 3 := by rw [card_erase_of_mem a, b]
    have h3' : ((Q₁.erase c₁).erase c₂).card ≤ 3 := card_erase_le.trans h3.le
    rw [offDiag_card]
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul h3' h3')

/-- The members with 3 elements: Lemma C. -/
theorem thinhi_fam44_card3 (hCT : H0CommonTriples) (D : StageData) (cr : D.ClassRange)
    {c₁ c₂ : ℤ × ℤ} (hc₁ : c₁ ∈ D.Cand) (hc₂ : c₂ ∈ D.Cand) (hd : Disjoint (pt c₁) (pt c₂)) :
    ((thinhi_fam44 D c₁ c₂).filter (fun S => S.card = 3)).card ≤
      K_ct * (D.n ^ 3 * D.Wn + D.n ^ 2 * D.Wn ^ 2) := by
  refine (card_le_card ?_).trans (hCT D cr c₁ hc₁ c₂ hc₂ hd)
  intro S hS
  obtain ⟨hS, hS3⟩ := mem_filter.mp hS
  have hSC := (thinhi_fam44_spec D hS).1
  obtain ⟨Q₁, hh1, Q₂, hh2, a, b, c, d, e, f, -, rfl⟩ := (thinhi_fam44_iff D).mp hS
  have hA : (Q₁.erase c₁).card = 3 := by rw [card_erase_of_mem a, b]
  have hB : (Q₂.erase c₂).card = 3 := by rw [card_erase_of_mem c, d]
  have eA : Q₁.erase c₁ = Q₁.erase c₁ ∪ Q₂.erase c₂ :=
    eq_of_subset_of_card_le subset_union_left (by rw [hS3, hA])
  have eB : Q₂.erase c₂ = Q₁.erase c₁ ∪ Q₂.erase c₂ :=
    eq_of_subset_of_card_le subset_union_right (by rw [hS3, hB])
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hSC, hS3⟩, ?_, ?_, ?_, ?_⟩
  · rw [← eA]; exact notMem_erase _ _
  · rw [← eB]; exact notMem_erase _ _
  · rw [← eA, insert_erase a]; exact hh1
  · rw [← eB, insert_erase c]; exact hh2

/-- The mean of a family of sets with at least 3 elements, split by the size 3, 4, `≥ 5`. -/
theorem thinhi_mean44 (Fam : Finset (Finset (ℤ × ℤ))) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h3 : ∀ S ∈ Fam, 3 ≤ S.card) :
    ∑ S ∈ Fam, p ^ S.card ≤ ((Fam.filter (fun S => S.card = 3)).card : ℝ) * p ^ 3 +
      ((Fam.filter (fun S => S.card = 4)).card : ℝ) * p ^ 4 + (Fam.card : ℝ) * p ^ 5 := by
  have hterm : ∀ S ∈ Fam, p ^ S.card ≤
      (if S.card = 3 then p ^ 3 else 0) + (if S.card = 4 then p ^ 4 else 0) + p ^ 5 := by
    intro S hS
    have h5 : 0 ≤ p ^ 5 := pow_nonneg hp0 5
    by_cases e3 : S.card = 3
    · rw [if_pos e3, if_neg (by omega), e3]
      linarith
    · by_cases e4 : S.card = 4
      · rw [if_neg e3, if_pos e4, e4]
        linarith
      · rw [if_neg e3, if_neg e4]
        have hle : p ^ S.card ≤ p ^ 5 :=
          pow_le_pow_of_le_one hp0 hp1 (by have := h3 S hS; omega)
        linarith
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    nsmul_eq_mul]

/-- The families of item (i), with one index type: `(c₁, c₂, true)` is the type (2,4);
`(c₁, c₂, false)` is the type (4,4) (empty if the point sets are not disjoint). -/
def thinhi_famI (D : StageData) (i : ((ℤ × ℤ) × (ℤ × ℤ)) × Bool) : Finset (Finset (ℤ × ℤ)) :=
  if i.2 = true then thinhi_fam24 D i.1.1 i.1.2
  else if Disjoint (pt i.1.1) (pt i.1.2) then thinhi_fam44 D i.1.1 i.1.2 else ∅

theorem thinhi_famI_true (D : StageData) (c₁ c₂ : ℤ × ℤ) :
    thinhi_famI D ((c₁, c₂), true) = thinhi_fam24 D c₁ c₂ := by
  simp [thinhi_famI]

theorem thinhi_famI_false (D : StageData) {c₁ c₂ : ℤ × ℤ} (hd : Disjoint (pt c₁) (pt c₂)) :
    thinhi_famI D ((c₁, c₂), false) = thinhi_fam44 D c₁ c₂ := by
  simp [thinhi_famI, hd]

theorem thinhi_famI_empty (D : StageData) {c₁ c₂ : ℤ × ℤ} (hd : ¬ Disjoint (pt c₁) (pt c₂)) :
    thinhi_famI D ((c₁, c₂), false) = ∅ := by
  simp [thinhi_famI, hd]

theorem thinhi_famI_sub (D : StageData) (i : ((ℤ × ℤ) × (ℤ × ℤ)) × Bool) :
    ∀ S ∈ thinhi_famI D i, S ⊆ D.Cand := by
  obtain ⟨⟨c₁, c₂⟩, b⟩ := i
  cases b
  · by_cases hd : Disjoint (pt c₁) (pt c₂)
    · rw [thinhi_famI_false D hd]
      exact fun S hS => (thinhi_fam44_spec D hS).1
    · rw [thinhi_famI_empty D hd]
      intro S hS
      simp at hS
  · rw [thinhi_famI_true]
    exact fun S hS => (thinhi_fam24_spec D hS).1

/-- The members `≠ c` of the triples of `H′` through `c`. -/
def thinhi_tri (D : StageData) (Ω' : Finset (ℤ × ℤ)) (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  ((D.H' Ω').filter (fun R => c ∈ R ∧ R.card = 3)).biUnion (fun R => R.erase c)

theorem thinhi_tri_card (D : StageData) (T : ThinParams) {Ω' : Finset (ℤ × ℤ)}
    (hT1 : D.ThinTriples1 T Ω') {c : ℤ × ℤ} (hc : c ∈ D.Cand) :
    (thinhi_tri D Ω' c).card ≤ T.k₂ * 2 := by
  unfold thinhi_tri
  refine (card_biUnion_le_card_mul _ _ 2 ?_).trans (Nat.mul_le_mul_right _ (hT1 c hc))
  intro R hR
  obtain ⟨-, hcR, h3⟩ := mem_filter.mp hR
  rw [card_erase_of_mem hcR, h3]

/-- A member of `H′` through `c` and `x ≠ c` is a triple, a quadruple, or the pair `{c, x}`. -/
theorem thinhi_size_cases (hS : H0Structure) (D : StageData) {Ω' R : Finset (ℤ × ℤ)}
    {c x : ℤ × ℤ} (hR : R ∈ D.H' Ω') (hc : c ∈ R) (hx : x ∈ R) (hxc : x ≠ c) :
    R.card = 3 ∨ R.card = 4 ∨ ({c, x} : Finset (ℤ × ℤ)) ∈ D.H0 := by
  have hRH := (mem_filter.mp hR).1
  obtain ⟨h2, h4, -⟩ := hS D R hRH
  by_cases e2 : R.card = 2
  · right; right
    have hsub : ({c, x} : Finset (ℤ × ℤ)) ⊆ R := by
      intro y hy
      rcases mem_insert.mp hy with h | h
      · rw [h]; exact hc
      · rw [mem_singleton.mp h]; exact hx
    have heq : ({c, x} : Finset (ℤ × ℤ)) = R :=
      eq_of_subset_of_card_le hsub (by rw [e2, card_pair (Ne.symm hxc)])
    rw [heq]
    exact hRH
  · omega

theorem thinhi_mem9 {α : Type*} [DecidableEq α] {A1 A2 A3 A4 A5 A6 A7 A8 A9 : Finset α} {x : α}
    (h : x ∈ A1 ∨ x ∈ A2 ∨ x ∈ A3 ∨ x ∈ A4 ∨ x ∈ A5 ∨ x ∈ A6 ∨ x ∈ A7 ∨ x ∈ A8 ∨ x ∈ A9) :
    x ∈ A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A6 ∪ A7 ∪ A8 ∪ A9 := by
  simp only [mem_union]
  tauto

theorem thinhi_card9 {α : Type*} [DecidableEq α] (A1 A2 A3 A4 A5 A6 A7 A8 A9 : Finset α) :
    (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A6 ∪ A7 ∪ A8 ∪ A9).card ≤ A1.card + A2.card + A3.card + A4.card +
      A5.card + A6.card + A7.card + A8.card + A9.card := by
  have h8 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A6 ∪ A7 ∪ A8) A9
  have h7 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A6 ∪ A7) A8
  have h6 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A6) A7
  have h5 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5) A6
  have h4 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4) A5
  have h3 := card_union_le (A1 ∪ A2 ∪ A3) A4
  have h2 := card_union_le (A1 ∪ A2) A3
  have h1 := card_union_le A1 A2
  omega

/-- Item (i), deterministic part.  On the events (b), (e), "triples through one candidate" and
"quadruples through two candidates": if no family of the types (2,4), (4,4) has 100 pairwise
disjoint kept members, then the common degree is at most
`4k₂ + k₁ + 2(297 + 594k₂) + 2(1 + 2k₂) + 2(495 + 990k₂)`. -/
theorem thinhi_i_det (hS : H0Structure) (D : StageData) (T : ThinParams)
    (hk : T.k₂ * 2 + T.k₂ * 2 + T.k₁ + 2 * (297 + 297 * (T.k₂ * 2)) + 2 * (1 + 1 * (T.k₂ * 2)) +
      2 * (495 + 495 * (T.k₂ * 2)) ≤ T.ki)
    {Ω' : Finset (ℤ × ℤ)} (hΩ : Ω' ⊆ D.Cand) (hNC : StageData.ThinNoCommonPoint Ω')
    (hCP : D.ThinCommonPartners T Ω') (hT1 : D.ThinTriples1 T Ω') (hQ2 : D.ThinQuads2 T Ω')
    (hno24 : ∀ c₁ ∈ D.Cand, ∀ c₂ ∈ D.Cand, ¬ ∃ T' ∈ (thinhi_fam24 D c₁ c₂).powersetCard 100,
      (T' : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id ∧ ∀ S ∈ T', S ⊆ Ω')
    (hno44 : ∀ c₁ ∈ D.Cand, ∀ c₂ ∈ D.Cand, Disjoint (pt c₁) (pt c₂) →
      ¬ ∃ T' ∈ (thinhi_fam44 D c₁ c₂).powersetCard 100,
        (T' : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id ∧ ∀ S ∈ T', S ⊆ Ω') :
    D.ThinCommonDeg T Ω' := by
  intro c₁ h₁ c₂ h₂ hne
  have hd := hNC c₁ h₁ c₂ h₂ hne
  have hC₁ := hΩ h₁
  have hC₂ := hΩ h₂
  obtain ⟨Y24, hY24Ω, hY24c, hY24m⟩ := thinhi_cover (thinhi_fam24 D c₁ c₂) Ω' 3 99
    (fun S hS => (thinhi_fam24_spec D hS).2.le)
    (fun S hS => card_pos.mp (by rw [(thinhi_fam24_spec D hS).2]; norm_num))
    (hno24 c₁ hC₁ c₂ hC₂)
  obtain ⟨Y42, hY42Ω, hY42c, hY42m⟩ := thinhi_cover (thinhi_fam24 D c₂ c₁) Ω' 3 99
    (fun S hS => (thinhi_fam24_spec D hS).2.le)
    (fun S hS => card_pos.mp (by rw [(thinhi_fam24_spec D hS).2]; norm_num))
    (hno24 c₂ hC₂ c₁ hC₁)
  obtain ⟨Y44, hY44Ω, hY44c, hY44m⟩ := thinhi_cover (thinhi_fam44 D c₁ c₂) Ω' 5 99
    (fun S hS => (thinhi_fam44_spec D hS).2.2)
    (fun S hS => card_pos.mp (by have := (thinhi_fam44_spec D hS).2.1; omega))
    (hno44 c₁ hC₁ c₂ hC₂ hd)
  have hsub : Ω'.filter (fun x => x ≠ c₁ ∧ x ≠ c₂ ∧ (∃ R ∈ D.H' Ω', c₁ ∈ R ∧ x ∈ R) ∧
      ∃ R ∈ D.H' Ω', c₂ ∈ R ∧ x ∈ R) ⊆
      thinhi_tri D Ω' c₁ ∪ thinhi_tri D Ω' c₂ ∪
        Ω'.filter (fun c₃ => ({c₁, c₃} : Finset (ℤ × ℤ)) ∈ D.H0 ∧
          ({c₂, c₃} : Finset (ℤ × ℤ)) ∈ D.H0) ∪
        thinhi_reach D Ω' c₂ Y24 ∪ thinhi_reach D Ω' c₁ Y42 ∪ thinhi_reach D Ω' c₁ {c₂} ∪
        thinhi_reach D Ω' c₂ {c₁} ∪ thinhi_reach D Ω' c₁ Y44 ∪ thinhi_reach D Ω' c₂ Y44 := by
    intro x hx
    obtain ⟨hxΩ, hx1, hx2, ⟨R₁, hR₁, hc₁R, hxR₁⟩, R₂, hR₂, hc₂R, hxR₂⟩ := mem_filter.mp hx
    have hR₁' := mem_filter.mp hR₁
    have hR₂' := mem_filter.mp hR₂
    have htri₂ : R₂.card = 3 → x ∈ thinhi_tri D Ω' c₂ := fun e2 =>
      mem_biUnion.mpr ⟨R₂, mem_filter.mpr ⟨hR₂, hc₂R, e2⟩, mem_erase.mpr ⟨hx2, hxR₂⟩⟩
    apply thinhi_mem9
    rcases thinhi_size_cases hS D hR₁ hc₁R hxR₁ hx1 with e1 | e1 | e1
    · exact Or.inl (mem_biUnion.mpr ⟨R₁, mem_filter.mpr ⟨hR₁, hc₁R, e1⟩,
        mem_erase.mpr ⟨hx1, hxR₁⟩⟩)
    · rcases thinhi_size_cases hS D hR₂ hc₂R hxR₂ hx2 with e2 | e2 | e2
      · exact Or.inr (Or.inl (htri₂ e2))
      · -- type (4,4)
        by_cases hc₂R₁ : c₂ ∈ R₁
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (thinhi_reach_mem hR₁ e1 hc₁R (mem_singleton_self c₂) hc₂R₁ (Ne.symm hne)
              hxR₁ hx1))))))
        · by_cases hc₁R₂ : c₁ ∈ R₂
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (thinhi_reach_mem hR₂ e2 hc₂R (mem_singleton_self c₁) hc₁R₂ hne hxR₂ hx2)))))))
          · obtain ⟨y, hyY, hyS⟩ := hY44m (R₁.erase c₁ ∪ R₂.erase c₂)
              ((thinhi_fam44_iff D).mpr ⟨R₁, hR₁'.1, R₂, hR₂'.1, hc₁R, e1, hc₂R, e2, hc₂R₁,
                hc₁R₂, ⟨x, mem_inter.mpr ⟨hxR₁, hxR₂⟩⟩, rfl⟩)
              (union_subset ((erase_subset _ _).trans hR₁'.2) ((erase_subset _ _).trans hR₂'.2))
            rcases mem_union.mp hyS with hy | hy
            · obtain ⟨hyc, hyR⟩ := mem_erase.mp hy
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                (thinhi_reach_mem hR₁ e1 hc₁R hyY hyR hyc hxR₁ hx1))))))))
            · obtain ⟨hyc, hyR⟩ := mem_erase.mp hy
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (thinhi_reach_mem hR₂ e2 hc₂R hyY hyR hyc hxR₂ hx2))))))))
      · -- type (4,2)
        obtain ⟨y, hyY, hyS⟩ := hY42m (R₁.erase c₁)
          (thinhi_fam24_mem D hR₁'.1 e1 hc₁R hxR₁ hx1 e2) ((erase_subset _ _).trans hR₁'.2)
        obtain ⟨hyc, hyR⟩ := mem_erase.mp hyS
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (thinhi_reach_mem hR₁ e1 hc₁R hyY hyR hyc hxR₁ hx1)))))
    · rcases thinhi_size_cases hS D hR₂ hc₂R hxR₂ hx2 with e2 | e2 | e2
      · exact Or.inr (Or.inl (htri₂ e2))
      · -- type (2,4)
        obtain ⟨y, hyY, hyS⟩ := hY24m (R₂.erase c₂)
          (thinhi_fam24_mem D hR₂'.1 e2 hc₂R hxR₂ hx2 e1) ((erase_subset _ _).trans hR₂'.2)
        obtain ⟨hyc, hyR⟩ := mem_erase.mp hyS
        exact Or.inr (Or.inr (Or.inr (Or.inl
          (thinhi_reach_mem hR₂ e2 hc₂R hyY hyR hyc hxR₂ hx2))))
      · -- type (2,2)
        exact Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨hxΩ, e1, e2⟩)))
  refine (card_le_card hsub).trans ((thinhi_card9 _ _ _ _ _ _ _ _ _).trans ?_)
  have c1 := thinhi_tri_card D T hT1 hC₁
  have c2 := thinhi_tri_card D T hT1 hC₂
  have c3 := hCP c₁ h₁ c₂ h₂ hne
  have c4 := thinhi_reach_card D T hQ2 hC₂ (hY24Ω.trans hΩ) hY24c
  have c5 := thinhi_reach_card D T hQ2 hC₁ (hY42Ω.trans hΩ) hY42c
  have c6 := thinhi_reach_card D T hQ2 hC₁ (Y := {c₂}) (singleton_subset_iff.mpr hC₂) (m := 1)
    (card_singleton c₂).le
  have c7 := thinhi_reach_card D T hQ2 hC₂ (Y := {c₁}) (singleton_subset_iff.mpr hC₁) (m := 1)
    (card_singleton c₁).le
  have c8 := thinhi_reach_card D T hQ2 hC₁ (hY44Ω.trans hΩ) hY44c
  have c9 := thinhi_reach_card D T hQ2 hC₂ (hY44Ω.trans hΩ) hY44c
  omega

/-- Item (i) for general parameters. -/
theorem thinhi_lemma4i_general (T : ThinParams) (σ : ℝ) (hθ0 : 0 < T.θ) (hθ1 : T.θ < 1 / 10)
    (hk : T.k₂ * 2 + T.k₂ * 2 + T.k₁ + 2 * (297 + 297 * (T.k₂ * 2)) + 2 * (1 + 1 * (T.k₂ * 2)) +
      2 * (495 + 495 * (T.k₂ * 2)) ≤ T.ki) :
    StageNumerics → AsymPowLog → H0Structure → H0Pairs → H0Quads → H0CommonTriples →
      Lemma4i T σ := by
  intro hSN hAP hS hP hQ hCT
  apply thinItem_of_bad_events
  intro C₁ hC
  obtain ⟨Nstar, hfacts⟩ := thinhi_stage hSN hAP σ T.θ hθ0 hθ1 C₁ hC
  refine ⟨Nstar, fun D hD _ => ?_⟩
  have F := hfacts D hD
  have hp0 : (0 : ℝ) ≤ ((D.keepProb T.θ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hp1 : ((D.keepProb T.θ : ℝ≥0) : ℝ) ≤ 1 := by
    have h : D.keepProb T.θ ≤ 1 := min_le_left _ _
    exact_mod_cast h
  refine ⟨((ℤ × ℤ) × (ℤ × ℤ)) × Bool, (D.Cand ×ˢ D.Cand) ×ˢ (Finset.univ : Finset Bool),
    fun i ω => ∃ T' ∈ (thinhi_famI D i).powersetCard 100,
      (T' : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id ∧ ∀ S ∈ T', S ⊆ D.kept ω, ?_, ?_⟩
  · intro ω hω
    by_contra hno
    apply hω
    intro hNC hCP hT1 hQ2
    refine thinhi_i_det hS D T hk (thin_kept_subset D ω) hNC hCP hT1 hQ2 ?_ ?_
    · intro c₁ hc₁ c₂ hc₂ hbad
      rw [← thinhi_famI_true D c₁ c₂] at hbad
      exact hno ⟨((c₁, c₂), true),
        mem_product.mpr ⟨mem_product.mpr ⟨hc₁, hc₂⟩, mem_univ _⟩, hbad⟩
    · intro c₁ hc₁ c₂ hc₂ hd hbad
      rw [← thinhi_famI_false D hd] at hbad
      exact hno ⟨((c₁, c₂), false),
        mem_product.mpr ⟨mem_product.mpr ⟨hc₁, hc₂⟩, mem_univ _⟩, hbad⟩
  · have hNr : (3 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast F.hN
    have hNpos : (0 : ℝ) ≤ (D.N : ℝ) := by linarith
    refine thinhi_sum_le _ _
      (fun i => ∑ S ∈ thinhi_famI D i, ((D.keepProb T.θ : ℝ≥0) : ℝ) ^ S.card)
      (D.N : ℝ) hNr ?_ ?_ ?_ ?_
    · rw [card_product, card_product, thin_card_cand, Finset.card_univ, Fintype.card_bool]
      exact F.idx_i
    · intro i _
      exact Finset.sum_nonneg (fun S _ => pow_nonneg hp0 _)
    · rintro ⟨⟨c₁, c₂⟩, b⟩ hi
      obtain ⟨hcc, -⟩ := mem_product.mp hi
      obtain ⟨hc₁, hc₂⟩ := mem_product.mp hcc
      cases b
      · show ∑ S ∈ thinhi_famI D ((c₁, c₂), false), ((D.keepProb T.θ : ℝ≥0) : ℝ) ^ S.card ≤ _
        by_cases hd : Disjoint (pt c₁) (pt c₂)
        · rw [thinhi_famI_false D hd]
          refine (thinhi_mean44 _ _ hp0 hp1 (fun S hS => (thinhi_fam44_spec D hS).2.1)).trans
            (le_trans ?_ F.mu_44)
          exact add_le_add (add_le_add
            (mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (thinhi_fam44_card3 hCT D F.cr hc₁ hc₂ hd)) (pow_nonneg hp0 3))
            (mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (thinhi_fam44_card4 hQ D F.cr hc₁ hc₂)) (pow_nonneg hp0 4)))
            (mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (thinhi_fam44_card hQ D F.cr hc₁ hc₂)) (pow_nonneg hp0 5))
        · rw [thinhi_famI_empty D hd, Finset.sum_empty]
          exact Real.rpow_nonneg hNpos _
      · show ∑ S ∈ thinhi_famI D ((c₁, c₂), true), ((D.keepProb T.θ : ℝ≥0) : ℝ) ^ S.card ≤ _
        rw [thinhi_famI_true, thinhi_mean_const _ _ 3 (fun S hS => (thinhi_fam24_spec D hS).2)]
        exact le_trans (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (thinhi_fam24_card hP hQ D F.cr hc₁ hc₂)) (pow_nonneg hp0 3)) F.mu_24
    · intro i _
      exact thinhi_prob_disjoint D T.θ _ (thinhi_famI_sub D i) 100

/-- **Lemma 4⁺ (i)** (STT_PROOF §10.3). -/
theorem lemma4i : Lemma4i paperThin (6 / 5) :=
  thinhi_lemma4i_general paperThin (6 / 5) (by norm_num [paperThin]) (by norm_num [paperThin])
    (by norm_num [paperThin]) stageNumerics asymPowLog h0Structure h0Pairs h0Quads h0CommonTriples

end Erdos1194Log
