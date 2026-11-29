import Erdos1194.ProbBasics

/-!
# Erdős 1194, upper side: Lemma 4 (a), (b) (package A7)

* (The general tools for the items of Lemma 4, prefix `thin_`, are in `ProbBasics.lean` since the
  merge of wave A.)  They are: the union step `thinItem_of_bad_events`
  ("a `ThinItem` follows from a bound for each of finitely many bad events"), membership in the kept
  set, the probability that a set of candidates is kept, the number of kept candidates with a
  property as a weighted sum `wsum`.
* `lemma4a_of`: Lemma 4(a) from `StageNumerics`, `AsymExp` and the two Bernstein tails.
* `lemma4b_of`: Lemma 4(b) from `StageNumerics`, `AsymPowLog`.

No `sorry`.
-/

namespace Erdos1194Log

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

/- ## 2. Lemma 4(a) -/

/-- One class: the number of kept candidates is outside `[D₀/2, 2D₀]` with probability at most
`exp(-3D₀/8) + exp(-D₀/8)`. -/
theorem thin4a_class (hU : BernsteinUpperSimple) (hL : BernsteinLower) (D : StageData) (θ : ℝ)
    {d : ℤ} (hd : d ∈ D.I) (hW : 0 < D.W) (hD0 : 0 < D.D0 θ)
    (hkp : ((D.keepProb θ : ℝ≥0) : ℝ) = D.D0 θ / D.W) :
    (((D.thinLaw θ).probability (fun ω =>
        ¬ (D.D0 θ / 2 ≤ (((D.kept ω).filter (fun c => c.1 = d)).card : ℝ) ∧
          (((D.kept ω).filter (fun c => c.1 = d)).card : ℝ) ≤ 2 * D.D0 θ)) : ℝ≥0) : ℝ) ≤
      Real.exp (-(3 * D.D0 θ) / 8) + Real.exp (-(D.D0 θ / 8)) := by
  have hWr : (0 : ℝ) < ((D.W : ℤ) : ℝ) := by exact_mod_cast hW
  have hmean : ∑ i : {c // c ∈ D.Cand},
      (if i.1.1 = d then (1 : ℝ) else 0) * ((D.keepProb θ : ℝ≥0) : ℝ) = D.D0 θ := by
    rw [thin_mean_filter D θ (fun c => c.1 = d), thin_card_class D hd, thin_Wn_cast D hW.le, hkp]
    field_simp
  have ha : ∀ i : {c // c ∈ D.Cand}, 0 ≤ (if i.1.1 = d then (1 : ℝ) else 0) ∧
      (if i.1.1 = d then (1 : ℝ) else 0) ≤ 1 := by
    intro i
    by_cases h : i.1.1 = d <;> simp [h]
  have hUp := hU {c // c ∈ D.Cand} (fun _ => D.keepProb θ) (fun _ => min_le_left _ _)
    (fun i => if i.1.1 = d then (1 : ℝ) else 0) 1 (D.D0 θ) (D.D0 θ) one_pos ha (le_of_eq hmean)
    hD0 le_rfl
  have hLo := hL {c // c ∈ D.Cand} (fun _ => D.keepProb θ) (fun _ => min_le_left _ _)
    (fun i => if i.1.1 = d then (1 : ℝ) else 0) 1 (D.D0 θ) (D.D0 θ / 2) one_pos ha
    (le_of_eq hmean) (half_pos hD0)
  rw [hmean] at hLo
  have e1 : -(3 * D.D0 θ) / (8 * 1) = -(3 * D.D0 θ) / 8 := by ring
  have e2 : -((D.D0 θ / 2) ^ 2) / (2 * 1 * D.D0 θ) = -(D.D0 θ / 8) := by
    field_simp
    ring
  rw [e1] at hUp
  rw [e2] at hLo
  have hmono : (D.thinLaw θ).probability (fun ω =>
        ¬ (D.D0 θ / 2 ≤ (((D.kept ω).filter (fun c => c.1 = d)).card : ℝ) ∧
          (((D.kept ω).filter (fun c => c.1 = d)).card : ℝ) ≤ 2 * D.D0 θ)) ≤
      (D.thinLaw θ).probability (fun ω =>
        D.D0 θ + D.D0 θ ≤ wsum (fun i : {c // c ∈ D.Cand} => if i.1.1 = d then (1 : ℝ) else 0) ω ∨
        wsum (fun i : {c // c ∈ D.Cand} => if i.1.1 = d then (1 : ℝ) else 0) ω ≤
          D.D0 θ - D.D0 θ / 2) := by
    apply (D.thinLaw θ).probability_mono
    intro ω h
    rw [thin_card_kept_filter D ω (fun c => c.1 = d)] at h
    by_contra hno
    push Not at hno
    exact h ⟨by linarith [hno.2], by linarith [hno.1]⟩
  have hor := (D.thinLaw θ).probability_or_le
    (fun ω => D.D0 θ + D.D0 θ ≤
      wsum (fun i : {c // c ∈ D.Cand} => if i.1.1 = d then (1 : ℝ) else 0) ω)
    (fun ω => wsum (fun i : {c // c ∈ D.Cand} => if i.1.1 = d then (1 : ℝ) else 0) ω ≤
      D.D0 θ - D.D0 θ / 2)
  have h5 := NNReal.coe_le_coe.mpr (hmono.trans hor)
  rw [NNReal.coe_add] at h5
  have hUp' : (((D.thinLaw θ).probability (fun ω => D.D0 θ + D.D0 θ ≤
      wsum (fun i : {c // c ∈ D.Cand} => if i.1.1 = d then (1 : ℝ) else 0) ω) : ℝ≥0) : ℝ) ≤
      Real.exp (-(3 * D.D0 θ) / 8) := hUp
  have hLo' : (((D.thinLaw θ).probability (fun ω =>
      wsum (fun i : {c // c ∈ D.Cand} => if i.1.1 = d then (1 : ℝ) else 0) ω ≤
        D.D0 θ - D.D0 θ / 2) : ℝ≥0) : ℝ) ≤ Real.exp (-(D.D0 θ / 8)) := hLo
  linarith

/-- Lemma 4(a) for an arbitrary exponent `θ ∈ (0, 1)` of the thinning. -/
theorem thin4a_general (T : ThinParams) (σ : ℝ) (hθ0 : 0 < T.θ) (hθ1 : T.θ < 1) :
    StageNumerics → AsymExp → BernsteinUpperSimple → BernsteinLower → Lemma4a T σ := by
  intro hSN hAE hU hL
  apply thinItem_of_bad_events
  intro C₁ hC
  obtain ⟨N₁, hN₁⟩ := hSN C₁ σ T.θ hC hθ0 hθ1
  obtain ⟨N₂, hN₂⟩ := hAE (1 / 8) T.θ 2 (by norm_num) hθ0
  refine ⟨max N₁ (max N₂ 160), fun D hD _ => ?_⟩
  have hNge : max N₂ 160 ≤ D.N := (le_max_right _ _).trans hD.hN
  obtain ⟨h3, -, -, -, -, hn, hD0W, hkp⟩ := hN₁ D (thin_hyp_mono hD (le_max_left _ _))
  have hexp := hN₂ D.N ((le_max_left _ _).trans hNge)
  have h160 : (160 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast (le_max_right _ _).trans hNge
  have hNpos : (0 : ℝ) < (D.N : ℝ) := by linarith
  have hD0 : 0 < D.D0 T.θ := Real.rpow_pos_of_pos hNpos _
  have hWr : (0 : ℝ) < ((D.W : ℤ) : ℝ) := lt_of_lt_of_le hD0 hD0W
  have hW : 0 < D.W := by exact_mod_cast hWr
  refine ⟨ℤ, D.I, fun d ω =>
    ¬ (D.D0 T.θ / 2 ≤ (((D.kept ω).filter (fun c => c.1 = d)).card : ℝ) ∧
      (((D.kept ω).filter (fun c => c.1 = d)).card : ℝ) ≤ 2 * D.D0 T.θ), ?_, ?_⟩
  · intro ω hω
    by_contra hno
    push Not at hno
    exact hω (fun d hd => hno d hd)
  · have hterm : ∀ d ∈ D.I, (((D.thinLaw T.θ).probability (fun ω =>
        ¬ (D.D0 T.θ / 2 ≤ (((D.kept ω).filter (fun c => c.1 = d)).card : ℝ) ∧
          (((D.kept ω).filter (fun c => c.1 = d)).card : ℝ) ≤ 2 * D.D0 T.θ)) : ℝ≥0) : ℝ) ≤
        2 * ((D.N : ℝ) ^ 2)⁻¹ := by
      intro d hd
      have h1 := thin4a_class hU hL D T.θ hd hW hD0 hkp
      have e : (D.N : ℝ) ^ (-(2 : ℝ)) = ((D.N : ℝ) ^ 2)⁻¹ := by
        rw [Real.rpow_neg hNpos.le, Real.rpow_two]
      have hexp' : Real.exp (-(D.D0 T.θ / 8)) ≤ ((D.N : ℝ) ^ 2)⁻¹ := by
        rw [← e]
        have e3 : -(D.D0 T.θ / 8) = -(1 / 8 * (D.N : ℝ) ^ T.θ) := by
          unfold StageData.D0
          ring
        rw [e3]
        exact hexp
      have hexp2 : Real.exp (-(3 * D.D0 T.θ) / 8) ≤ Real.exp (-(D.D0 T.θ / 8)) := by
        apply Real.exp_le_exp.mpr
        linarith
      linarith
    have hsum := Finset.sum_le_card_nsmul D.I _ _ hterm
    rw [nsmul_eq_mul] at hsum
    refine hsum.trans ?_
    have hn' : (D.I.card : ℝ) ≤ 2 * (D.N : ℝ) := by
      have : D.I.card ≤ 2 * D.N := hn
      exact_mod_cast this
    have hinv : (0 : ℝ) ≤ 2 * ((D.N : ℝ) ^ 2)⁻¹ := by positivity
    calc (D.I.card : ℝ) * (2 * ((D.N : ℝ) ^ 2)⁻¹)
        ≤ 2 * (D.N : ℝ) * (2 * ((D.N : ℝ) ^ 2)⁻¹) := mul_le_mul_of_nonneg_right hn' hinv
      _ = 4 / (D.N : ℝ) := by
          field_simp
          ring
      _ ≤ 1 / 40 := by
          rw [div_le_div_iff₀ hNpos (by norm_num)]
          linarith

/-- **Lemma 4(a)** (PAPER_G §4), from the numerical facts of a stage, `AsymExp` and the Bernstein
tails. -/
theorem lemma4a_of :
    StageNumerics → AsymExp → BernsteinUpperSimple → BernsteinLower → Lemma4a paperThin (6 / 5) :=
  thin4a_general paperThin (6 / 5) (by norm_num [paperThin]) (by norm_num [paperThin])

/- ## 3. Lemma 4(b) -/

/-- The ordered pairs of distinct candidates with a common point. -/
def thin4bPairs (D : StageData) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (D.Cand ×ˢ D.Cand).filter (fun q => q.1 ≠ q.2 ∧ ¬ Disjoint (pt q.1) (pt q.2))

/-- A candidate shares a point with at most `4n` candidates: there are at most `4n²W` ordered
pairs of candidates with a common point. -/
theorem thin4bPairs_card (D : StageData) : (thin4bPairs D).card ≤ D.n * D.Wn * D.n * 4 := by
  have hsub : thin4bPairs D ⊆ (D.Cand ×ˢ D.I).biUnion (fun r =>
      (({r.1.2, r.1.2 + r.1.1, r.1.2 - r.2, r.1.2 + r.1.1 - r.2} : Finset ℤ)).image
        (fun z' => (r.1, (r.2, z')))) := by
    intro q hq
    obtain ⟨⟨d, z⟩, ⟨d', z'⟩⟩ := q
    simp only [thin4bPairs, mem_filter, mem_product] at hq
    obtain ⟨⟨hc, hc'⟩, -, hnd⟩ := hq
    obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp hnd
    simp only [pt, mem_insert, mem_singleton] at hx hx'
    have hd' : d' ∈ D.I := (mem_product.mp hc').1
    refine mem_biUnion.mpr ⟨((d, z), d'), mem_product.mpr ⟨hc, hd'⟩, mem_image.mpr ⟨z', ?_, rfl⟩⟩
    simp only [mem_insert, mem_singleton]
    omega
  have hcard := Finset.card_biUnion_le_card_mul (D.Cand ×ˢ D.I) (fun r =>
      (({r.1.2, r.1.2 + r.1.1, r.1.2 - r.2, r.1.2 + r.1.1 - r.2} : Finset ℤ)).image
        (fun z' => (r.1, (r.2, z')))) 4
      (fun r _ => Finset.card_image_le.trans Finset.card_le_four)
  have h := (Finset.card_le_card hsub).trans hcard
  rw [card_product, thin_card_cand] at h
  exact h

/-- Lemma 4(b) for an arbitrary exponent `θ ∈ (0, 1/2)` of the thinning. -/
theorem thin4b_general (T : ThinParams) (σ : ℝ) (hθ0 : 0 < T.θ) (hθ1 : T.θ < 1 / 2) :
    StageNumerics → AsymPowLog → Lemma4b T σ := by
  intro hSN hAP
  apply thinItem_of_bad_events
  intro C₁ hC
  obtain ⟨N₁, hN₁⟩ := hSN C₁ σ T.θ hC hθ0 (by linarith)
  obtain ⟨N₂, hN₂⟩ := hAP (16 * 1.02 / C₁) (1 / 40) (T.θ + T.θ - 1) 0 1 0 (by norm_num)
    (by linarith)
  refine ⟨max N₁ N₂, fun D hD _ => ?_⟩
  obtain ⟨h3, -, -, heta, -, hn, hD0W, hkp⟩ := hN₁ D (thin_hyp_mono hD (le_max_left _ _))
  have hasym := hN₂ D.N ((le_max_right _ _).trans hD.hN)
  have hNpos : (0 : ℝ) < (D.N : ℝ) := by
    have : (3 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast h3
    linarith
  have hD0 : 0 < D.D0 T.θ := Real.rpow_pos_of_pos hNpos _
  have hWr : (0 : ℝ) < ((D.W : ℤ) : ℝ) := lt_of_lt_of_le hD0 hD0W
  have hW : 0 < D.W := by exact_mod_cast hWr
  refine ⟨(ℤ × ℤ) × (ℤ × ℤ), thin4bPairs D,
    fun q ω => q.1 ∈ D.kept ω ∧ q.2 ∈ D.kept ω, ?_, ?_⟩
  · intro ω hω
    unfold StageData.ThinNoCommonPoint at hω
    push Not at hω
    obtain ⟨c, hc, c', hc', hne, hnd⟩ := hω
    refine ⟨(c, c'), ?_, hc, hc'⟩
    simp only [thin4bPairs, mem_filter, mem_product]
    exact ⟨⟨thin_kept_subset D ω hc, thin_kept_subset D ω hc'⟩, hne, hnd⟩
  · have hterm : ∀ q ∈ thin4bPairs D, (((D.thinLaw T.θ).probability
        (fun ω => q.1 ∈ D.kept ω ∧ q.2 ∈ D.kept ω) : ℝ≥0) : ℝ) = (D.D0 T.θ / D.W) ^ 2 := by
      intro q hq
      simp only [thin4bPairs, mem_filter, mem_product] at hq
      rw [thin_prob_pair_kept D T.θ hq.1.1 hq.1.2 hq.2.1, NNReal.coe_pow, hkp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    -- the numerical part
    have hcard : ((thin4bPairs D).card : ℝ) ≤ 4 * (D.n : ℝ) ^ 2 * (D.W : ℝ) := by
      have h := thin4bPairs_card D
      have h' : ((thin4bPairs D).card : ℝ) ≤ ((D.n * D.Wn * D.n * 4 : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at h'
      rw [thin_Wn_cast D hW.le] at h'
      linarith
    have hn' : (D.n : ℝ) ≤ 2 * (D.N : ℝ) := by exact_mod_cast hn
    have hn0 : (0 : ℝ) ≤ (D.n : ℝ) := Nat.cast_nonneg _
    have hnsq : (D.n : ℝ) ^ 2 ≤ 4 * (D.N : ℝ) ^ 2 := by nlinarith
    have hpow : (D.N : ℝ) ^ (T.θ + T.θ - 1) = D.D0 T.θ * D.D0 T.θ / (D.N : ℝ) := by
      unfold StageData.D0
      rw [Real.rpow_sub hNpos, Real.rpow_add hNpos, Real.rpow_one]
    rw [hpow, Real.rpow_zero, Real.rpow_one, Real.rpow_zero] at hasym
    have hsq : 0 ≤ (D.D0 T.θ / D.W) ^ 2 := by positivity
    calc ((thin4bPairs D).card : ℝ) * (D.D0 T.θ / D.W) ^ 2
        ≤ 4 * (D.n : ℝ) ^ 2 * (D.W : ℝ) * (D.D0 T.θ / D.W) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard hsq
      _ = (D.n : ℝ) ^ 2 * (4 * D.D0 T.θ ^ 2 / D.W) := by
          field_simp
      _ ≤ 4 * (D.N : ℝ) ^ 2 * (4 * D.D0 T.θ ^ 2 / D.W) :=
          mul_le_mul_of_nonneg_right hnsq (by positivity)
      _ = 16 * (D.D0 T.θ * D.D0 T.θ / (D.N : ℝ)) * ((D.N : ℝ) ^ 3 / D.W) := by
          field_simp
          ring
      _ ≤ 16 * (D.D0 T.θ * D.D0 T.θ / (D.N : ℝ)) * (1.02 * Real.log D.N / C₁) :=
          mul_le_mul_of_nonneg_left heta (by positivity)
      _ = 16 * 1.02 / C₁ * (D.D0 T.θ * D.D0 T.θ / (D.N : ℝ)) * Real.log D.N := by
          field_simp
      _ ≤ 1 / 40 := by linarith

/-- **Lemma 4(b)** (PAPER_G §4), from the numerical facts of a stage and `AsymPowLog`. -/
theorem lemma4b_of : StageNumerics → AsymPowLog → Lemma4b paperThin (6 / 5) :=
  thin4b_general paperThin (6 / 5) (by norm_num [paperThin]) (by norm_num [paperThin])

end Erdos1194Log
