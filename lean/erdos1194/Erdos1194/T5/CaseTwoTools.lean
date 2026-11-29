import Erdos1194.T5.CaseOne
import Erdos1194.LemmaT
import Erdos1194.Asymptotics

/-!
# Erdős 1194, upper side: Lemma 5 (module T5) — tools for the cases with two candidates

No `sorry`.  All helpers have the prefix `c7a_`.

* `c7a_lemT`: Lemma T (`i = 2`) for a family of pairs of candidates, in the language of a stage.
* `c7a_Facts`, `c7a_facts`: the numerical facts of a stage for `N ≥ N*(C₁)`.
* `c7a_family`: Lemma T with the thresholds `Γ·X₀·log N`, `Γ·X₁·log N`.
* `c7a_asym`: `K·N·D₀³·(log N)² ≤ N^(1 + 15θ/2)` for large `N`.
* `c7a_mem_decSols_kept`: the kept decorated solutions are the decorated solutions over all
  candidates whose candidates are kept.
* `c7a_key`, `c7a_Key_inj`, `c7a_count_key`: elimination of the base point of a candidate that
  holds one coordinate, and the count of the decorated solutions through a candidate `e` whose
  other candidate holds one coordinate.
* `c7a_code_count`: the count with the injective code of `T5/CaseOne.lean` for two candidates.
-/

namespace Erdos1194Log

namespace T5

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

/- ## 1. Lemma T for pairs of candidates -/

/-- Lemma T (`i = 2`) for a family `S` with the pairs `F j` of candidates: except with
probability `(1 + |Ω|)·e^{-s}`, at most `2m·max(e²μ₀, s)·max(e²μ₁, s)` members are kept. -/
theorem c7a_lemT {J : Type} [DecidableEq J] (D : StageData) (θ : ℝ) (S : Finset J)
    (F : J → Finset (ℤ × ℤ)) (m : ℕ) (mu0 mu1 s : ℝ)
    (hsub : ∀ j ∈ S, F j ⊆ D.Cand) (hcard : ∀ j ∈ S, (F j).card = 2)
    (hmult : ∀ X : Finset (ℤ × ℤ), (S.filter (fun j => F j = X)).card ≤ m)
    (h0 : (S.card : ℝ) * ((D.keepProb θ : ℝ≥0) : ℝ) ^ 2 ≤ mu0)
    (h1 : ∀ e ∈ D.Cand,
      ((S.filter (fun j => e ∈ F j)).card : ℝ) * ((D.keepProb θ : ℝ≥0) : ℝ) ≤ mu1)
    (hs : 1 ≤ s) :
    (((D.thinLaw θ).probability (fun ω =>
        (m : ℝ) * 2 * (max (Real.exp 2 * mu0) s * max (Real.exp 2 * mu1) s) <
          ((S.filter (fun j => F j ⊆ D.kept ω)).card : ℝ)) : ℝ≥0) : ℝ) ≤
      (1 + (D.Cand.card : ℝ)) * Real.exp (-s) := by
  have hp0 : (0 : ℝ) ≤ ((D.keepProb θ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hc' : ∀ j ∈ S, ((F j).subtype (fun c => c ∈ D.Cand)).card = 2 := by
    intro j hj
    rw [Finset.card_subtype, Finset.filter_true_of_mem (hsub j hj), hcard j hj]
  have h := lemmaT {c // c ∈ D.Cand} J (fun _ => D.keepProb θ) (fun _ => min_le_left _ _) S
    (fun j => (F j).subtype (fun c => c ∈ D.Cand)) 2 m (fun l => if l = 0 then mu0 else mu1) s
    (by norm_num) hc' ?_ ?_ hs
  · have e1 : ∏ l ∈ Finset.range 2, max (Real.exp 2 * (if l = 0 then mu0 else mu1)) s =
        max (Real.exp 2 * mu0) s * max (Real.exp 2 * mu1) s := by
      rw [Finset.prod_range_succ, Finset.prod_range_one]
      simp
    have e2 : (Fintype.card {c // c ∈ D.Cand} : ℝ) = (D.Cand.card : ℝ) := by
      rw [Fintype.card_coe]
    rw [e1, e2] at h
    have e3 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [e3] at h
    have e4 : (1 + (D.Cand.card : ℝ)) ^ (2 - 1) = 1 + (D.Cand.card : ℝ) := by norm_num
    rw [e4] at h
    refine le_trans ?_ h
    apply NNReal.coe_le_coe.mpr
    apply (D.thinLaw θ).probability_mono
    intro ω hω
    have hfe : S.filter (fun j => F j ⊆ D.kept ω) =
        S.filter (fun j => (F j).subtype (fun c => c ∈ D.Cand) ⊆ selectedByBits ω) := by
      apply Finset.filter_congr
      intro j hj
      constructor
      · intro hk a ha
        obtain ⟨_, hb⟩ := thin_mem_kept.mp (hk (Finset.mem_subtype.mp ha))
        exact mem_selectedByBits_iff.mpr hb
      · intro hk c hc
        have h1 : (⟨c, hsub j hj hc⟩ : {c // c ∈ D.Cand}) ∈
            (F j).subtype (fun c => c ∈ D.Cand) := Finset.mem_subtype.mpr hc
        exact thin_mem_kept.mpr ⟨hsub j hj hc, mem_selectedByBits_iff.mp (hk h1)⟩
    rw [hfe] at hω
    exact hω
  · intro X
    refine le_trans (Finset.card_le_card ?_) (hmult (X.map (Function.Embedding.subtype _)))
    intro j hj
    obtain ⟨hjS, hjX⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨hjS, ?_⟩
    rw [← hjX, Finset.subtype_map, Finset.filter_true_of_mem (hsub j hjS)]
  · intro T hT
    have hterm : ∀ j ∈ S.filter (fun j => T ⊆ (F j).subtype (fun c => c ∈ D.Cand)),
        ∏ _e ∈ (F j).subtype (fun c => c ∈ D.Cand) \ T, ((D.keepProb θ : ℝ≥0) : ℝ) =
          ((D.keepProb θ : ℝ≥0) : ℝ) ^ (2 - T.card) := by
      intro j hj
      obtain ⟨hjS, hTj⟩ := Finset.mem_filter.mp hj
      have h2 := Finset.card_sdiff_add_card_eq_card hTj
      have h3 := hc' j hjS
      rw [Finset.prod_const]
      congr 1
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hT' : T.card = 0 ∨ T.card = 1 := by omega
    rcases hT' with hT0 | hT1
    · rw [hT0]
      have hTe : T = ∅ := Finset.card_eq_zero.mp hT0
      rw [hTe, Finset.filter_true_of_mem (fun j _ => Finset.empty_subset _)]
      simpa using h0
    · rw [hT1]
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp hT1
      have hle : (S.filter (fun j => T ⊆ (F j).subtype (fun c => c ∈ D.Cand))).card ≤
          (S.filter (fun j => e.1 ∈ F j)).card := by
        apply Finset.card_le_card
        intro j hj
        obtain ⟨hjS, hTj⟩ := Finset.mem_filter.mp hj
        refine Finset.mem_filter.mpr ⟨hjS, ?_⟩
        rw [he, Finset.singleton_subset_iff] at hTj
        exact Finset.mem_subtype.mp hTj
      have hle' : ((S.filter (fun j => T ⊆ (F j).subtype (fun c => c ∈ D.Cand))).card : ℝ) ≤
          ((S.filter (fun j => e.1 ∈ F j)).card : ℝ) := by exact_mod_cast hle
      have h3 := h1 e.1 e.2
      have h4 := mul_le_mul_of_nonneg_right hle' hp0
      simp only [one_ne_zero, if_false, Nat.add_one_sub_one, pow_one]
      linarith

/- ## 2. The numerical facts of a stage -/

/-- The constant of the means: every mean of a family is at most `Λ·X·log N`. -/
noncomputable def c7a_Lam (C₁ : ℝ) : ℝ := 6000 * (1.02 / C₁ + 1)

/-- The constant of the thresholds: `Γ = e²·Λ + 100`. -/
noncomputable def c7a_Gam (C₁ : ℝ) : ℝ := Real.exp 2 * c7a_Lam C₁ + 100

theorem c7a_Lam_pos {C₁ : ℝ} (hC : 0 < C₁) : 0 < c7a_Lam C₁ := by
  unfold c7a_Lam
  have : 0 < 1.02 / C₁ := div_pos (by norm_num) hC
  linarith

theorem c7a_Gam_pos {C₁ : ℝ} (hC : 0 < C₁) : 0 < c7a_Gam C₁ := by
  unfold c7a_Gam
  have := mul_pos (Real.exp_pos 2) (c7a_Lam_pos hC)
  linarith

/-- The threshold `max(e²μ, 100·ℓ)` is at most `Γ·X·ℓ` if `μ ≤ Λ·X·ℓ`. -/
theorem c7a_max_le (Λ X ℓ mu : ℝ) (hΛ : 0 ≤ Λ) (hX : 1 ≤ X) (hℓ : 0 ≤ ℓ)
    (hmu : mu ≤ Λ * X * ℓ) :
    max (Real.exp 2 * mu) (100 * ℓ) ≤ (Real.exp 2 * Λ + 100) * X * ℓ := by
  have he := (Real.exp_pos 2).le
  have h1 : Real.exp 2 * mu ≤ Real.exp 2 * (Λ * X * ℓ) := mul_le_mul_of_nonneg_left hmu he
  have h2 : 0 ≤ Real.exp 2 * (Λ * X * ℓ) := by positivity
  have h3 : 100 * ℓ ≤ 100 * (X * ℓ) := by nlinarith
  have h4 : 0 ≤ 100 * ℓ := by positivity
  have e : (Real.exp 2 * Λ + 100) * X * ℓ = Real.exp 2 * (Λ * X * ℓ) + 100 * (X * ℓ) := by ring
  rw [e]
  exact max_le (by linarith) (by linarith)

/-- The facts on a stage that the cases with two candidates need (`N ≥ N*(C₁)`). -/
structure c7a_Facts (D : StageData) (C₁ : ℝ) : Prop where
  hN : (3 : ℝ) ≤ (D.N : ℝ)
  hlog : 1 ≤ Real.log D.N
  heta : (D.N : ℝ) ^ 3 / D.W ≤ 1.02 * Real.log D.N / C₁
  hn : (D.n : ℝ) ≤ 2 * (D.N : ℝ)
  hA : (D.A.card : ℝ) ≤ 2 * (D.N : ℝ)
  hW : (0 : ℝ) < (D.W : ℝ)
  hp : ((D.keepProb paperThin.θ : ℝ≥0) : ℝ) = D.D0 paperThin.θ / D.W
  hD0 : 1 ≤ D.D0 paperThin.θ
  hcand : (D.Cand.card : ℝ) = (D.n : ℝ) * (D.W : ℝ)
  hI : ∀ c ∈ D.Cand, c.1 ∈ D.I
  hprob : 2 * ((uRange D).card : ℝ) *
    ((1 + (D.Cand.card : ℝ)) * Real.exp (-(100 * Real.log D.N))) ≤ 1 / 100

/-- The facts hold for `N ≥ N*(C₁)`. -/
theorem c7a_facts (C₁ : ℝ) (hC : 0 < C₁) :
    ∃ Nstar : ℕ, ∀ D : StageData, D.Hyp C₁ Nstar (6 / 5) → c7a_Facts D C₁ := by
  obtain ⟨N₁, hN₁⟩ := stageNumerics C₁ (6 / 5) paperThin.θ hC (by norm_num [paperThin])
    (by norm_num [paperThin])
  refine ⟨N₁, fun D hD => ?_⟩
  obtain ⟨h3, hlog, -, heta, -, hn, hD0W, hkp⟩ := hN₁ D hD
  have hN3 : (3 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast h3
  have hNpos : (0 : ℝ) < (D.N : ℝ) := by linarith
  have hD0 : 1 ≤ D.D0 paperThin.θ := by
    unfold StageData.D0
    exact Real.one_le_rpow (by linarith) (by norm_num [paperThin])
  have hWr : (0 : ℝ) < ((D.W : ℤ) : ℝ) := lt_of_lt_of_le (by linarith) hD0W
  have hW0 : 0 ≤ D.W := by
    have : (0 : ℤ) < D.W := by exact_mod_cast hWr
    exact this.le
  have hWn := thin_Wn_cast D hW0
  have hcand : (D.Cand.card : ℝ) = (D.n : ℝ) * (D.W : ℝ) := by
    rw [thin_card_cand, Nat.cast_mul, hWn]
  have hWnle : D.Wn ≤ D.N ^ 4 := by
    have h1 : D.Wn ≤ D.P := by
      unfold StageData.Wn StageData.W
      omega
    exact h1.trans hD.hPhi
  have hcandN : D.Cand.card ≤ 2 * D.N ^ 5 := by
    rw [thin_card_cand]
    have h1 : D.n * D.Wn ≤ 2 * D.N * D.N ^ 4 := Nat.mul_le_mul hn hWnle
    have h3 : 2 * D.N * D.N ^ 4 = 2 * D.N ^ 5 := by ring
    omega
  refine ⟨hN3, hlog, heta, by exact_mod_cast hn, by exact_mod_cast hD.card, hWr, hkp, hD0,
    hcand, ?_, ?_⟩
  · intro c hc
    unfold StageData.Cand at hc
    exact (mem_product.mp hc).1
  · have hb : D.A.card + 2 * (D.n * D.Wn) ≤ 6 * D.N ^ 5 := by
      have h1 : D.n * D.Wn ≤ 2 * D.N * D.N ^ 4 := Nat.mul_le_mul hn hWnle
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
    have hc1 : 1 + (D.Cand.card : ℝ) ≤ 3 * (D.N : ℝ) ^ 5 := by
      have h : (D.Cand.card : ℝ) ≤ ((2 * D.N ^ 5 : ℕ) : ℝ) := by exact_mod_cast hcandN
      push_cast at h
      have h5 : (1 : ℝ) ≤ (D.N : ℝ) ^ 5 := one_le_pow₀ (by linarith)
      linarith
    have hexp : Real.exp (-(100 * Real.log D.N)) = ((D.N : ℝ) ^ 100)⁻¹ := by
      have e1 : (D.N : ℝ) ^ (100 : ℝ) = (D.N : ℝ) ^ (100 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (D.N : ℝ) 100
      rw [← e1, ← Real.rpow_neg hNpos.le, Real.rpow_def_of_pos hNpos]
      congr 1
      ring
    rw [hexp]
    have hpos100 : (0 : ℝ) < (D.N : ℝ) ^ 100 := by positivity
    have h75 : (777600 : ℝ) ≤ (D.N : ℝ) ^ 75 := by
      calc (777600 : ℝ) ≤ 3 ^ 75 := by norm_num
        _ ≤ (D.N : ℝ) ^ 75 := pow_le_pow_left₀ (by norm_num) hN3 75
    have h20 : (0 : ℝ) ≤ (D.N : ℝ) ^ 20 := by positivity
    have h5 : (0 : ℝ) ≤ (D.N : ℝ) ^ 5 := by positivity
    have hprod : 2 * ((uRange D).card : ℝ) * (1 + (D.Cand.card : ℝ)) ≤
        7776 * (D.N : ℝ) ^ 25 := by
      have h := mul_le_mul hcard hc1 (by positivity) (by positivity)
      have e : 1296 * (D.N : ℝ) ^ 20 * (3 * (D.N : ℝ) ^ 5) = 3888 * (D.N : ℝ) ^ 25 := by ring
      linarith
    calc 2 * ((uRange D).card : ℝ) * ((1 + (D.Cand.card : ℝ)) * ((D.N : ℝ) ^ 100)⁻¹)
        = 2 * ((uRange D).card : ℝ) * (1 + (D.Cand.card : ℝ)) * ((D.N : ℝ) ^ 100)⁻¹ := by ring
      _ ≤ 7776 * (D.N : ℝ) ^ 25 * ((D.N : ℝ) ^ 100)⁻¹ :=
          mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hpos100.le)
      _ ≤ 1 / 100 := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ hpos100 (by norm_num)]
          have e : (D.N : ℝ) ^ 100 = (D.N : ℝ) ^ 25 * (D.N : ℝ) ^ 75 := by ring
          have h25 : (0 : ℝ) ≤ (D.N : ℝ) ^ 25 := by positivity
          have h := mul_le_mul_of_nonneg_left h75 h25
          rw [e]
          linarith

/-- Lemma T for a family of pairs of candidates with the means `μ₀ ≤ Λ·X₀·log N`,
`μ₁ ≤ Λ·X₁·log N`: except with probability `(1 + |Ω|)·N^{-100}`, at most
`2m·(Γ·X₀·log N)·(Γ·X₁·log N)` members are kept. -/
theorem c7a_family {J : Type} [DecidableEq J] (D : StageData) (C₁ : ℝ) (hC : 0 < C₁)
    (Fc : c7a_Facts D C₁) (S : Finset J) (F : J → Finset (ℤ × ℤ)) (m : ℕ) (X₀ X₁ : ℝ)
    (hX₀ : 1 ≤ X₀) (hX₁ : 1 ≤ X₁)
    (hsub : ∀ j ∈ S, F j ⊆ D.Cand) (hcard : ∀ j ∈ S, (F j).card = 2)
    (hmult : ∀ X : Finset (ℤ × ℤ), (S.filter (fun j => F j = X)).card ≤ m)
    (h0 : (S.card : ℝ) * ((D.keepProb paperThin.θ : ℝ≥0) : ℝ) ^ 2 ≤
      c7a_Lam C₁ * X₀ * Real.log D.N)
    (h1 : ∀ e ∈ D.Cand,
      ((S.filter (fun j => e ∈ F j)).card : ℝ) * ((D.keepProb paperThin.θ : ℝ≥0) : ℝ) ≤
        c7a_Lam C₁ * X₁ * Real.log D.N) :
    (((D.thinLaw paperThin.θ).probability (fun ω =>
        (m : ℝ) * 2 * (c7a_Gam C₁ * X₀ * Real.log D.N * (c7a_Gam C₁ * X₁ * Real.log D.N)) <
          ((S.filter (fun j => F j ⊆ D.kept ω)).card : ℝ)) : ℝ≥0) : ℝ) ≤
      (1 + (D.Cand.card : ℝ)) * Real.exp (-(100 * Real.log D.N)) := by
  have hlog := Fc.hlog
  have hl0 : 0 ≤ Real.log D.N := by linarith
  have hΛ := (c7a_Lam_pos hC).le
  have h := c7a_lemT D paperThin.θ S F m _ _ (100 * Real.log D.N) hsub hcard hmult h0 h1
    (by linarith)
  refine le_trans ?_ h
  apply NNReal.coe_le_coe.mpr
  apply (D.thinLaw paperThin.θ).probability_mono
  intro ω hω
  refine lt_of_le_of_lt ?_ hω
  have m0 := c7a_max_le (c7a_Lam C₁) X₀ (Real.log D.N) _ hΛ hX₀ hl0 (le_refl _)
  have m1 := c7a_max_le (c7a_Lam C₁) X₁ (Real.log D.N) _ hΛ hX₁ hl0 (le_refl _)
  have p0 : 0 ≤ max (Real.exp 2 * (c7a_Lam C₁ * X₀ * Real.log D.N)) (100 * Real.log D.N) :=
    le_trans (by positivity) (le_max_right _ _)
  have p1 : 0 ≤ max (Real.exp 2 * (c7a_Lam C₁ * X₁ * Real.log D.N)) (100 * Real.log D.N) :=
    le_trans (by positivity) (le_max_right _ _)
  have hG : 0 ≤ c7a_Gam C₁ * X₀ * Real.log D.N := le_trans p0 m0
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul m0 m1 p1 hG

/-- `K·N·D₀³·(log N)² ≤ N^(1 + 15θ/2)` for large `N`. -/
theorem c7a_asym (K : ℝ) : ∃ N₀ : ℕ, ∀ D : StageData, N₀ ≤ D.N →
    K * ((D.N : ℝ) * D.D0 paperThin.θ ^ 3 * Real.log D.N ^ 2) ≤
      (D.N : ℝ) ^ (1 + 15 / 2 * paperThin.θ) := by
  obtain ⟨N₂, hN₂⟩ := asymPowLog K 1 (1 + 3 * paperThin.θ) (1 + 15 / 2 * paperThin.θ) 2 0 one_pos
    (by norm_num [paperThin])
  refine ⟨max N₂ 1, fun D hD => ?_⟩
  have h := hN₂ D.N ((le_max_left _ _).trans hD)
  have h1 : 1 ≤ D.N := (le_max_right _ _).trans hD
  have hNpos : (0 : ℝ) < (D.N : ℝ) := by exact_mod_cast h1
  have e1 : (D.N : ℝ) ^ (1 + 3 * paperThin.θ) = (D.N : ℝ) * D.D0 paperThin.θ ^ 3 := by
    unfold StageData.D0
    rw [Real.rpow_add hNpos, Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    congr 2
    push_cast
    ring
  have e2 : Real.log D.N ^ (2 : ℝ) = Real.log D.N ^ 2 := by
    exact_mod_cast Real.rpow_natCast (Real.log D.N) 2
  rw [e1, e2] at h
  simp only [Real.rpow_zero, mul_one, one_mul] at h
  linarith

/- ## 3. Kept decorated solutions -/

theorem c7a_slot_mem {A : Finset ℤ} {Ω Ω' : Finset (ℤ × ℤ)} {t : Slot} (ht : t ∈ slots A Ω)
    (hc : slotCand t ⊆ Ω') : t ∈ slots A Ω' := by
  cases t with
  | inl a => exact mem_slots_inl.mpr (mem_slots_inl.mp ht)
  | inr x => exact mem_slots_inr.mpr (by simpa using hc)

/-- The decorated solutions over `Ω' ⊆ Ω` are the decorated solutions over `Ω` whose candidates
are in `Ω'`. -/
theorem c7a_mem_decSols_kept {A : Finset ℤ} {L : ℤ} {Ω Ω' : Finset (ℤ × ℤ)} (h : Ω' ⊆ Ω) {u : ℤ}
    {s : Dec} : s ∈ decSols A L Ω' u ↔ s ∈ decSols A L Ω u ∧ s.cands ⊆ Ω' := by
  constructor
  · intro hs
    exact ⟨decSols_mono h u hs, cands_subset hs⟩
  · rintro ⟨hs, hc⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_decSols.mp hs
    obtain ⟨k1, k2, k3, k4⟩ := s.slotCand_subset_cands
    exact mem_decSols.mpr ⟨c7a_slot_mem h1 (k1.trans hc), c7a_slot_mem h2 (k2.trans hc),
      c7a_slot_mem h3 (k3.trans hc), c7a_slot_mem h4 (k4.trans hc), h5⟩

/-- A general count: if every member of `S` has the property `P e` for some `e ∈ Ω`, and at most
`B` members have the property `P e`, then `|S| ≤ |Ω|·B`. -/
theorem c7a_card_le_sum {α β : Type} [DecidableEq α] (S : Finset α) (Ω : Finset β)
    (P : β → α → Prop) [∀ b, DecidablePred (P b)] (B : ℝ)
    (hex : ∀ s ∈ S, ∃ e ∈ Ω, P e s) (hB : ∀ e ∈ Ω, ((S.filter (P e)).card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ Ω.card * B := by
  have hsub : S ⊆ Ω.biUnion (fun e => S.filter (P e)) := by
    intro s hs
    obtain ⟨e, he, hp⟩ := hex s hs
    exact mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨hs, hp⟩⟩
  have h1 : (S.card : ℝ) ≤ ∑ e ∈ Ω, ((S.filter (P e)).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have h2 := Finset.sum_le_card_nsmul Ω (fun e => ((S.filter (P e)).card : ℝ)) B hB
  rw [nsmul_eq_mul] at h2
  exact h1.trans h2

/- ## 4. Elimination of the base point of a candidate with one coordinate -/

/-- The key of a slot relative to the candidate `e`: an old point; or the point index of `e`; or
the class and the point index of another candidate (its base point is forgotten). -/
def c7a_key (e : ℤ × ℤ) : Slot → ℤ ⊕ (Bool ⊕ (ℤ × Bool))
  | Sum.inl a => Sum.inl a
  | Sum.inr x => if x.1 = e then Sum.inr (Sum.inl x.2) else Sum.inr (Sum.inr (x.1.1, x.2))

/-- `1` for a new slot of a candidate other than `e`. -/
def c7a_other (e : ℤ × ℤ) : Slot → ℕ
  | Sum.inl _ => 0
  | Sum.inr x => if x.1 = e then 0 else 1

/-- `1` for a new slot of the candidate `e`. -/
def c7a_isE (e : ℤ × ℤ) : Slot → ℕ
  | Sum.inl _ => 0
  | Sum.inr x => if x.1 = e then 1 else 0

/-- The keys of the four places. -/
def c7a_Key (e : ℤ × ℤ) (s : Dec) :
    (ℤ ⊕ (Bool ⊕ (ℤ × Bool))) × (ℤ ⊕ (Bool ⊕ (ℤ × Bool))) × (ℤ ⊕ (Bool ⊕ (ℤ × Bool))) ×
      (ℤ ⊕ (Bool ⊕ (ℤ × Bool))) :=
  (c7a_key e s.1, c7a_key e s.2.1, c7a_key e s.2.2.1, c7a_key e s.2.2.2)

/-- The number of places with a candidate other than `e`. -/
def c7a_nOther (e : ℤ × ℤ) (s : Dec) : ℕ :=
  c7a_other e s.1 + c7a_other e s.2.1 + c7a_other e s.2.2.1 + c7a_other e s.2.2.2

theorem c7a_old_other_isE (e : ℤ × ℤ) (x : Slot) : slotOld x + c7a_other e x + c7a_isE e x = 1 := by
  rcases x with a | x
  · simp [c7a_other, c7a_isE]
  · by_cases h : x.1 = e <;> simp [c7a_other, c7a_isE, h]

theorem c7a_key_eq_of_other {e : ℤ × ℤ} {x y : Slot} (h : c7a_key e x = c7a_key e y)
    (ho : c7a_other e x = 0) : x = y := by
  rcases x with a | ⟨c, ε⟩ <;> rcases y with b | ⟨c', ε'⟩
  · simpa [c7a_key] using h
  · by_cases h2 : c' = e <;> simp [c7a_key, h2] at h
  · by_cases h1 : c = e <;> simp [c7a_key, h1] at h
  · by_cases h1 : c = e
    · by_cases h2 : c' = e
      · simp [c7a_key, h1, h2] at h
        rw [h1, h2, h]
      · simp [c7a_key, h1, h2] at h
    · simp [c7a_other, h1] at ho

theorem c7a_key_eq_of_val {e : ℤ × ℤ} {L : ℤ} {x y : Slot} (h : c7a_key e x = c7a_key e y)
    (hv : slotVal L x = slotVal L y) : x = y := by
  rcases x with a | ⟨c, ε⟩ <;> rcases y with b | ⟨c', ε'⟩
  · simpa [c7a_key] using h
  · by_cases h2 : c' = e <;> simp [c7a_key, h2] at h
  · by_cases h1 : c = e <;> simp [c7a_key, h1] at h
  · by_cases h1 : c = e
    · by_cases h2 : c' = e
      · simp [c7a_key, h1, h2] at h
        rw [h1, h2, h]
      · simp [c7a_key, h1, h2] at h
    · by_cases h2 : c' = e
      · simp [c7a_key, h1, h2] at h
      · simp [c7a_key, h1, h2] at h
        obtain ⟨hd, hε⟩ := h
        obtain ⟨d, z⟩ := c
        obtain ⟨d', z'⟩ := c'
        dsimp only at hd
        subst hd hε
        simp only [slotVal_inr] at hv
        have hz : z = z' := by linarith
        rw [hz]

theorem c7a_other_le_one (e : ℤ × ℤ) (x : Slot) : c7a_other e x ≤ 1 := by
  have := c7a_old_other_isE e x
  omega

/-- **Elimination.**  Two quadruples of slots with the same keys relative to `e`, with at most
one place of a candidate other than `e`, and with the same value of the equation, are equal. -/
theorem c7a_Key_inj {e : ℤ × ℤ} {L u : ℤ} {s t : Dec} (hK : c7a_Key e s = c7a_Key e t)
    (ho : c7a_nOther e s ≤ 1)
    (hs : slotVal L s.1 - slotVal L s.2.1 - slotVal L s.2.2.1 + slotVal L s.2.2.2 = u)
    (ht : slotVal L t.1 - slotVal L t.2.1 - slotVal L t.2.2.1 + slotVal L t.2.2.2 = u) :
    s = t := by
  obtain ⟨s1, s2, s3, s4⟩ := s
  obtain ⟨t1, t2, t3, t4⟩ := t
  simp only [c7a_Key, Prod.mk.injEq] at hK
  obtain ⟨k1, k2, k3, k4⟩ := hK
  simp only [c7a_nOther] at ho
  dsimp only at hs ht
  have b1 := c7a_other_le_one e s1
  have b2 := c7a_other_le_one e s2
  have b3 := c7a_other_le_one e s3
  have b4 := c7a_other_le_one e s4
  by_cases o1 : c7a_other e s1 = 0
  · have e1 := c7a_key_eq_of_other k1 o1
    by_cases o2 : c7a_other e s2 = 0
    · have e2 := c7a_key_eq_of_other k2 o2
      by_cases o3 : c7a_other e s3 = 0
      · have e3 := c7a_key_eq_of_other k3 o3
        subst e1 e2 e3
        have e4 := c7a_key_eq_of_val (L := L) k4 (by omega)
        rw [e4]
      · have e4 := c7a_key_eq_of_other k4 (by omega)
        subst e1 e2 e4
        have e3 := c7a_key_eq_of_val (L := L) k3 (by omega)
        rw [e3]
    · have e3 := c7a_key_eq_of_other k3 (by omega)
      have e4 := c7a_key_eq_of_other k4 (by omega)
      subst e1 e3 e4
      have e2 := c7a_key_eq_of_val (L := L) k2 (by omega)
      rw [e2]
  · have e2 := c7a_key_eq_of_other k2 (by omega)
    have e3 := c7a_key_eq_of_other k3 (by omega)
    have e4 := c7a_key_eq_of_other k4 (by omega)
    subst e2 e3 e4
    have e1 := c7a_key_eq_of_val (L := L) k1 (by omega)
    rw [e1]

/- ## 5. The count of the keys -/

/-- The weight of a key: `1/a₀` for an old point, `1/2` for a point of `e`, `1/n₀` for a class
and a point index. -/
noncomputable def c7a_w (a₀ n₀ : ℝ) : ℤ ⊕ (Bool ⊕ (ℤ × Bool)) → ℝ
  | Sum.inl _ => 1 / a₀
  | Sum.inr (Sum.inl _) => 1 / 2
  | Sum.inr (Sum.inr _) => 1 / n₀

/-- The set of the possible keys. -/
def c7a_O (A I : Finset ℤ) : Finset (ℤ ⊕ (Bool ⊕ (ℤ × Bool))) :=
  A.disjSum ((Finset.univ : Finset Bool).disjSum (I ×ˢ (Finset.univ : Finset Bool)))

theorem c7a_w_nonneg {a₀ n₀ : ℝ} (ha : 0 < a₀) (hn : 0 < n₀) (h : ℤ ⊕ (Bool ⊕ (ℤ × Bool))) :
    0 ≤ c7a_w a₀ n₀ h := by
  rcases h with a | b | c <;> simp only [c7a_w] <;> positivity

theorem c7a_w_key (a₀ n₀ : ℝ) (e : ℤ × ℤ) (x : Slot) :
    c7a_w a₀ n₀ (c7a_key e x) =
      (1 / a₀) ^ slotOld x * ((1 / n₀) ^ c7a_other e x * (1 / 2) ^ c7a_isE e x) := by
  rcases x with a | x
  · simp [c7a_key, c7a_w, c7a_other, c7a_isE]
  · by_cases h : x.1 = e <;> simp [c7a_key, c7a_w, c7a_other, c7a_isE, h]

theorem c7a_w_sum (A I : Finset ℤ) (a₀ n₀ : ℝ) (ha : 0 < a₀) (hn : 0 < n₀)
    (hA : (A.card : ℝ) ≤ a₀) (hI : 2 * (I.card : ℝ) ≤ n₀) :
    ∑ h ∈ c7a_O A I, c7a_w a₀ n₀ h ≤ 3 := by
  unfold c7a_O
  rw [Finset.sum_disjSum, Finset.sum_disjSum]
  simp only [c7a_w, Finset.sum_const, nsmul_eq_mul, card_product, card_univ, Fintype.card_bool]
  have h1 : (A.card : ℝ) * (1 / a₀) ≤ 1 := by
    rw [mul_one_div, div_le_one ha]
    exact hA
  have h2 : ((I.card * 2 : ℕ) : ℝ) * (1 / n₀) ≤ 1 := by
    rw [mul_one_div, div_le_one hn]
    push_cast
    linarith
  have h3 : ((2 : ℕ) : ℝ) * (1 / 2) = 1 := by norm_num
  linarith

theorem c7a_key_mem {A I : Finset ℤ} {Ω : Finset (ℤ × ℤ)} (hΩ : ∀ c ∈ Ω, c.1 ∈ I) (e : ℤ × ℤ)
    {x : Slot} (hx : x ∈ slots A Ω) : c7a_key e x ∈ c7a_O A I := by
  rcases x with a | x
  · have := mem_slots_inl.mp hx
    simp [c7a_key, c7a_O, this]
  · have := hΩ _ (mem_slots_inr.mp hx)
    by_cases h : x.1 = e <;> simp [c7a_key, c7a_O, h, this]

/-- A count with weights: if every member of `Q ⊆ O⁴` has a product of weights of at least `ω`,
then `|Q|·ω ≤ (Σ_O w)⁴`. -/
theorem c7a_weight_count {H : Type} [DecidableEq H] (O : Finset H) (w : H → ℝ)
    (hw : ∀ h, 0 ≤ w h) (Q : Finset (H × H × H × H)) (hQ : Q ⊆ O ×ˢ O ×ˢ O ×ˢ O) (ω : ℝ)
    (hω : ∀ q ∈ Q, ω ≤ w q.1 * w q.2.1 * w q.2.2.1 * w q.2.2.2) :
    (Q.card : ℝ) * ω ≤ (∑ h ∈ O, w h) ^ 4 := by
  have e : ∑ q ∈ O ×ˢ O ×ˢ O ×ˢ O, w q.1 * w q.2.1 * w q.2.2.1 * w q.2.2.2 =
      (∑ h ∈ O, w h) ^ 4 := by
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [← e]
  calc (Q.card : ℝ) * ω = ∑ _q ∈ Q, ω := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ Q, w q.1 * w q.2.1 * w q.2.2.1 * w q.2.2.2 := Finset.sum_le_sum hω
    _ ≤ ∑ q ∈ O ×ˢ O ×ˢ O ×ˢ O, w q.1 * w q.2.1 * w q.2.2.1 * w q.2.2.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hQ (fun q _ _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _)) (hw _))

/-- **The count through a candidate.**  A set of decorated solutions with `o` old coordinates and
exactly one place of a candidate other than `e` has at most `81·a₀^o·n₀·2^(3-o)` elements, if
`|A| ≤ a₀` and `2n ≤ n₀`. -/
theorem c7a_count_key {A I : Finset ℤ} {L u : ℤ} {Ω : Finset (ℤ × ℤ)} (hΩ : ∀ c ∈ Ω, c.1 ∈ I)
    (e : ℤ × ℤ) (a₀ n₀ : ℝ) (ha : 0 < a₀) (hn : 0 < n₀) (hA : (A.card : ℝ) ≤ a₀)
    (hI : 2 * (I.card : ℝ) ≤ n₀) (o : ℕ) (ho : o ≤ 3) (S : Finset Dec)
    (hS : ∀ s ∈ S, s ∈ decSols A L Ω u ∧ s.nOld = o ∧ c7a_nOther e s = 1) :
    (S.card : ℝ) ≤ 81 * (a₀ ^ o * n₀ * 2 ^ (3 - o)) := by
  classical
  have hinj : Set.InjOn (c7a_Key e) (S : Set Dec) := by
    intro s hs t ht hK
    obtain ⟨hs1, -, hs3⟩ := hS s (mem_coe.mp hs)
    obtain ⟨ht1, -, -⟩ := hS t (mem_coe.mp ht)
    exact c7a_Key_inj hK (le_of_eq hs3) (mem_decSols.mp hs1).2.2.2.2.2.2.2
      (mem_decSols.mp ht1).2.2.2.2.2.2.2
  have hcard : ((S.image (c7a_Key e)).card : ℝ) = (S.card : ℝ) := by
    rw [card_image_of_injOn hinj]
  have hM : 0 < a₀ ^ o * n₀ * 2 ^ (3 - o) := by positivity
  have hsum := c7a_w_sum A I a₀ n₀ ha hn hA hI
  have hsum0 : 0 ≤ ∑ h ∈ c7a_O A I, c7a_w a₀ n₀ h :=
    Finset.sum_nonneg (fun h _ => c7a_w_nonneg ha hn h)
  have h := c7a_weight_count (c7a_O A I) (c7a_w a₀ n₀) (c7a_w_nonneg ha hn)
    (S.image (c7a_Key e)) ?_ (1 / (a₀ ^ o * n₀ * 2 ^ (3 - o))) ?_
  · rw [hcard] at h
    have h4 : (∑ h ∈ c7a_O A I, c7a_w a₀ n₀ h) ^ 4 ≤ 81 := by
      calc (∑ h ∈ c7a_O A I, c7a_w a₀ n₀ h) ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ hsum0 hsum 4
        _ = 81 := by norm_num
    have h5 : (S.card : ℝ) / (a₀ ^ o * n₀ * 2 ^ (3 - o)) ≤ 81 := by
      rw [← mul_one_div]
      exact h.trans h4
    exact (div_le_iff₀ hM).mp h5
  · intro q hq
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hq
    obtain ⟨m1, m2, m3, m4, -⟩ := mem_decSols.mp (hS s hs).1
    simp only [c7a_Key, mem_product]
    exact ⟨c7a_key_mem hΩ e m1, c7a_key_mem hΩ e m2, c7a_key_mem hΩ e m3, c7a_key_mem hΩ e m4⟩
  · intro q hq
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hq
    obtain ⟨-, hold, hoth⟩ := hS s hs
    obtain ⟨s1, s2, s3, s4⟩ := s
    simp only [c7a_Key, c7a_w_key]
    simp only [Dec.nOld] at hold
    simp only [c7a_nOther] at hoth
    have i1 := c7a_old_other_isE e s1
    have i2 := c7a_old_other_isE e s2
    have i3 := c7a_old_other_isE e s3
    have i4 := c7a_old_other_isE e s4
    have hE : c7a_isE e s1 + c7a_isE e s2 + c7a_isE e s3 + c7a_isE e s4 = 3 - o := by omega
    have e1 : (1 / a₀) ^ slotOld s1 * ((1 / n₀) ^ c7a_other e s1 * (1 / 2) ^ c7a_isE e s1) *
        ((1 / a₀) ^ slotOld s2 * ((1 / n₀) ^ c7a_other e s2 * (1 / 2) ^ c7a_isE e s2)) *
        ((1 / a₀) ^ slotOld s3 * ((1 / n₀) ^ c7a_other e s3 * (1 / 2) ^ c7a_isE e s3)) *
        ((1 / a₀) ^ slotOld s4 * ((1 / n₀) ^ c7a_other e s4 * (1 / 2) ^ c7a_isE e s4)) =
        (1 / a₀) ^ (slotOld s1 + slotOld s2 + slotOld s3 + slotOld s4) *
        ((1 / n₀) ^ (c7a_other e s1 + c7a_other e s2 + c7a_other e s3 + c7a_other e s4) *
          (1 / 2) ^ (c7a_isE e s1 + c7a_isE e s2 + c7a_isE e s3 + c7a_isE e s4)) := by
      simp only [pow_add]
      ring
    rw [e1, hold, hoth, hE]
    apply le_of_eq
    simp only [one_div, inv_pow, pow_one, mul_inv]
    ring

/- ## 6. The count with the injective code -/

/-- A slot of the candidate `e` (label `true`) or `c` (label `false`). -/
def c7a_lab (e c : ℤ × ℤ) (q : Bool × Bool) : (ℤ × ℤ) × Bool := (if q.1 then e else c, q.2)

/-- A code from two candidates, the labels and point indices of the four places and the order
bit. -/
def c7a_decode (e c : ℤ × ℤ)
    (π : (Option (Bool × Bool) × Option (Bool × Bool) × Option (Bool × Bool) ×
      Option (Bool × Bool)) × Bool) :
    (Option ((ℤ × ℤ) × Bool) × Option ((ℤ × ℤ) × Bool) × Option ((ℤ × ℤ) × Bool) ×
      Option ((ℤ × ℤ) × Bool)) × Bool :=
  ((π.1.1.map (c7a_lab e c), π.1.2.1.map (c7a_lab e c), π.1.2.2.1.map (c7a_lab e c),
    π.1.2.2.2.map (c7a_lab e c)), π.2)

theorem c7a_slotNew_lab {t : Slot} {e c : ℤ × ℤ} (h : slotCand t ⊆ {e, c}) :
    ∃ π : Option (Bool × Bool), slotNew t = π.map (c7a_lab e c) := by
  cases t with
  | inl a => exact ⟨none, rfl⟩
  | inr x =>
    obtain ⟨c', ε⟩ := x
    have hc : c' = e ∨ c' = c := by simpa using h
    rcases hc with hc | hc
    · exact ⟨some (true, ε), by simp [slotNew, c7a_lab, hc]⟩
    · exact ⟨some (false, ε), by simp [slotNew, c7a_lab, hc]⟩

/-- **The count with the code**: at most `1250·|Ω₂|` decorated solutions (at most two old
coordinates, no cancellation) have their candidates in `{e, c}` for some `c ∈ Ω₂`. -/
theorem c7a_code_count {A : Finset ℤ} (hA : IsSidon A) {L : ℤ} {Ω : Finset (ℤ × ℤ)} {u : ℤ}
    (S : Finset Dec) (hS : ∀ s ∈ S, s ∈ decSols A L Ω u ∧ s.nOld ≤ 2 ∧ ¬ s.cancel)
    (e : ℤ × ℤ) (Ω₂ : Finset (ℤ × ℤ)) :
    (S.filter (fun s => ∃ c ∈ Ω₂, s.cands ⊆ {e, c})).card ≤ Ω₂.card * 1250 := by
  classical
  have hinj : Set.InjOn code ((S.filter (fun s => ∃ c ∈ Ω₂, s.cands ⊆ {e, c}) : Finset Dec) :
      Set Dec) := by
    intro s hs t ht h
    obtain ⟨hs1, hold, hnc⟩ := hS s (mem_filter.mp (mem_coe.mp hs)).1
    exact code_inj hA hs1 (hS t (mem_filter.mp (mem_coe.mp ht)).1).1 hold hnc h
  have h := card_le_of_code _ Ω₂ code (fun c π => c7a_decode e c π) hinj (by
    intro s hs
    obtain ⟨c, hc, hsub⟩ := (mem_filter.mp hs).2
    obtain ⟨k1, k2, k3, k4⟩ := s.slotCand_subset_cands
    obtain ⟨π1, h1⟩ := c7a_slotNew_lab (k1.trans hsub)
    obtain ⟨π2, h2⟩ := c7a_slotNew_lab (k2.trans hsub)
    obtain ⟨π3, h3⟩ := c7a_slotNew_lab (k3.trans hsub)
    obtain ⟨π4, h4⟩ := c7a_slotNew_lab (k4.trans hsub)
    refine ⟨c, hc, ((π1, π2, π3, π4), orderBit s), ?_⟩
    simp only [code, c7a_decode, h1, h2, h3, h4])
  have h1250 : Fintype.card ((Option (Bool × Bool) × Option (Bool × Bool) ×
      Option (Bool × Bool) × Option (Bool × Bool)) × Bool) = 1250 := by
    simp [Fintype.card_prod, Fintype.card_option]
  rw [h1250] at h
  exact h

/-- The multiplicity of a pair of candidates is at most `1250`. -/
theorem c7a_mult {A : Finset ℤ} (hA : IsSidon A) {L : ℤ} {Ω : Finset (ℤ × ℤ)} {u : ℤ}
    (S : Finset Dec) (hS : ∀ s ∈ S, s ∈ decSols A L Ω u ∧ s.nOld ≤ 2 ∧ ¬ s.cancel)
    (hS2 : ∀ s ∈ S, s.cands.card = 2) (X : Finset (ℤ × ℤ)) :
    (S.filter (fun s => s.cands = X)).card ≤ 1250 := by
  by_cases hX : X.card = 2
  · obtain ⟨a, b, -, rfl⟩ := card_eq_two.mp hX
    have h := c7a_code_count hA S hS a {b}
    rw [card_singleton, one_mul] at h
    refine le_trans (card_le_card ?_) h
    intro s hs
    obtain ⟨h1, h2⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨h1, b, mem_singleton_self b, le_of_eq h2⟩
  · have h0 : S.filter (fun s => s.cands = X) = ∅ := by
      rw [filter_eq_empty_iff]
      intro s hs hsX
      exact hX (hsX ▸ hS2 s hs)
    rw [h0, card_empty]
    norm_num

/-- At most `1250·|Ω|` decorated solutions have the candidate `e`. -/
theorem c7a_deg {A : Finset ℤ} (hA : IsSidon A) {L : ℤ} {Ω : Finset (ℤ × ℤ)} {u : ℤ}
    (S : Finset Dec) (hS : ∀ s ∈ S, s ∈ decSols A L Ω u ∧ s.nOld ≤ 2 ∧ ¬ s.cancel)
    (hS2 : ∀ s ∈ S, s.cands.card = 2) (e : ℤ × ℤ) :
    (S.filter (fun s => e ∈ s.cands)).card ≤ Ω.card * 1250 := by
  refine le_trans (card_le_card ?_) (c7a_code_count hA S hS e Ω)
  intro s hs
  obtain ⟨h1, h2⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨h1, ?_⟩
  obtain ⟨a, b, -, hab⟩ := card_eq_two.mp (hS2 s h1)
  have hsub := cands_subset (hS s h1).1
  rw [hab] at h2 hsub ⊢
  rcases mem_insert.mp h2 with rfl | h3
  · exact ⟨b, hsub (by simp), le_refl _⟩
  · rw [mem_singleton] at h3
    subst h3
    exact ⟨a, hsub (by simp), by rw [Finset.pair_comm]⟩

/- ## 7. The means of the families -/

/-- The mean `μ₀`: a family with at most `|Ω|·k·N²·Y` members, `k ≤ 2900`. -/
theorem c7a_mu0 {D : StageData} {C₁ : ℝ} (hC : 0 < C₁) (Fc : c7a_Facts D C₁) (x y Y k : ℝ)
    (hx : x ≤ D.Cand.card * y) (hy : y ≤ k * (D.N : ℝ) ^ 2 * Y) (hk0 : 0 ≤ k) (hk : k ≤ 2900)
    (hY : 0 ≤ Y) :
    x * ((D.keepProb paperThin.θ : ℝ≥0) : ℝ) ^ 2 ≤
      c7a_Lam C₁ * (Y * D.D0 paperThin.θ ^ 2) * Real.log D.N := by
  have hW := Fc.hW
  have hN0 : (0 : ℝ) ≤ (D.N : ℝ) := by linarith [Fc.hN]
  have hD0 : 0 ≤ D.D0 paperThin.θ := by linarith [Fc.hD0]
  have hl0 : 0 ≤ Real.log D.N := by linarith [Fc.hlog]
  have hn0 : (0 : ℝ) ≤ (D.n : ℝ) := Nat.cast_nonneg _
  have hr : 0 ≤ 1.02 / C₁ := div_nonneg (by norm_num) hC.le
  rw [Fc.hp]
  have s0 : x ≤ (D.n : ℝ) * (D.W : ℝ) * (k * (D.N : ℝ) ^ 2 * Y) := by
    refine hx.trans ?_
    rw [Fc.hcand]
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  have s1 : x * (D.D0 paperThin.θ / (D.W : ℝ)) ^ 2 ≤
      (D.n : ℝ) * (D.W : ℝ) * (k * (D.N : ℝ) ^ 2 * Y) * (D.D0 paperThin.θ / (D.W : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_right s0 (by positivity)
  have e1 : (D.n : ℝ) * (D.W : ℝ) * (k * (D.N : ℝ) ^ 2 * Y) * (D.D0 paperThin.θ / (D.W : ℝ)) ^ 2 =
      (D.n : ℝ) * (k * (D.N : ℝ) ^ 2 * Y * D.D0 paperThin.θ ^ 2) / (D.W : ℝ) := by
    field_simp
  have s2 : (D.n : ℝ) * (k * (D.N : ℝ) ^ 2 * Y * D.D0 paperThin.θ ^ 2) / (D.W : ℝ) ≤
      2 * (D.N : ℝ) * (k * (D.N : ℝ) ^ 2 * Y * D.D0 paperThin.θ ^ 2) / (D.W : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right Fc.hn (by positivity)) hW.le
  have e2 : 2 * (D.N : ℝ) * (k * (D.N : ℝ) ^ 2 * Y * D.D0 paperThin.θ ^ 2) / (D.W : ℝ) =
      2 * k * (Y * D.D0 paperThin.θ ^ 2) * ((D.N : ℝ) ^ 3 / (D.W : ℝ)) := by ring
  have s3 : 2 * k * (Y * D.D0 paperThin.θ ^ 2) * ((D.N : ℝ) ^ 3 / (D.W : ℝ)) ≤
      2 * k * (Y * D.D0 paperThin.θ ^ 2) * (1.02 * Real.log D.N / C₁) :=
    mul_le_mul_of_nonneg_left Fc.heta (by positivity)
  have e3 : c7a_Lam C₁ * (Y * D.D0 paperThin.θ ^ 2) * Real.log D.N -
      2 * k * (Y * D.D0 paperThin.θ ^ 2) * (1.02 * Real.log D.N / C₁) =
      (Y * D.D0 paperThin.θ ^ 2 * Real.log D.N) * (1.02 / C₁) * (6000 - 2 * k) +
        6000 * (Y * D.D0 paperThin.θ ^ 2 * Real.log D.N) := by
    unfold c7a_Lam
    ring
  have q0 : 0 ≤ Y * D.D0 paperThin.θ ^ 2 * Real.log D.N := by positivity
  have q1 : 0 ≤ (Y * D.D0 paperThin.θ ^ 2 * Real.log D.N) * (1.02 / C₁) * (6000 - 2 * k) :=
    mul_nonneg (mul_nonneg q0 hr) (by linarith)
  linarith

/-- The mean `μ₁`: at most `k·N³` members through a candidate, `k ≤ 5800`. -/
theorem c7a_mu1 {D : StageData} {C₁ : ℝ} (hC : 0 < C₁) (Fc : c7a_Facts D C₁) (x k : ℝ)
    (hx : x ≤ k * (D.N : ℝ) ^ 3) (hk0 : 0 ≤ k) (hk : k ≤ 5800) :
    x * ((D.keepProb paperThin.θ : ℝ≥0) : ℝ) ≤
      c7a_Lam C₁ * D.D0 paperThin.θ * Real.log D.N := by
  have hW := Fc.hW
  have hD0 : 0 ≤ D.D0 paperThin.θ := by linarith [Fc.hD0]
  have hl0 : 0 ≤ Real.log D.N := by linarith [Fc.hlog]
  have hr : 0 ≤ 1.02 / C₁ := div_nonneg (by norm_num) hC.le
  rw [Fc.hp]
  have s1 : x * (D.D0 paperThin.θ / (D.W : ℝ)) ≤
      k * (D.N : ℝ) ^ 3 * (D.D0 paperThin.θ / (D.W : ℝ)) :=
    mul_le_mul_of_nonneg_right hx (by positivity)
  have e1 : k * (D.N : ℝ) ^ 3 * (D.D0 paperThin.θ / (D.W : ℝ)) =
      k * D.D0 paperThin.θ * ((D.N : ℝ) ^ 3 / (D.W : ℝ)) := by ring
  have s2 : k * D.D0 paperThin.θ * ((D.N : ℝ) ^ 3 / (D.W : ℝ)) ≤
      k * D.D0 paperThin.θ * (1.02 * Real.log D.N / C₁) :=
    mul_le_mul_of_nonneg_left Fc.heta (by positivity)
  have e3 : c7a_Lam C₁ * D.D0 paperThin.θ * Real.log D.N -
      k * D.D0 paperThin.θ * (1.02 * Real.log D.N / C₁) =
      (D.D0 paperThin.θ * Real.log D.N) * (1.02 / C₁) * (6000 - k) +
        6000 * (D.D0 paperThin.θ * Real.log D.N) := by
    unfold c7a_Lam
    ring
  have q0 : 0 ≤ D.D0 paperThin.θ * Real.log D.N := by positivity
  have q1 : 0 ≤ (D.D0 paperThin.θ * Real.log D.N) * (1.02 / C₁) * (6000 - k) :=
    mul_nonneg (mul_nonneg q0 hr) (by linarith)
  linarith

/-- The mean `μ₁`: at most `1250·|Ω|` members through a candidate. -/
theorem c7a_mu1' {D : StageData} {C₁ : ℝ} (hC : 0 < C₁) (Fc : c7a_Facts D C₁) (x : ℝ)
    (hx : x ≤ D.Cand.card * 1250) :
    x * ((D.keepProb paperThin.θ : ℝ≥0) : ℝ) ≤
      c7a_Lam C₁ * ((D.N : ℝ) * D.D0 paperThin.θ) * Real.log D.N := by
  have hW := Fc.hW
  have hN0 : (0 : ℝ) ≤ (D.N : ℝ) := by linarith [Fc.hN]
  have hD0 : 0 ≤ D.D0 paperThin.θ := by linarith [Fc.hD0]
  have hr : 0 ≤ 1.02 / C₁ := div_nonneg (by norm_num) hC.le
  rw [Fc.hp]
  rw [Fc.hcand] at hx
  have s1 : x * (D.D0 paperThin.θ / (D.W : ℝ)) ≤
      (D.n : ℝ) * (D.W : ℝ) * 1250 * (D.D0 paperThin.θ / (D.W : ℝ)) :=
    mul_le_mul_of_nonneg_right hx (by positivity)
  have e1 : (D.n : ℝ) * (D.W : ℝ) * 1250 * (D.D0 paperThin.θ / (D.W : ℝ)) =
      1250 * (D.n : ℝ) * D.D0 paperThin.θ := by
    field_simp
  have s2 : 1250 * (D.n : ℝ) * D.D0 paperThin.θ ≤ 2500 * ((D.N : ℝ) * D.D0 paperThin.θ) := by
    have := mul_le_mul_of_nonneg_right Fc.hn hD0
    linarith
  have q0 : 0 ≤ (D.N : ℝ) * D.D0 paperThin.θ := by positivity
  have s3 : (D.N : ℝ) * D.D0 paperThin.θ ≤ (D.N : ℝ) * D.D0 paperThin.θ * Real.log D.N :=
    le_mul_of_one_le_right q0 Fc.hlog
  have e3 : c7a_Lam C₁ * ((D.N : ℝ) * D.D0 paperThin.θ) * Real.log D.N =
      6000 * ((D.N : ℝ) * D.D0 paperThin.θ * Real.log D.N) * (1.02 / C₁) +
        6000 * ((D.N : ℝ) * D.D0 paperThin.θ * Real.log D.N) := by
    unfold c7a_Lam
    ring
  have q1 : 0 ≤ 6000 * ((D.N : ℝ) * D.D0 paperThin.θ * Real.log D.N) * (1.02 / C₁) :=
    mul_nonneg (by linarith) hr
  linarith

/- ## 8. The general step for a case with two candidates -/

/-- The count of a case over the kept candidates is the number of the decorated solutions of the
case over all candidates whose candidates are kept. -/
theorem c7a_caseCount_eq (D : StageData) {Ω' : Finset (ℤ × ℤ)} (h : Ω' ⊆ D.Cand) (u : ℤ)
    (i o : ℕ) :
    caseCount D Ω' u i o = (((decSols D.A D.L D.Cand u).filter
      (fun s => s.cands.card = i ∧ s.nOld = o)).filter (fun s => s.cands ⊆ Ω')).card := by
  unfold caseCount
  congr 1
  ext s
  simp only [mem_filter, c7a_mem_decSols_kept h]
  tauto

/-- **The general step.**  A case statement follows if, for `N ≥ N*(C₁)` and every `u`, there are
two events `B u false`, `B u true` of probability at most `(1 + |Ω|)·N^{-100}` such that outside
them (and on the event of Lemma 4(a)) the case has at most `K·N·D₀³·(log N)²` kept decorated
solutions. -/
theorem c7a_item (o : ℕ) (K : ℝ → ℝ)
    (h : ∀ C₁ : ℝ, 0 < C₁ → ∀ D : StageData, c7a_Facts D C₁ → IsSidon D.A →
      ∃ B : ℤ → Bool → ({c // c ∈ D.Cand} → Bool) → Prop,
        (∀ u b, (((D.thinLaw paperThin.θ).probability (B u b) : ℝ≥0) : ℝ) ≤
          (1 + (D.Cand.card : ℝ)) * Real.exp (-(100 * Real.log D.N))) ∧
        ∀ ω u, u ≠ 0 → D.ThinSizes paperThin (D.kept ω) → ¬ B u false ω → ¬ B u true ω →
          (caseCount D (D.kept ω) u 2 o : ℝ) ≤
            K C₁ * ((D.N : ℝ) * D.D0 paperThin.θ ^ 3 * Real.log D.N ^ 2)) :
    CaseItem paperThin (6 / 5) 2 o := by
  apply thinItem_of_bad_events
  intro C₁ hC
  obtain ⟨N₁, hN₁⟩ := c7a_facts C₁ hC
  obtain ⟨N₂, hN₂⟩ := c7a_asym (K C₁)
  refine ⟨max N₁ N₂, fun D hD _ => ?_⟩
  have Fc := hN₁ D (hD.mono (le_max_left _ _))
  have hfin := hN₂ D ((le_max_right _ _).trans hD.hN)
  obtain ⟨B, hB1, hB2⟩ := h C₁ hC D Fc hD.sidon
  have hNpos : (0 : ℝ) < (D.N : ℝ) := by linarith [Fc.hN]
  have hpow0 : 0 ≤ (D.N : ℝ) ^ (1 + 15 / 2 * paperThin.θ) := Real.rpow_nonneg hNpos.le _
  refine ⟨ℤ × Bool, uRange D ×ˢ (Finset.univ : Finset Bool), fun q ω => B q.1 q.2 ω, ?_, ?_⟩
  · intro ω hω
    unfold CaseEvent at hω
    push Not at hω
    obtain ⟨hsz, u, hu0, hu⟩ := hω
    have hmem : u ∈ uRange D := by
      by_contra hno
      have h0 := caseCount_eq_zero (D.kept_subset ω) hno 2 o
      rw [h0, Nat.cast_zero] at hu
      linarith
    by_contra hno
    push Not at hno
    have hf := hno (u, false) (mem_product.mpr ⟨hmem, mem_univ _⟩)
    have ht := hno (u, true) (mem_product.mpr ⟨hmem, mem_univ _⟩)
    have := hB2 ω u hu0 hsz hf ht
    linarith
  · have hterm : ∀ q ∈ uRange D ×ˢ (Finset.univ : Finset Bool),
        (((D.thinLaw paperThin.θ).probability (B q.1 q.2) : ℝ≥0) : ℝ) ≤
          (1 + (D.Cand.card : ℝ)) * Real.exp (-(100 * Real.log D.N)) := fun q _ => hB1 q.1 q.2
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, card_product, card_univ, Fintype.card_bool]
    have := Fc.hprob
    push_cast
    linarith

end T5

end Erdos1194Log
