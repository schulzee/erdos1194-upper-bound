import Erdos1194.Thin4ab
import Erdos1194.Asymptotics
import Erdos1194.ConflictSystem

/-!
# Erdős 1194, upper side: Lemma 4 (c), (d), (e) (package B1)

PAPER_G §4, Lemma 4, items (c), (d), (e).

General tools of this file (prefix `thin4_`; later packages can reuse them):

* `thin4_setup`: the numerical facts of a stage for `N ≥ N*(C₁, θ)`, `θ < 3/10`, in the form that
  the union bounds need; in particular `(400·N^{11/5}·p)² ≤ 1/N`.
* `thin4_prob_card_ge`: (T2) for singletons.  For a property `q` of candidates,
  `P(#{kept c : q c} ≥ t) ≤ (#{c ∈ Ω : q c}·p)^t / t!`.
* `thin4_term_le`: the same with an upper bound `μ` for the mean.
* `thin4_union_num`: the union step, `M·μ^t/t! ≤ 1/40` if `μ² ≤ 1/N`, `M ≤ 4N^k`, `t ≥ 2(k+1)`.
* `thin4_partners_card`: a candidate has at most `4n|Φ₀|` partners.
* `thin4_cand_card_le`: `|Ω| ≤ 2N⁵`.

The items: `thin4c_general`, `thin4d_general`, `thin4e_general` (arbitrary parameters with
`θ < 3/10`, `k₁ ≥ 13` or `21`, `σ ≤ 6/5`) and `lemma4c`, `lemma4d`, `lemma4e` (the frozen targets).

No `sorry`.
-/

namespace Erdos1194Log

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

/- ## 1. Numerical tools -/

/-- The union step for the items with (T2): if `μ² ≤ 1/N`, there are at most `4N^k` bad events and
`t ≥ 2(k+1)`, then the sum of the bounds `μ^t/t!` is at most `4/N ≤ 1/40`. -/
theorem thin4_union_num {N μ M : ℝ} {k t : ℕ} (hN : 160 ≤ N) (hμ0 : 0 ≤ μ) (hμ : μ ^ 2 ≤ 1 / N)
    (hM : M ≤ 4 * N ^ k) (ht : 2 * (k + 1) ≤ t) :
    M * (μ ^ t / (t.factorial : ℝ)) ≤ 1 / 40 := by
  have hNpos : 0 < N := by linarith
  have h1 : μ ≤ 1 := by
    have hsq : μ ^ 2 ≤ 1 := hμ.trans (by rw [div_le_one hNpos]; linarith)
    by_contra hgt
    push Not at hgt
    nlinarith
  have h2 : μ ^ t ≤ μ ^ (2 * (k + 1)) := pow_le_pow_of_le_one hμ0 h1 ht
  have h3 : μ ^ (2 * (k + 1)) ≤ (1 / N) ^ (k + 1) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hμ _
  have hf : (1 : ℝ) ≤ (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have h4 : μ ^ t / (t.factorial : ℝ) ≤ (1 / N) ^ (k + 1) :=
    (div_le_self (by positivity) hf).trans (h2.trans h3)
  have h5 : 0 ≤ μ ^ t / (t.factorial : ℝ) := by positivity
  calc M * (μ ^ t / (t.factorial : ℝ)) ≤ 4 * N ^ k * (μ ^ t / (t.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hM h5
    _ ≤ 4 * N ^ k * (1 / N) ^ (k + 1) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 4 / N := by
        rw [one_div, inv_pow, pow_succ]
        field_simp
    _ ≤ 1 / 40 := by
        rw [div_le_div_iff₀ hNpos (by norm_num)]
        linarith

/-- Powers of `N` below `N^{11/5}`. -/
theorem thin4_rpow_facts {N σ : ℝ} (hN : 1 ≤ N) (hσ : σ ≤ 6 / 5) :
    N ^ 2 ≤ N ^ (11 / 5 : ℝ) ∧ N ≤ N ^ (11 / 5 : ℝ) ∧ N * N ^ σ ≤ N ^ (11 / 5 : ℝ) := by
  have hNpos : 0 < N := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  · calc N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
      _ ≤ N ^ (11 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  · calc N * N ^ σ ≤ N * N ^ (6 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hσ) hNpos.le
      _ = N ^ (1 : ℝ) * N ^ (6 / 5 : ℝ) := by rw [Real.rpow_one]
      _ = N ^ (11 / 5 : ℝ) := by
          rw [← Real.rpow_add hNpos]
          norm_num

/-- The real inequality of item (e): `16·n·K₀ + 4|Φ₀| ≤ 400·N^{11/5}`. -/
theorem thin4e_num {N n K Φ R S : ℝ} (hN : 1 ≤ N) (hn : n ≤ 2 * N) (hK0 : 0 ≤ K)
    (hK : K ≤ S + 8 * N + 2) (hΦ : Φ ≤ 4.1 * N ^ 2) (h2 : N ^ 2 ≤ R) (h1 : N ≤ R)
    (hS : N * S ≤ R) : 16 * n * K + 4 * Φ ≤ 400 * R := by
  have h3 : n * K ≤ 2 * N * (S + 8 * N + 2) := mul_le_mul hn hK hK0 (by linarith)
  nlinarith

/-- The numerical facts of a stage for the items (c), (d), (e): for `N ≥ N*(C₁, θ)`,
`N ≥ 160`, `W > 0`, `p = D₀/W`, `n ≤ 2N`, `|Φ₀| ≤ 4.1N²`, `W ≤ N⁴`, and
`(400·N^{11/5}·p)² ≤ 1/N` (this needs `θ < 3/10`). -/
theorem thin4_setup (C₁ σ θ : ℝ) (hC : 0 < C₁) (hθ0 : 0 < θ) (hθ1 : θ < 3 / 10) :
    ∃ Nstar : ℕ, ∀ D : StageData, D.Hyp C₁ Nstar σ →
      (160 : ℝ) ≤ (D.N : ℝ) ∧ 0 < D.W ∧ ((D.keepProb θ : ℝ≥0) : ℝ) = D.D0 θ / D.W ∧
      (D.n : ℝ) ≤ 2 * (D.N : ℝ) ∧ (D.Phi0.card : ℝ) ≤ 4.1 * (D.N : ℝ) ^ 2 ∧
      (D.Wn : ℝ) ≤ (D.N : ℝ) ^ 4 ∧ 0 ≤ D.D0 θ / D.W ∧
      (400 * (D.N : ℝ) ^ (11 / 5 : ℝ) * (D.D0 θ / D.W)) ^ 2 ≤ 1 / (D.N : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := stageNumerics C₁ σ θ hC hθ0 (by linarith)
  obtain ⟨N₂, hN₂⟩ := asymPowLog (400 * 1.02 / C₁) 1 (θ - 4 / 5) (-(1 / 2)) 1 0 one_pos
    (by linarith)
  refine ⟨max N₁ (max N₂ 160), fun D hD => ?_⟩
  have hNge : max N₂ 160 ≤ D.N := (le_max_right _ _).trans hD.hN
  obtain ⟨-, -, -, heta, hPhi, hn, hD0W, hkp⟩ := hN₁ D (hD.mono (le_max_left _ _))
  have hasym := hN₂ D.N ((le_max_left _ _).trans hNge)
  have h160 : (160 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast (le_max_right _ _).trans hNge
  have hNpos : (0 : ℝ) < (D.N : ℝ) := by linarith
  have hD0 : 0 < D.D0 θ := Real.rpow_pos_of_pos hNpos _
  have hWr : (0 : ℝ) < ((D.W : ℤ) : ℝ) := lt_of_lt_of_le hD0 hD0W
  have hW : 0 < D.W := by exact_mod_cast hWr
  have hp0 : 0 ≤ D.D0 θ / D.W := by positivity
  have hWn : (D.Wn : ℝ) ≤ (D.N : ℝ) ^ 4 := by
    have h1 : (D.P : ℝ) ≤ (D.N : ℝ) ^ 4 := by exact_mod_cast hD.hPhi
    rw [thin_Wn_cast D hW.le, asym_stage_W_cast]
    linarith
  have hn' : (D.n : ℝ) ≤ 2 * (D.N : ℝ) := by exact_mod_cast hn
  have hx : 400 * (D.N : ℝ) ^ (11 / 5 : ℝ) * (D.D0 θ / D.W) ≤ (D.N : ℝ) ^ (-(1 / 2) : ℝ) := by
    have e : (D.N : ℝ) ^ (11 / 5 : ℝ) * D.D0 θ = (D.N : ℝ) ^ (θ - 4 / 5) * (D.N : ℝ) ^ 3 := by
      unfold StageData.D0
      rw [← Real.rpow_natCast, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 1
      push_cast
      ring
    simp only [Real.rpow_one, Real.rpow_zero, mul_one, one_mul] at hasym
    calc 400 * (D.N : ℝ) ^ (11 / 5 : ℝ) * (D.D0 θ / D.W)
        = 400 * ((D.N : ℝ) ^ (11 / 5 : ℝ) * D.D0 θ) / D.W := by ring
      _ = 400 * (D.N : ℝ) ^ (θ - 4 / 5) * ((D.N : ℝ) ^ 3 / D.W) := by
          rw [e]
          ring
      _ ≤ 400 * (D.N : ℝ) ^ (θ - 4 / 5) * (1.02 * Real.log D.N / C₁) :=
          mul_le_mul_of_nonneg_left heta (by positivity)
      _ = 400 * 1.02 / C₁ * (D.N : ℝ) ^ (θ - 4 / 5) * Real.log D.N := by ring
      _ ≤ (D.N : ℝ) ^ (-(1 / 2) : ℝ) := hasym
  have hx0 : 0 ≤ 400 * (D.N : ℝ) ^ (11 / 5 : ℝ) * (D.D0 θ / D.W) := by positivity
  refine ⟨h160, hW, hkp, hn', hPhi, hWn, hp0, ?_⟩
  calc (400 * (D.N : ℝ) ^ (11 / 5 : ℝ) * (D.D0 θ / D.W)) ^ 2
      ≤ ((D.N : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 := pow_le_pow_left₀ hx0 hx 2
    _ = 1 / (D.N : ℝ) := by
        rw [← Real.rpow_mul_natCast hNpos.le]
        have e2 : (-(1 / 2) : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
        rw [e2, Real.rpow_neg_one, one_div]

/-- `|Ω| = n·W ≤ 2N⁵`. -/
theorem thin4_cand_card_le (D : StageData) (hn : (D.n : ℝ) ≤ 2 * (D.N : ℝ))
    (hWn : (D.Wn : ℝ) ≤ (D.N : ℝ) ^ 4) : (D.Cand.card : ℝ) ≤ 2 * (D.N : ℝ) ^ 5 := by
  rw [thin_card_cand]
  push_cast
  calc (D.n : ℝ) * (D.Wn : ℝ) ≤ 2 * (D.N : ℝ) * (D.N : ℝ) ^ 4 :=
        mul_le_mul hn hWn (Nat.cast_nonneg _) (by positivity)
    _ = 2 * (D.N : ℝ) ^ 5 := by ring

/- ## 2. (T2) for singletons -/

/-- (T2) for singletons: the probability that at least `t` candidates with the property `q` are
kept is at most `(|{c ∈ Ω : q c}|·p)^t / t!`. -/
theorem thin4_prob_card_ge (D : StageData) (θ : ℝ) (q : ℤ × ℤ → Prop) [DecidablePred q] (t : ℕ) :
    (((D.thinLaw θ).probability (fun ω => t ≤ ((D.kept ω).filter q).card) : ℝ≥0) : ℝ) ≤
      (((D.Cand.filter q).card : ℝ) * ((D.keepProb θ : ℝ≥0) : ℝ)) ^ t / (t.factorial : ℝ) := by
  have h := prob_disjoint_family_le (fun _ : {c // c ∈ D.Cand} => D.keepProb θ)
    (fun _ => min_le_left _ _) (Finset.univ.filter (fun i : {c // c ∈ D.Cand} => q i.1))
    (fun j => ({j} : Finset {c // c ∈ D.Cand})) t
  have hsum : ∑ j ∈ Finset.univ.filter (fun i : {c // c ∈ D.Cand} => q i.1),
      ∏ _i ∈ ({j} : Finset {c // c ∈ D.Cand}), ((D.keepProb θ : ℝ≥0) : ℝ) =
      ((D.Cand.filter q).card : ℝ) * ((D.keepProb θ : ℝ≥0) : ℝ) := by
    rw [← thin_mean_filter D θ q, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.prod_singleton]
    by_cases hq : q i.1 <;> simp [hq]
  rw [hsum] at h
  have hmono : (D.thinLaw θ).probability (fun ω => t ≤ ((D.kept ω).filter q).card) ≤
      (D.thinLaw θ).probability (fun ω =>
        ∃ T ∈ (Finset.univ.filter (fun i : {c // c ∈ D.Cand} => q i.1)).powersetCard t,
          (T : Set {c // c ∈ D.Cand}).PairwiseDisjoint
            (fun j => ({j} : Finset {c // c ∈ D.Cand})) ∧
          ∀ j ∈ T, ({j} : Finset {c // c ∈ D.Cand}) ⊆ selectedByBits ω) := by
    apply (D.thinLaw θ).probability_mono
    intro ω hω
    have hcard : ((D.kept ω).filter q).card =
        ((selectedByBits ω).filter (fun i : {c // c ∈ D.Cand} => q i.1)).card := by
      unfold StageData.kept
      rw [Finset.filter_map, Finset.card_map]
      rfl
    rw [hcard] at hω
    obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq hω
    refine ⟨U, Finset.mem_powersetCard.mpr ⟨fun j hj => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hU hj)).2⟩, hUc⟩, ?_, ?_⟩
    · intro a _ b _ hab
      exact Finset.disjoint_singleton.mpr hab
    · intro j hj
      exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp (hU hj)).1
  exact (NNReal.coe_le_coe.mpr hmono).trans h

/-- (T2) for singletons with an upper bound `μ` for the mean. -/
theorem thin4_term_le (D : StageData) (θ : ℝ) (q : ℤ × ℤ → Prop) [DecidablePred q] (t : ℕ)
    {μ : ℝ} (hμ : ((D.Cand.filter q).card : ℝ) * ((D.keepProb θ : ℝ≥0) : ℝ) ≤ μ) :
    (((D.thinLaw θ).probability (fun ω => t ≤ ((D.kept ω).filter q).card) : ℝ≥0) : ℝ) ≤
      μ ^ t / (t.factorial : ℝ) := by
  refine (thin4_prob_card_ge D θ q t).trans ?_
  have h0 : 0 ≤ ((D.Cand.filter q).card : ℝ) * ((D.keepProb θ : ℝ≥0) : ℝ) := by positivity
  gcongr

/- ## 3. Item (c) -/

/-- A candidate has at most `4n|Φ₀|` partners (Lemma 3(b), as a count of candidates). -/
theorem thin4_partners_card (D : StageData) (hCR : D.ClassRange) {c : ℤ × ℤ} (hc : c ∈ D.Cand) :
    (D.Cand.filter (fun c' => ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0)).card ≤
      4 * D.n * D.Phi0.card := by
  refine le_trans ?_ ((h0Pairs D hCR).2.2 c hc)
  have hne : ∀ c' : ℤ × ℤ, ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0 → c ≠ c' := by
    rintro c' h rfl
    have h2 := (h0Structure D _ h).1
    simp at h2
  apply Finset.card_le_card_of_injOn (fun c' => ({c, c'} : Finset (ℤ × ℤ)))
  · intro c' hc'
    have h := (Finset.mem_filter.mp hc').2
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨h, Finset.mem_insert_self _ _, Finset.card_pair (hne c' h)⟩)
  · intro c' hc' c'' hc'' heq
    have h' := (Finset.mem_filter.mp (Finset.mem_coe.mp hc')).2
    have hmem : c' ∈ ({c, c''} : Finset (ℤ × ℤ)) := by
      have heq' : ({c, c'} : Finset (ℤ × ℤ)) = {c, c''} := heq
      rw [← heq']
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hmem with h | h
    · exact absurd h.symm (hne c' h')
    · exact Finset.mem_singleton.mp h

/-- One candidate `c`: the bound of item (c) fails with probability at most `exp(-40·log N)`. -/
theorem thin4c_one (D : StageData) (θ : ℝ) (hCR : D.ClassRange) {c : ℤ × ℤ} (hc : c ∈ D.Cand)
    (hkp : ((D.keepProb θ : ℝ≥0) : ℝ) = D.D0 θ / D.W) :
    (((D.thinLaw θ).probability (fun ω =>
        ¬ ((((D.kept ω).filter (fun c' => ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0)).card : ℝ) ≤
          Real.exp 2 * (4 * D.n * D.Phi0.card) * (D.D0 θ / D.W) + 40 * Real.log D.N)) : ℝ≥0) : ℝ)
      ≤ Real.exp (-(40 * Real.log D.N)) := by
  have hp0 : 0 ≤ D.D0 θ / D.W := by
    rw [← hkp]
    exact NNReal.coe_nonneg _
  have ha : ∀ i : {c // c ∈ D.Cand},
      0 ≤ (if ({c, i.1} : Finset (ℤ × ℤ)) ∈ D.H0 then (1 : ℝ) else 0) ∧
      (if ({c, i.1} : Finset (ℤ × ℤ)) ∈ D.H0 then (1 : ℝ) else 0) ≤ 1 := by
    intro i
    by_cases h : ({c, i.1} : Finset (ℤ × ℤ)) ∈ D.H0 <;> simp [h]
  have hmean : ∑ i : {c // c ∈ D.Cand},
      (if ({c, i.1} : Finset (ℤ × ℤ)) ∈ D.H0 then (1 : ℝ) else 0) * ((D.keepProb θ : ℝ≥0) : ℝ) ≤
      4 * D.n * D.Phi0.card * (D.D0 θ / D.W) := by
    rw [thin_mean_filter D θ (fun c' => ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0), hkp]
    apply mul_le_mul_of_nonneg_right _ hp0
    exact_mod_cast thin4_partners_card D hCR hc
  have hch := chernoff_weighted (fun _ : {c // c ∈ D.Cand} => D.keepProb θ)
    (fun _ => min_le_left _ _)
    (fun i : {c // c ∈ D.Cand} => if ({c, i.1} : Finset (ℤ × ℤ)) ∈ D.H0 then (1 : ℝ) else 0)
    1 one_pos ha (4 * D.n * D.Phi0.card * (D.D0 θ / D.W)) (40 * Real.log D.N) hmean
  have hmono : (D.thinLaw θ).probability (fun ω =>
        ¬ ((((D.kept ω).filter (fun c' => ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0)).card : ℝ) ≤
          Real.exp 2 * (4 * D.n * D.Phi0.card) * (D.D0 θ / D.W) + 40 * Real.log D.N)) ≤
      (D.thinLaw θ).probability (fun ω =>
        Real.exp 2 * (4 * D.n * D.Phi0.card * (D.D0 θ / D.W)) + 1 * (40 * Real.log D.N) ≤
          wsum (fun i : {c // c ∈ D.Cand} =>
            if ({c, i.1} : Finset (ℤ × ℤ)) ∈ D.H0 then (1 : ℝ) else 0) ω) := by
    apply (D.thinLaw θ).probability_mono
    intro ω h
    rw [thin_card_kept_filter D ω (fun c' => ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0)] at h
    have h' := (not_le.mp h).le
    linarith
  exact (NNReal.coe_le_coe.mpr hmono).trans hch

/-- Lemma 4(c) for an arbitrary exponent `θ ∈ (0, 3/10)` of the thinning. -/
theorem thin4c_general (T : ThinParams) (σ : ℝ) (hθ0 : 0 < T.θ) (hθ1 : T.θ < 3 / 10) :
    Lemma4c T σ := by
  apply thinItem_of_bad_events
  intro C₁ hC
  obtain ⟨N₁, hN₁⟩ := thin4_setup C₁ σ T.θ hC hθ0 hθ1
  refine ⟨N₁, fun D hD _ => ?_⟩
  obtain ⟨h160, hW, hkp, hn, -, hWn, -, -⟩ := hN₁ D hD
  have hCR : D.ClassRange := fun d hd => ⟨(hD.hI d hd).1, (hD.hI d hd).2.1⟩
  have hNpos : (0 : ℝ) < (D.N : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ (D.N : ℝ) := by linarith
  refine ⟨ℤ × ℤ, D.Cand, fun c ω =>
    ¬ ((((D.kept ω).filter (fun c' => ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0)).card : ℝ) ≤
      Real.exp 2 * (4 * D.n * D.Phi0.card) * (D.D0 T.θ / D.W) + 40 * Real.log D.N), ?_, ?_⟩
  · intro ω hω
    by_contra hno
    push Not at hno
    exact hω (fun c hc => hno c hc)
  · have hexp : Real.exp (-(40 * Real.log D.N)) = ((D.N : ℝ) ^ 40)⁻¹ := by
      have e40 : (40 : ℝ) * Real.log D.N = ((40 : ℕ) : ℝ) * Real.log D.N := by norm_num
      rw [Real.exp_neg, e40, Real.exp_nat_mul, Real.exp_log hNpos]
    have hterm : ∀ c ∈ D.Cand, (((D.thinLaw T.θ).probability (fun ω =>
        ¬ ((((D.kept ω).filter (fun c' => ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0)).card : ℝ) ≤
          Real.exp 2 * (4 * D.n * D.Phi0.card) * (D.D0 T.θ / D.W) + 40 * Real.log D.N)) : ℝ≥0) : ℝ)
        ≤ ((D.N : ℝ) ^ 40)⁻¹ := fun c hc => (thin4c_one D T.θ hCR hc hkp).trans_eq hexp
    have hsum := Finset.sum_le_card_nsmul D.Cand _ _ hterm
    rw [nsmul_eq_mul] at hsum
    refine hsum.trans ?_
    have hcard := thin4_cand_card_le D hn hWn
    have hinv : ((D.N : ℝ) ^ 40)⁻¹ ≤ ((D.N : ℝ) ^ 6)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hN1 (by norm_num))
    calc (D.Cand.card : ℝ) * ((D.N : ℝ) ^ 40)⁻¹
        ≤ 2 * (D.N : ℝ) ^ 5 * ((D.N : ℝ) ^ 6)⁻¹ :=
          mul_le_mul hcard hinv (by positivity) (by positivity)
      _ = 2 / (D.N : ℝ) := by
          field_simp
      _ ≤ 1 / 40 := by
          rw [div_le_div_iff₀ hNpos (by norm_num)]
          linarith

/-- **Lemma 4(c)** (PAPER_G §4). -/
theorem lemma4c : Lemma4c paperThin (6 / 5) :=
  thin4c_general paperThin (6 / 5) (by norm_num [paperThin]) (by norm_num [paperThin])

/- ## 4. Item (d) -/

/-- Lemma 4(d) for an arbitrary exponent `θ ∈ (0, 3/10)` and a constant `k₁ ≥ 13`. -/
theorem thin4d_general (T : ThinParams) (σ : ℝ) (hθ0 : 0 < T.θ) (hθ1 : T.θ < 3 / 10)
    (hk : 13 ≤ T.k₁) : Lemma4d T σ := by
  apply thinItem_of_bad_events
  intro C₁ hC
  obtain ⟨N₁, hN₁⟩ := thin4_setup C₁ σ T.θ hC hθ0 hθ1
  refine ⟨N₁, fun D hD _ => ?_⟩
  obtain ⟨h160, hW, hkp, hn, hPhi, hWn, hp0, hmu⟩ := hN₁ D hD
  have hCR : D.ClassRange := fun d hd => ⟨(hD.hI d hd).1, (hD.hI d hd).2.1⟩
  have hNpos : (0 : ℝ) < (D.N : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ (D.N : ℝ) := by linarith
  obtain ⟨hR2, -, -⟩ := thin4_rpow_facts (σ := 6 / 5) hN1 le_rfl
  refine ⟨(ℤ × ℤ) × ℤ, D.Cand ×ˢ D.I, fun r ω => T.k₁ + 1 ≤
    ((D.kept ω).filter (fun c' => c'.1 = r.2 ∧ ({r.1, c'} : Finset (ℤ × ℤ)) ∈ D.H0)).card, ?_, ?_⟩
  · intro ω hω
    unfold StageData.ThinPartnersInClass at hω
    push Not at hω
    obtain ⟨c, hc, f, hf⟩ := hω
    have hpos : 0 < ((D.kept ω).filter
        (fun c' => c'.1 = f ∧ ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0)).card := by omega
    obtain ⟨c', hc'⟩ := Finset.card_pos.mp hpos
    rw [mem_filter] at hc'
    have hfI : f ∈ D.I := hc'.2.1 ▸ (mem_product.mp (thin_kept_subset D ω hc'.1)).1
    exact ⟨(c, f), mem_product.mpr ⟨hc, hfI⟩, hf⟩
  · have hterm : ∀ r ∈ D.Cand ×ˢ D.I, (((D.thinLaw T.θ).probability (fun ω => T.k₁ + 1 ≤
        ((D.kept ω).filter
          (fun c' => c'.1 = r.2 ∧ ({r.1, c'} : Finset (ℤ × ℤ)) ∈ D.H0)).card) : ℝ≥0) : ℝ) ≤
        (400 * (D.N : ℝ) ^ (11 / 5 : ℝ) * (D.D0 T.θ / D.W)) ^ (T.k₁ + 1) /
          ((T.k₁ + 1).factorial : ℝ) := by
      intro r hr
      apply thin4_term_le
      rw [hkp]
      apply mul_le_mul_of_nonneg_right _ hp0
      have h1 : ((D.Cand.filter
          (fun c' => c'.1 = r.2 ∧ ({r.1, c'} : Finset (ℤ × ℤ)) ∈ D.H0)).card : ℝ) ≤
          ((4 * D.Phi0.card : ℕ) : ℝ) := by
        exact_mod_cast (h0Pairs D hCR).2.1 r.1 (mem_product.mp hr).1 r.2
      push_cast at h1
      linarith
    have hsum := Finset.sum_le_card_nsmul (D.Cand ×ˢ D.I) _ _ hterm
    rw [nsmul_eq_mul] at hsum
    refine hsum.trans ?_
    apply thin4_union_num (k := 6) h160 (by positivity) hmu _ (by omega)
    have hcard := thin4_cand_card_le D hn hWn
    rw [card_product]
    push_cast
    calc (D.Cand.card : ℝ) * (D.I.card : ℝ) ≤ 2 * (D.N : ℝ) ^ 5 * (2 * (D.N : ℝ)) :=
          mul_le_mul hcard hn (Nat.cast_nonneg _) (by positivity)
      _ = 4 * (D.N : ℝ) ^ 6 := by ring

/-- **Lemma 4(d)** (PAPER_G §4). -/
theorem lemma4d : Lemma4d paperThin (6 / 5) :=
  thin4d_general paperThin (6 / 5) (by norm_num [paperThin]) (by norm_num [paperThin])
    (by norm_num [paperThin])

/- ## 5. Item (e) -/

/-- Lemma 4(e) for an arbitrary exponent `θ ∈ (0, 3/10)`, `σ ≤ 6/5` and a constant `k₁ ≥ 21`. -/
theorem thin4e_general (T : ThinParams) (σ : ℝ) (hθ0 : 0 < T.θ) (hθ1 : T.θ < 3 / 10)
    (hσ : σ ≤ 6 / 5) (hk : 21 ≤ T.k₁) : Lemma4e T σ := by
  apply thinItem_of_bad_events
  intro C₁ hC
  obtain ⟨N₁, hN₁⟩ := thin4_setup C₁ σ T.θ hC hθ0 hθ1
  refine ⟨N₁, fun D hD _ => ?_⟩
  obtain ⟨h160, hW, hkp, hn, hPhi, hWn, hp0, hmu⟩ := hN₁ D hD
  have hCR : D.ClassRange := fun d hd => ⟨(hD.hI d hd).1, (hD.hI d hd).2.1⟩
  have hNpos : (0 : ℝ) < (D.N : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ (D.N : ℝ) := by linarith
  obtain ⟨hR2, hR1, hRS⟩ := thin4_rpow_facts hN1 hσ
  refine ⟨(ℤ × ℤ) × (ℤ × ℤ),
    (D.Cand ×ˢ D.Cand).filter (fun r => Disjoint (pt r.1) (pt r.2)),
    fun r ω => T.k₁ + 1 ≤ ((D.kept ω).filter (fun c₃ => ({r.1, c₃} : Finset (ℤ × ℤ)) ∈ D.H0 ∧
      ({r.2, c₃} : Finset (ℤ × ℤ)) ∈ D.H0)).card, ?_, ?_⟩
  · intro ω hω
    rw [Classical.not_imp] at hω
    obtain ⟨hncp, hno⟩ := hω
    unfold StageData.ThinCommonPartners at hno
    push Not at hno
    obtain ⟨c₁, h₁, c₂, h₂, hne, hlt⟩ := hno
    exact ⟨(c₁, c₂), mem_filter.mpr ⟨mem_product.mpr
      ⟨thin_kept_subset D ω h₁, thin_kept_subset D ω h₂⟩, hncp c₁ h₁ c₂ h₂ hne⟩, hlt⟩
  · have hS0 : (0 : ℝ) ≤ (D.N : ℝ) ^ σ := Real.rpow_nonneg hNpos.le _
    have hK₀ : ∀ u : ℤ, u ≠ 0 → (D.Phi0 ∩ D.Phi0.image (fun x => x + u)).card ≤
        ⌊(D.N : ℝ) ^ σ⌋₊ + 8 * D.N + 2 := by
      intro u hu
      have h1 := phi0Codegree D u hu
      have h2 : rep D.A u ≤ ⌊(D.N : ℝ) ^ σ⌋₊ := Nat.le_floor (hD.cod u hu)
      omega
    have hKr : ((⌊(D.N : ℝ) ^ σ⌋₊ + 8 * D.N + 2 : ℕ) : ℝ) ≤
        (D.N : ℝ) ^ σ + 8 * (D.N : ℝ) + 2 := by
      push_cast
      linarith [Nat.floor_le hS0]
    have hterm : ∀ r ∈ (D.Cand ×ˢ D.Cand).filter (fun r => Disjoint (pt r.1) (pt r.2)),
        (((D.thinLaw T.θ).probability (fun ω => T.k₁ + 1 ≤
          ((D.kept ω).filter (fun c₃ => ({r.1, c₃} : Finset (ℤ × ℤ)) ∈ D.H0 ∧
            ({r.2, c₃} : Finset (ℤ × ℤ)) ∈ D.H0)).card) : ℝ≥0) : ℝ) ≤
        (400 * (D.N : ℝ) ^ (11 / 5 : ℝ) * (D.D0 T.θ / D.W)) ^ (T.k₁ + 1) /
          ((T.k₁ + 1).factorial : ℝ) := by
      intro r hr
      obtain ⟨hr12, hdisj⟩ := mem_filter.mp hr
      obtain ⟨hr1, hr2⟩ := mem_product.mp hr12
      apply thin4_term_le
      rw [hkp]
      apply mul_le_mul_of_nonneg_right _ hp0
      have h1 : ((D.Cand.filter (fun c₃ => ({r.1, c₃} : Finset (ℤ × ℤ)) ∈ D.H0 ∧
          ({r.2, c₃} : Finset (ℤ × ℤ)) ∈ D.H0)).card : ℝ) ≤
          ((16 * D.n * (⌊(D.N : ℝ) ^ σ⌋₊ + 8 * D.N + 2) + 4 * D.Phi0.card : ℕ) : ℝ) := by
        exact_mod_cast h0CommonPartners D hCR _ hK₀ r.1 hr1 r.2 hr2 hdisj
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at h1
      refine h1.trans ?_
      have h2 := thin4e_num hN1 hn (Nat.cast_nonneg _) hKr hPhi hR2 hR1 hRS
      exact_mod_cast h2
    have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
    rw [nsmul_eq_mul] at hsum
    refine hsum.trans ?_
    apply thin4_union_num (k := 10) h160 (by positivity) hmu _ (by omega)
    have hcard := thin4_cand_card_le D hn hWn
    have hle : (((D.Cand ×ˢ D.Cand).filter (fun r => Disjoint (pt r.1) (pt r.2))).card : ℝ) ≤
        (D.Cand.card : ℝ) * (D.Cand.card : ℝ) := by
      have h := Finset.card_filter_le (D.Cand ×ˢ D.Cand) (fun r => Disjoint (pt r.1) (pt r.2))
      rw [card_product] at h
      exact_mod_cast h
    calc _ ≤ (D.Cand.card : ℝ) * (D.Cand.card : ℝ) := hle
      _ ≤ 2 * (D.N : ℝ) ^ 5 * (2 * (D.N : ℝ) ^ 5) :=
          mul_le_mul hcard hcard (Nat.cast_nonneg _) (by positivity)
      _ = 4 * (D.N : ℝ) ^ 10 := by ring

/-- **Lemma 4(e)** (PAPER_G §4), on the event (b). -/
theorem lemma4e : Lemma4e paperThin (6 / 5) :=
  thin4e_general paperThin (6 / 5) (by norm_num [paperThin]) (by norm_num [paperThin]) le_rfl
    (by norm_num [paperThin])

end Erdos1194Log
