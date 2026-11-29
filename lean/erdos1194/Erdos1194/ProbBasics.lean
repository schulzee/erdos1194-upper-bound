import Erdos1194.ToolStatements

/-!
# Erdős 1194, upper side: common tools for the probabilistic modules (no `sorry`)

Collected at the merge of wave A, so that every package can import them:

* `StageData.Hyp.mono`: the hypotheses of a stage are monotone in the threshold `Nstar`.
* `exists_both`: two events of probability at least `3/4` have a common outcome.
* `ThinItem.and`, `lemma4_of_item`, `lemma4_of_items`: the ten items give Lemma 4.
* `thinnedExists_of`: Lemma 4 and Lemma 5 give an outcome with all properties.
* The general tools of package A7 (prefix `thin_`): `thinItem_of_bad_events`, membership in the
  kept set, the probability that a set of candidates is kept, counts as weighted sums.
-/

namespace Erdos1194Log

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

/-- A weaker threshold in the hypotheses. -/
theorem StageData.Hyp.mono {D : StageData} {C₁ : ℝ} {N₁ N₂ : ℕ} {σ : ℝ}
    (h : D.Hyp C₁ N₂ σ) (h12 : N₁ ≤ N₂) : D.Hyp C₁ N₁ σ :=
  ⟨le_trans h12 h.hN, h.hPlo, h.hPhi, h.hA, h.sidon, h.card, h.cod, h.hI, h.hL0, h.hL, h.hL3⟩

/-- Two events of probability at least `3/4` have a common outcome (tool B7). -/
theorem exists_both {Ω : Type*} [Fintype Ω] (L : FiniteLaw Ω) {E₁ E₂ : Ω → Prop}
    (h₁ : (3 / 4 : ℝ) ≤ (L.probability E₁ : ℝ≥0))
    (h₂ : (3 / 4 : ℝ) ≤ (L.probability E₂ : ℝ≥0)) : ∃ ω, E₁ ω ∧ E₂ ω := by
  by_contra hno
  have hno' : ∀ ω, E₁ ω → ¬ E₂ ω := fun ω h1 h2 => hno ⟨ω, h1, h2⟩
  have htrue : (fun ω => ¬ E₁ ω ∨ ¬ E₂ ω) = fun _ => True := by
    funext ω
    apply propext
    constructor
    · intro _; trivial
    · intro _
      by_cases h : E₁ ω
      · exact Or.inr (hno' ω h)
      · exact Or.inl h
  have hor := L.probability_or_le (fun ω => ¬ E₁ ω) (fun ω => ¬ E₂ ω)
  rw [htrue, L.probability_true, L.probability_not, L.probability_not] at hor
  have hor' : ((1 : ℝ≥0) : ℝ) ≤ ((1 - L.probability E₁ + (1 - L.probability E₂) : ℝ≥0) : ℝ) := by
    exact_mod_cast hor
  rw [NNReal.coe_add, NNReal.coe_sub (L.probability_le_one E₁),
    NNReal.coe_sub (L.probability_le_one E₂)] at hor'
  simp only [NNReal.coe_one] at hor'
  linarith

theorem StageData.kept_subset (D : StageData) (ω : {c // c ∈ D.Cand} → Bool) :
    D.kept ω ⊆ D.Cand := by
  intro c hc
  unfold StageData.kept at hc
  obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hc
  exact x.2

/-- Two items of Lemma 4 give one item for the conjunction; the failure probabilities add. -/
theorem ThinItem.and {T : ThinParams} {σ ε₁ ε₂ : ℝ} {E₁ E₂ : StageData → Finset (ℤ × ℤ) → Prop}
    (h₁ : ThinItem T σ ε₁ E₁) (h₂ : ThinItem T σ ε₂ E₂) :
    ThinItem T σ (ε₁ + ε₂) (fun D Ω' => E₁ D Ω' ∧ E₂ D Ω') := by
  intro C₁ hC
  obtain ⟨N₁, h₁⟩ := h₁ C₁ hC
  obtain ⟨N₂, h₂⟩ := h₂ C₁ hC
  refine ⟨max N₁ N₂, fun D hD hne => ?_⟩
  have a := h₁ D (hD.mono (le_max_left _ _)) hne
  have b := h₂ D (hD.mono (le_max_right _ _)) hne
  have hmono : (D.thinLaw T.θ).probability (fun ω => ¬ (E₁ D (D.kept ω) ∧ E₂ D (D.kept ω))) ≤
      (D.thinLaw T.θ).probability (fun ω => ¬ E₁ D (D.kept ω) ∨ ¬ E₂ D (D.kept ω)) :=
    (D.thinLaw T.θ).probability_mono (fun ω h => not_and_or.mp h)
  have hor := (D.thinLaw T.θ).probability_or_le
    (fun ω => ¬ E₁ D (D.kept ω)) (fun ω => ¬ E₂ D (D.kept ω))
  have hsum : (((D.thinLaw T.θ).probability
      (fun ω => ¬ (E₁ D (D.kept ω) ∧ E₂ D (D.kept ω))) : ℝ≥0) : ℝ) ≤
      (((D.thinLaw T.θ).probability (fun ω => ¬ E₁ D (D.kept ω)) +
        (D.thinLaw T.θ).probability (fun ω => ¬ E₂ D (D.kept ω)) : ℝ≥0) : ℝ) := by
    exact_mod_cast hmono.trans hor
  rw [NNReal.coe_add] at hsum
  exact hsum.trans (add_le_add a b)

/-- An item for a property that implies `ThinnedGood`, with failure probability at most `1/4`,
gives Lemma 4. -/
theorem lemma4_of_item {T : ThinParams} {σ ε : ℝ} {E : StageData → Finset (ℤ × ℤ) → Prop}
    (hε : ε ≤ 1 / 4) (hE : ∀ D Ω', E D Ω' → D.ThinnedGood T Ω') (h : ThinItem T σ ε E) :
    Lemma4 T σ := by
  intro C₁ hC
  obtain ⟨N₁, h⟩ := h C₁ hC
  refine ⟨N₁, fun D hD hne => ?_⟩
  have a := h D hD hne
  have hmono : (D.thinLaw T.θ).probability (fun ω => ¬ D.ThinnedGood T (D.kept ω)) ≤
      (D.thinLaw T.θ).probability (fun ω => ¬ E D (D.kept ω)) :=
    (D.thinLaw T.θ).probability_mono (fun ω h hE' => h (hE D _ hE'))
  have hnot := (D.thinLaw T.θ).probability_not (fun ω => D.ThinnedGood T (D.kept ω))
  have h1 : (((D.thinLaw T.θ).probability (fun ω => ¬ D.ThinnedGood T (D.kept ω)) : ℝ≥0) : ℝ) =
      1 - (((D.thinLaw T.θ).probability (fun ω => D.ThinnedGood T (D.kept ω)) : ℝ≥0) : ℝ) := by
    rw [hnot, NNReal.coe_sub ((D.thinLaw T.θ).probability_le_one _), NNReal.coe_one]
  have h2 : (((D.thinLaw T.θ).probability (fun ω => ¬ D.ThinnedGood T (D.kept ω)) : ℝ≥0) : ℝ) ≤
      (((D.thinLaw T.θ).probability (fun ω => ¬ E D (D.kept ω)) : ℝ≥0) : ℝ) := by
    exact_mod_cast hmono
  linarith

/-- M3 glue (module T4): the ten items give Lemma 4 (`8/40 + 2/80 = 9/40 ≤ 1/4`). -/
theorem lemma4_of_items {T : ThinParams} {σ : ℝ} (ha : Lemma4a T σ) (hb : Lemma4b T σ)
    (hc : Lemma4c T σ) (hd : Lemma4d T σ) (he : Lemma4e T σ) (hf3 : Lemma4f3 T σ)
    (hf2 : Lemma4f2 T σ) (hg : Lemma4g T σ) (hh : Lemma4h T σ) (hi : Lemma4i T σ) :
    Lemma4 T σ := by
  have hall := ha.and (hb.and (hc.and (hd.and (he.and (hf3.and (hf2.and (hg.and (hh.and hi))))))))
  refine lemma4_of_item (by norm_num) ?_ hall
  rintro D Ω' ⟨a, b, c, d, e, ⟨f1, f2⟩, f, g, h, i⟩
  have hq := f f1 f2
  exact ⟨a, b, c, d, e b, f1, f2, hq.1, hq.2, g hq.1, h hq.1, i b (e b) hq.2 hq.1⟩

/-- M3 glue: Lemma 4 and Lemma 5 give an outcome with all properties. -/
theorem thinnedExists_of {T : ThinParams} {σ τ : ℝ} (h4 : Lemma4 T σ) (h5 : Lemma5 T σ τ) :
    ThinnedExists T σ τ := by
  intro C₁ hC
  obtain ⟨N₁, h4⟩ := h4 C₁ hC
  obtain ⟨N₂, h5⟩ := h5 C₁ hC
  refine ⟨max N₁ N₂, fun D hD hne => ?_⟩
  obtain ⟨ω, hω1, hω2⟩ := exists_both (D.thinLaw T.θ)
    (h4 D (hD.mono (le_max_left _ _)) hne) (h5 D (hD.mono (le_max_right _ _)) hne)
  exact ⟨D.kept ω, D.kept_subset ω, hω1, hω2.2⟩

/- ## General tools for the items of Lemma 4 (package A7) -/

/-- The hypotheses of a stage are monotone in the threshold (same as `StageData.Hyp.mono`). -/
theorem thin_hyp_mono {D : StageData} {C₁ : ℝ} {N₁ N₂ : ℕ} {σ : ℝ} (h : D.Hyp C₁ N₂ σ)
    (h12 : N₁ ≤ N₂) : D.Hyp C₁ N₁ σ := h.mono h12

/-- A candidate is kept iff it is a candidate and its bit is `true`. -/
theorem thin_mem_kept {D : StageData} {ω : {c // c ∈ D.Cand} → Bool} {c : ℤ × ℤ} :
    c ∈ D.kept ω ↔ ∃ h : c ∈ D.Cand, ω ⟨c, h⟩ = true := by
  unfold StageData.kept
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h
    exact ⟨a.2, mem_selectedByBits_iff.mp ha⟩
  · rintro ⟨h, hω⟩
    exact Finset.mem_map.mpr ⟨⟨c, h⟩, mem_selectedByBits_iff.mpr hω, rfl⟩

/-- The kept candidates are candidates. -/
theorem thin_kept_subset (D : StageData) (ω : {c // c ∈ D.Cand} → Bool) : D.kept ω ⊆ D.Cand :=
  fun _ h => (thin_mem_kept.mp h).1

/-- Union bound with real values: if the event `E` is covered by the events `B i`, `i ∈ s`, then
`P(E) ≤ Σ P(B i)`. -/
theorem thin_prob_union_le {Ω : Type*} [Fintype Ω] (L : FiniteLaw Ω) {ι : Type*} (s : Finset ι)
    (B : ι → Ω → Prop) (E : Ω → Prop) (hE : ∀ ω, E ω → ∃ i ∈ s, B i ω) :
    ((L.probability E : ℝ≥0) : ℝ) ≤ ∑ i ∈ s, ((L.probability (B i) : ℝ≥0) : ℝ) := by
  have h3 := (L.probability_mono hE).trans (L.probability_exists_le s B)
  have h4 := NNReal.coe_le_coe.mpr h3
  rwa [NNReal.coe_sum] at h4

/-- The general step for the items of Lemma 4: a `ThinItem` follows if, for every stage with
`N ≥ N*`, the failure of the property is covered by finitely many bad events whose probabilities
have a sum of at most `ε`. -/
theorem thinItem_of_bad_events {T : ThinParams} {σ ε : ℝ}
    {E : StageData → Finset (ℤ × ℤ) → Prop}
    (h : ∀ C₁ : ℝ, 0 < C₁ → ∃ Nstar : ℕ, ∀ D : StageData, D.Hyp C₁ Nstar σ → D.I.Nonempty →
      ∃ (ι : Type) (s : Finset ι) (B : ι → ({c // c ∈ D.Cand} → Bool) → Prop),
        (∀ ω, ¬ E D (D.kept ω) → ∃ i ∈ s, B i ω) ∧
        ∑ i ∈ s, (((D.thinLaw T.θ).probability (B i) : ℝ≥0) : ℝ) ≤ ε) :
    ThinItem T σ ε E := by
  intro C₁ hC
  obtain ⟨Nstar, hN⟩ := h C₁ hC
  refine ⟨Nstar, fun D hD hne => ?_⟩
  obtain ⟨ι, s, B, hcov, hsum⟩ := hN D hD hne
  exact (thin_prob_union_le _ s B _ hcov).trans hsum

/-- A sum over the subtype of the candidates is a sum over the candidates. -/
theorem thin_sum_subtype (D : StageData) (f : ℤ × ℤ → ℝ) :
    ∑ i : {c // c ∈ D.Cand}, f i.1 = ∑ c ∈ D.Cand, f c :=
  Finset.sum_coe_sort D.Cand f

/-- The probability that all members of a set `R` of candidates are kept is `p^|R|`. -/
theorem thin_prob_subset_kept (D : StageData) (θ : ℝ) {R : Finset (ℤ × ℤ)} (hR : R ⊆ D.Cand) :
    (D.thinLaw θ).probability (fun ω => R ⊆ D.kept ω) = D.keepProb θ ^ R.card := by
  have e : (fun ω : {c // c ∈ D.Cand} → Bool => R ⊆ D.kept ω) =
      fun ω => R.subtype (fun c => c ∈ D.Cand) ⊆ selectedByBits ω := by
    funext ω
    apply propext
    constructor
    · intro h a ha
      obtain ⟨_, hω⟩ := thin_mem_kept.mp (h (Finset.mem_subtype.mp ha))
      exact mem_selectedByBits_iff.mpr hω
    · intro h c hc
      have h1 : (⟨c, hR hc⟩ : {c // c ∈ D.Cand}) ∈ R.subtype (fun c => c ∈ D.Cand) :=
        Finset.mem_subtype.mpr hc
      exact thin_mem_kept.mpr ⟨hR hc, mem_selectedByBits_iff.mp (h h1)⟩
  have hcard : (R.subtype (fun c => c ∈ D.Cand)).card = R.card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem hR]
  rw [e]
  exact (independentBits_probability_subset_selected (fun _ : {c // c ∈ D.Cand} => D.keepProb θ)
    (fun _ => min_le_left _ _) _).trans (by rw [Finset.prod_const, hcard])

/-- The probability that two distinct candidates are both kept is `p²`. -/
theorem thin_prob_pair_kept (D : StageData) (θ : ℝ) {c c' : ℤ × ℤ} (hc : c ∈ D.Cand)
    (hc' : c' ∈ D.Cand) (hne : c ≠ c') :
    (D.thinLaw θ).probability (fun ω => c ∈ D.kept ω ∧ c' ∈ D.kept ω) = D.keepProb θ ^ 2 := by
  have h := thin_prob_subset_kept D θ (R := {c, c'}) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hc
    · rw [Finset.mem_singleton.mp hx]; exact hc')
  rw [Finset.card_pair hne] at h
  rw [← h]
  congr 1
  funext ω
  apply propext
  rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]

/-- The number of kept candidates with the property `q` is the weighted sum with the weights
`1[q c]`. -/
theorem thin_card_kept_filter (D : StageData) (ω : {c // c ∈ D.Cand} → Bool)
    (q : ℤ × ℤ → Prop) [DecidablePred q] :
    (((D.kept ω).filter q).card : ℝ) =
      wsum (fun c : {c // c ∈ D.Cand} => if q c.1 then (1 : ℝ) else 0) ω := by
  unfold StageData.kept wsum
  rw [Finset.filter_map, Finset.card_map, selectedByBits, Finset.filter_filter, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : ω i = true <;> by_cases h2 : q i.1 <;> simp [h, h2]

/-- The mean of the weighted sum with the weights `1[q c]`: `|{c ∈ Ω : q c}|·p`. -/
theorem thin_mean_filter (D : StageData) (θ : ℝ) (q : ℤ × ℤ → Prop) [DecidablePred q] :
    ∑ i : {c // c ∈ D.Cand}, (if q i.1 then (1 : ℝ) else 0) * ((D.keepProb θ : ℝ≥0) : ℝ) =
      ((D.Cand.filter q).card : ℝ) * ((D.keepProb θ : ℝ≥0) : ℝ) := by
  rw [thin_sum_subtype D (fun c => (if q c then (1 : ℝ) else 0) * ((D.keepProb θ : ℝ≥0) : ℝ)),
    ← Finset.sum_mul, Finset.card_filter]
  push_cast
  rfl

/-- A class has `W` candidates. -/
theorem thin_card_class (D : StageData) {d : ℤ} (hd : d ∈ D.I) :
    (D.Cand.filter (fun c => c.1 = d)).card = D.Wn := by
  have e : D.Cand.filter (fun c => c.1 = d) = ({d} : Finset ℤ) ×ˢ Finset.Ico 0 D.W := by
    ext ⟨x, z⟩
    simp only [StageData.Cand, mem_filter, mem_product, mem_singleton]
    constructor
    · rintro ⟨⟨_, hz⟩, hx⟩
      exact ⟨hx, hz⟩
    · rintro ⟨hx, hz⟩
      exact ⟨⟨hx ▸ hd, hz⟩, hx⟩
  rw [e, card_product, card_singleton, one_mul, Int.card_Ico, sub_zero]
  rfl

/-- The number of candidates is `n·W`. -/
theorem thin_card_cand (D : StageData) : D.Cand.card = D.n * D.Wn := by
  unfold StageData.Cand
  rw [card_product, Int.card_Ico, sub_zero]
  rfl

/-- `W` as a real number, if `W ≥ 0`. -/
theorem thin_Wn_cast (D : StageData) (hW : 0 ≤ D.W) : ((D.Wn : ℕ) : ℝ) = ((D.W : ℤ) : ℝ) := by
  have h : ((D.W.toNat : ℕ) : ℤ) = D.W := Int.toNat_of_nonneg hW
  unfold StageData.Wn
  exact_mod_cast h

end Erdos1194Log
