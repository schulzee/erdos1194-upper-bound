import Erdos1194.ProbBasics
import Erdos1194.Cover
import Erdos1194.LemmaT
import Erdos1194.Asymptotics
import Erdos1194.ConflictSystem

/-!
# Erdős 1194, upper side: Lemma 4 (f), (g) (package B2)

Main theorems: `lemma4f3`, `lemma4f2`, `lemma4g` (PAPER_G §4, Lemma 4, items (f) and (g)).

Parts:

* `cover_Bad`, `cover_exists`, `cover_card_le`: the covering step, deterministic, for an arbitrary
  type.  "No `t` pairwise disjoint kept members of a family of sets with at most `r` elements ⟹
  all kept members meet a set of at most `r·(t-1)` kept elements."
* `thin4fg_cnt H B s`: the number of members of `H` with `s` elements that contain the base `B`;
  `thin4fg_Bd D H b s K`: this number is at most `K` for every base of `b` candidates.  The frozen
  properties (`ThinTriples2`, …) and the items of Lemma 3(d), (e) are of this form
  (`thin4fg_bd_single`, `thin4fg_bd_pair`, `thin4fg_bd_triple`).
* `thin4fg_fam D B s`: the rests `R ∖ B` of the members of `H₀` with `s` elements through `B`.
  `thin4fg_step`: one step of the covering argument, from bases with `b + 1` elements to bases
  with `b` elements.
* `thin4fg_prob`: tool (T2) for a family of sets of candidates.
* `thin4fg_Facts`, `thin4fg_facts`: the numerical facts of a stage for `N ≥ N*(C₁)`.

No `sorry`.
-/

namespace Erdos1194Log

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

/- ## 2. Counts of members through a base -/

/-- The number of members of `H` with `s` elements that contain the base `B`. -/
def thin4fg_cnt (H : Finset (Finset (ℤ × ℤ))) (B : Finset (ℤ × ℤ)) (s : ℕ) : ℕ :=
  (H.filter (fun R => B ⊆ R ∧ R.card = s)).card

/-- Every base of `b` candidates is in at most `K` members of `H` with `s` elements. -/
def thin4fg_Bd (D : StageData) (H : Finset (Finset (ℤ × ℤ))) (b s K : ℕ) : Prop :=
  ∀ B : Finset (ℤ × ℤ), B ⊆ D.Cand → B.card = b → thin4fg_cnt H B s ≤ K

/-- The form "for every candidate" is the bound for bases with one element. -/
theorem thin4fg_bd_single (D : StageData) (H : Finset (Finset (ℤ × ℤ))) (s K : ℕ) :
    (∀ c ∈ D.Cand, (H.filter (fun R => c ∈ R ∧ R.card = s)).card ≤ K) ↔
      thin4fg_Bd D H 1 s K := by
  constructor
  · intro h B hB hcard
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hcard
    unfold thin4fg_cnt
    rw [thin4fg_filter1]
    exact h c (hB (Finset.mem_singleton_self c))
  · intro h c hc
    have h1 := h {c} (Finset.singleton_subset_iff.mpr hc) (Finset.card_singleton c)
    unfold thin4fg_cnt at h1
    rwa [thin4fg_filter1] at h1

/-- The form "for every two distinct candidates" is the bound for bases with two elements. -/
theorem thin4fg_bd_pair (D : StageData) (H : Finset (Finset (ℤ × ℤ))) (s K : ℕ) :
    (∀ c ∈ D.Cand, ∀ c' ∈ D.Cand, c ≠ c' →
      (H.filter (fun R => c ∈ R ∧ c' ∈ R ∧ R.card = s)).card ≤ K) ↔ thin4fg_Bd D H 2 s K := by
  constructor
  · intro h B hB hcard
    obtain ⟨c, c', hne, rfl⟩ := Finset.card_eq_two.mp hcard
    unfold thin4fg_cnt
    rw [thin4fg_filter2]
    exact h c (hB (by simp)) c' (hB (by simp)) hne
  · intro h c hc c' hc' hne
    have hsub : ({c, c'} : Finset (ℤ × ℤ)) ⊆ D.Cand := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hc
      · rw [Finset.mem_singleton.mp hx]
        exact hc'
    have h1 := h {c, c'} hsub (Finset.card_pair hne)
    unfold thin4fg_cnt at h1
    rwa [thin4fg_filter2] at h1

/-- The form "for every three distinct candidates" is the bound for bases with three elements. -/
theorem thin4fg_bd_triple (D : StageData) (H : Finset (Finset (ℤ × ℤ))) (s K : ℕ) :
    (∀ c ∈ D.Cand, ∀ c' ∈ D.Cand, ∀ c'' ∈ D.Cand, c ≠ c' → c ≠ c'' → c' ≠ c'' →
      (H.filter (fun R => c ∈ R ∧ c' ∈ R ∧ c'' ∈ R ∧ R.card = s)).card ≤ K) ↔
      thin4fg_Bd D H 3 s K := by
  constructor
  · intro h B hB hcard
    obtain ⟨c, c', c'', h1, h2, h3, rfl⟩ := Finset.card_eq_three.mp hcard
    unfold thin4fg_cnt
    rw [thin4fg_filter3]
    exact h c (hB (by simp)) c' (hB (by simp)) c'' (hB (by simp)) h1 h2 h3
  · intro h c hc c' hc' c'' hc'' h1 h2 h3
    have hsub : ({c, c', c''} : Finset (ℤ × ℤ)) ⊆ D.Cand := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hc
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hc'
        · rw [Finset.mem_singleton.mp hx]
          exact hc''
    have h4 := h {c, c', c''} hsub (Finset.card_eq_three.mpr ⟨c, c', c'', h1, h2, h3, rfl⟩)
    unfold thin4fg_cnt at h4
    rwa [thin4fg_filter3] at h4

/-- A base with `b` elements is in at most one set with `b` elements. -/
theorem thin4fg_bd_top (D : StageData) (H : Finset (Finset (ℤ × ℤ))) (b : ℕ) :
    thin4fg_Bd D H b b 1 := by
  intro B _ hcard
  unfold thin4fg_cnt
  refine Finset.card_le_one.mpr fun R hR R' hR' => ?_
  rw [Finset.mem_filter] at hR hR'
  have e1 : B = R := Finset.eq_of_subset_of_card_le hR.2.1 (by rw [hR.2.2, hcard])
  have e2 : B = R' := Finset.eq_of_subset_of_card_le hR'.2.1 (by rw [hR'.2.2, hcard])
  rw [← e1, ← e2]

/- ## 3. The family of the rests, and one step of the covering argument -/

/-- The rests `R ∖ B` of the members of `H₀` with `s` elements that contain the base `B`. -/
def thin4fg_fam (D : StageData) (B : Finset (ℤ × ℤ)) (s : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (D.H0.filter (fun R => B ⊆ R ∧ R.card = s)).image (fun R => R \ B)

theorem thin4fg_fam_sub (D : StageData) (B : Finset (ℤ × ℤ)) (s : ℕ) :
    ∀ Q ∈ thin4fg_fam D B s, Q ⊆ D.Cand := by
  intro Q hQ
  obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hQ
  exact Finset.sdiff_subset.trans (H0_subset_Cand D (Finset.mem_filter.mp hR).1)

theorem thin4fg_fam_card (D : StageData) (B : Finset (ℤ × ℤ)) (s : ℕ) :
    ∀ Q ∈ thin4fg_fam D B s, Q.card = s - B.card := by
  intro Q hQ
  obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hQ
  have h := (Finset.mem_filter.mp hR).2
  have h2 := Finset.card_sdiff_add_card_eq_card h.1
  omega

/-- The count for one base `B`.  If there are no `t` pairwise disjoint kept rests, and every base
`B ∪ {x}` with a kept `x` is in at most `K` members of `H′`, then `B` is in at most
`(s - |B|)·(t - 1)·K` members of `H′` with `s` elements. -/
theorem thin4fg_count (D : StageData) (B Ω' : Finset (ℤ × ℤ)) (s t K : ℕ) (hBs : B.card < s)
    (hno : ¬ cover_Bad (thin4fg_fam D B s) Ω' t)
    (hK : ∀ x ∈ Ω', x ∉ B → thin4fg_cnt (D.H' Ω') (insert x B) s ≤ K) :
    thin4fg_cnt (D.H' Ω') B s ≤ (s - B.card) * (t - 1) * K := by
  obtain ⟨C, hCΩ, hCcard, hCmeet⟩ := cover_exists (thin4fg_fam D B s) Ω' (s - B.card) t
    (fun Q hQ => (thin4fg_fam_card D B s Q hQ).le) hno
  unfold thin4fg_cnt
  refine (cover_card_le _ (C \ B) K ?_ ?_).trans
    (Nat.mul_le_mul_right K ((Finset.card_le_card Finset.sdiff_subset).trans hCcard))
  · intro R hR
    rw [Finset.mem_filter] at hR
    obtain ⟨hRH, hBR, hRs⟩ := hR
    unfold StageData.H' at hRH
    rw [Finset.mem_filter] at hRH
    have hmem : R \ B ∈ thin4fg_fam D B s :=
      Finset.mem_image.mpr ⟨R, Finset.mem_filter.mpr ⟨hRH.1, hBR, hRs⟩, rfl⟩
    have hne : (R \ B).Nonempty := by
      rw [← Finset.card_pos, thin4fg_fam_card D B s _ hmem]
      omega
    obtain ⟨x, hxC, hxR⟩ := hCmeet (R \ B) hmem (Finset.sdiff_subset.trans hRH.2) hne
    rw [Finset.mem_sdiff] at hxR
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hxC, hxR.2⟩, hxR.1⟩
  · intro x hx
    rw [Finset.mem_sdiff] at hx
    refine le_trans (Finset.card_le_card ?_) (hK x (hCΩ hx.1) hx.2)
    intro R hR
    obtain ⟨hR1, hxR⟩ := Finset.mem_filter.mp hR
    obtain ⟨hRH, hBR, hRs⟩ := Finset.mem_filter.mp hR1
    exact Finset.mem_filter.mpr ⟨hRH, Finset.insert_subset hxR hBR, hRs⟩

/-- One step of the covering argument for all bases with `b` elements: from the bound `K` for the
bases with `b + 1` elements to the bound `e·(t - 1)·K` for the bases with `b` elements (members
with `b + e` elements), if no bad event occurs. -/
theorem thin4fg_step (D : StageData) (Ω' : Finset (ℤ × ℤ)) (hΩ : Ω' ⊆ D.Cand)
    (b e t K K' : ℕ) (he : 1 ≤ e)
    (hno : ∀ B ∈ D.Cand.powersetCard b, ¬ cover_Bad (thin4fg_fam D B (B.card + e)) Ω' t)
    (hprev : thin4fg_Bd D (D.H' Ω') (b + 1) (b + e) K) (hKK : e * (t - 1) * K ≤ K') :
    thin4fg_Bd D (D.H' Ω') b (b + e) K' := by
  intro B hB hcard
  subst hcard
  have hK : ∀ x ∈ Ω', x ∉ B → thin4fg_cnt (D.H' Ω') (insert x B) (B.card + e) ≤ K := by
    intro x hx hxB
    exact hprev (insert x B) (Finset.insert_subset (hΩ hx) hB) (Finset.card_insert_of_notMem hxB)
  have h := thin4fg_count D B Ω' (B.card + e) t K (by omega)
    (hno B (Finset.mem_powersetCard.mpr ⟨hB, rfl⟩)) hK
  rw [Nat.add_sub_cancel_left] at h
  exact h.trans hKK

/- ## 4. The probability of the bad event -/

/-- Tool (T2) for a family `S` of sets of `r` candidates: the probability that there are `t`
pairwise disjoint kept members is at most `(|S|·p^r)^t / t!`. -/
theorem thin4fg_prob (D : StageData) (θ : ℝ) (S : Finset (Finset (ℤ × ℤ))) (r t : ℕ)
    (hsub : ∀ Q ∈ S, Q ⊆ D.Cand) (hcard : ∀ Q ∈ S, Q.card = r) :
    (((D.thinLaw θ).probability (fun ω => cover_Bad S (D.kept ω) t) : ℝ≥0) : ℝ) ≤
      ((S.card : ℝ) * ((D.keepProb θ : ℝ≥0) : ℝ) ^ r) ^ t / (t.factorial : ℝ) := by
  have h1 := prob_disjoint_family_le (fun _ : {c // c ∈ D.Cand} => D.keepProb θ)
    (fun _ => min_le_left _ _) S
    (fun Q : Finset (ℤ × ℤ) => Q.subtype (fun c => c ∈ D.Cand)) t
  have hsum : ∑ j ∈ S, ∏ _i ∈ j.subtype (fun c => c ∈ D.Cand), ((D.keepProb θ : ℝ≥0) : ℝ) =
      (S.card : ℝ) * ((D.keepProb θ : ℝ≥0) : ℝ) ^ r := by
    have hj : ∀ j ∈ S, ∏ _i ∈ j.subtype (fun c => c ∈ D.Cand), ((D.keepProb θ : ℝ≥0) : ℝ) =
        ((D.keepProb θ : ℝ≥0) : ℝ) ^ r := by
      intro j hj
      rw [Finset.prod_const, Finset.card_subtype, Finset.filter_true_of_mem (hsub j hj),
        hcard j hj]
    rw [Finset.sum_congr rfl hj, Finset.sum_const, nsmul_eq_mul]
  have h2 : (((D.thinLaw θ).probability (fun ω => ∃ T ∈ S.powersetCard t,
      (T : Set (Finset (ℤ × ℤ))).PairwiseDisjoint
        (fun Q : Finset (ℤ × ℤ) => Q.subtype (fun c => c ∈ D.Cand)) ∧
      ∀ j ∈ T, j.subtype (fun c => c ∈ D.Cand) ⊆ selectedByBits ω) : ℝ≥0) : ℝ) ≤
      (∑ j ∈ S, ∏ _i ∈ j.subtype (fun c => c ∈ D.Cand), ((D.keepProb θ : ℝ≥0) : ℝ)) ^ t /
        (t.factorial : ℝ) := h1
  rw [hsum] at h2
  refine le_trans ?_ h2
  apply NNReal.coe_le_coe.mpr
  apply (D.thinLaw θ).probability_mono
  rintro ω ⟨U, hU, hdis, hkept⟩
  refine ⟨U, hU, ?_, ?_⟩
  · intro Q hQ Q' hQ' hne
    have hd : Disjoint Q Q' := hdis hQ hQ' hne
    show Disjoint (Q.subtype (fun c => c ∈ D.Cand)) (Q'.subtype (fun c => c ∈ D.Cand))
    rw [Finset.disjoint_left] at hd ⊢
    intro a ha ha'
    exact hd (Finset.mem_subtype.mp ha) (Finset.mem_subtype.mp ha')
  · intro Q hQ a ha
    obtain ⟨_, hω⟩ := thin_mem_kept.mp (hkept Q hQ (Finset.mem_subtype.mp ha))
    exact mem_selectedByBits_iff.mpr hω

/- ## 5. The numerical facts of a stage -/

/-- The facts on a stage that the items (f), (g) need (`N ≥ N*(C₁)`). -/
structure thin4fg_Facts (D : StageData) (θ : ℝ) : Prop where
  hN : (1280 : ℝ) ≤ (D.N : ℝ)
  hlog : 1 ≤ Real.log D.N
  hW : (0 : ℝ) < (D.W : ℝ)
  hWn : (D.Wn : ℝ) = (D.W : ℝ)
  hp : ((D.keepProb θ : ℝ≥0) : ℝ) = D.D0 θ / D.W
  hD0 : 0 < D.D0 θ
  hcand : (D.Cand.card : ℝ) ≤ 2 * (D.N : ℝ) ^ 5
  hm1 : 4096 * (D.n : ℝ) * ((D.keepProb θ : ℝ≥0) : ℝ) ≤ (D.N : ℝ) ^ (-(1 / 2) : ℝ)
  hm2 : 4096 * (D.n : ℝ) ^ 2 * (D.Wn : ℝ) * ((D.keepProb θ : ℝ≥0) : ℝ) ^ 2 ≤
    (D.N : ℝ) ^ (-(1 / 2) : ℝ)
  hCR : D.ClassRange

/-- The facts hold for `N ≥ N*(C₁)`, with `θ = 1/60`. -/
theorem thin4fg_facts (C₁ : ℝ) (hC : 0 < C₁) (σ : ℝ) :
    ∃ Nstar : ℕ, ∀ D : StageData, D.Hyp C₁ Nstar σ → thin4fg_Facts D (1 / 60) := by
  obtain ⟨N₁, hN₁⟩ := stageNumerics C₁ σ (1 / 60) hC (by norm_num) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := asymPowLog (8192 * 1.02 / C₁) 1 (1 / 60 - 2) (-(1 / 2)) 1 0 one_pos
    (by norm_num)
  obtain ⟨N₃, hN₃⟩ := asymPowLog (16384 * 1.02 / C₁) 1 (1 / 60 + 1 / 60 - 1) (-(1 / 2)) 1 0
    one_pos (by norm_num)
  refine ⟨max N₁ (max N₂ (max N₃ 1280)), fun D hD => ?_⟩
  have hge := hD.hN
  have hN2 : N₂ ≤ D.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hge
  have hN3 : N₃ ≤ D.N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hge
  have hN4 : 1280 ≤ D.N :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hge
  obtain ⟨-, hlog, -, heta, -, hn, hD0W, hkp⟩ := hN₁ D (hD.mono (le_max_left _ _))
  have a2 := hN₂ D.N hN2
  have a3 := hN₃ D.N hN3
  have hNr : (1280 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast hN4
  have hNpos : (0 : ℝ) < (D.N : ℝ) := by linarith
  have hD0 : 0 < D.D0 (1 / 60) := Real.rpow_pos_of_pos hNpos _
  have hWr : (0 : ℝ) < ((D.W : ℤ) : ℝ) := lt_of_lt_of_le hD0 hD0W
  have hW : 0 < D.W := by exact_mod_cast hWr
  have hWn := thin_Wn_cast D hW.le
  have hn' : (D.n : ℝ) ≤ 2 * (D.N : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ (D.n : ℝ) := Nat.cast_nonneg _
  have hnsq : (D.n : ℝ) ^ 2 ≤ 4 * (D.N : ℝ) ^ 2 := by nlinarith
  have hWle : ((D.W : ℤ) : ℝ) ≤ (D.N : ℝ) ^ 4 := by
    rw [asym_stage_W_cast]
    have hP : (D.P : ℝ) ≤ (D.N : ℝ) ^ 4 := by exact_mod_cast hD.hPhi
    linarith
  have hDW : 0 ≤ D.D0 (1 / 60) / D.W := (div_pos hD0 hWr).le
  simp only [Real.rpow_one, Real.rpow_zero, mul_one, one_mul] at a2 a3
  have hpow1 : (D.N : ℝ) ^ ((1 : ℝ) / 60 - 2) = D.D0 (1 / 60) / (D.N : ℝ) ^ 2 := by
    unfold StageData.D0
    rw [Real.rpow_sub hNpos, Real.rpow_two]
  have hpow2 : (D.N : ℝ) ^ ((1 : ℝ) / 60 + 1 / 60 - 1) =
      D.D0 (1 / 60) * D.D0 (1 / 60) / (D.N : ℝ) := by
    unfold StageData.D0
    rw [Real.rpow_sub hNpos, Real.rpow_add hNpos, Real.rpow_one]
  rw [hpow1] at a2
  rw [hpow2] at a3
  refine ⟨hNr, hlog, hWr, hWn, hkp, hD0, ?_, ?_, ?_, fun d hd => ⟨(hD.hI d hd).1, (hD.hI d hd).2.1⟩⟩
  · rw [thin_card_cand]
    push_cast
    rw [hWn]
    calc (D.n : ℝ) * ((D.W : ℤ) : ℝ) ≤ 2 * (D.N : ℝ) * (D.N : ℝ) ^ 4 :=
          mul_le_mul hn' hWle hWr.le (by positivity)
      _ = 2 * (D.N : ℝ) ^ 5 := by ring
  · rw [hkp]
    calc 4096 * (D.n : ℝ) * (D.D0 (1 / 60) / D.W)
        ≤ 4096 * (2 * (D.N : ℝ)) * (D.D0 (1 / 60) / D.W) :=
          mul_le_mul_of_nonneg_right (by linarith) hDW
      _ = 8192 * (D.D0 (1 / 60) / (D.N : ℝ) ^ 2) * ((D.N : ℝ) ^ 3 / D.W) := by
          field_simp
          ring
      _ ≤ 8192 * (D.D0 (1 / 60) / (D.N : ℝ) ^ 2) * (1.02 * Real.log D.N / C₁) :=
          mul_le_mul_of_nonneg_left heta (by positivity)
      _ = 8192 * 1.02 / C₁ * (D.D0 (1 / 60) / (D.N : ℝ) ^ 2) * Real.log D.N := by ring
      _ ≤ (D.N : ℝ) ^ (-(1 / 2) : ℝ) := a2
  · rw [hkp, hWn]
    calc 4096 * (D.n : ℝ) ^ 2 * ((D.W : ℤ) : ℝ) * (D.D0 (1 / 60) / D.W) ^ 2
        = (D.n : ℝ) ^ 2 * (4096 * D.D0 (1 / 60) ^ 2 / D.W) := by
          field_simp
      _ ≤ 4 * (D.N : ℝ) ^ 2 * (4096 * D.D0 (1 / 60) ^ 2 / D.W) :=
          mul_le_mul_of_nonneg_right hnsq (by positivity)
      _ = 16384 * (D.D0 (1 / 60) * D.D0 (1 / 60) / (D.N : ℝ)) * ((D.N : ℝ) ^ 3 / D.W) := by
          field_simp
          ring
      _ ≤ 16384 * (D.D0 (1 / 60) * D.D0 (1 / 60) / (D.N : ℝ)) * (1.02 * Real.log D.N / C₁) :=
          mul_le_mul_of_nonneg_left heta (by positivity)
      _ = 16384 * 1.02 / C₁ * (D.D0 (1 / 60) * D.D0 (1 / 60) / (D.N : ℝ)) * Real.log D.N := by
          ring
      _ ≤ (D.N : ℝ) ^ (-(1 / 2) : ℝ) := a3

/-- `C(n, k) ≤ n^k`. -/
theorem thin4fg_choose_le (n k : ℕ) : n.choose k ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc n.choose (k + 1) ≤ n.choose (k + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
      _ = n.choose k * (n - k) := Nat.choose_succ_right_eq n k
      _ ≤ n ^ k * n := Nat.mul_le_mul ih (Nat.sub_le n k)
      _ = n ^ (k + 1) := (pow_succ n k).symm

/-- The final numerical step: `m ≤ A·N^a` and `N ≥ 1280` give `m·N^{-(a+d+1)} ≤ A/1280`. -/
theorem thin4fg_num (N : ℝ) (hN : 1280 ≤ N) (a d : ℕ) (m A : ℝ) (hA : 0 ≤ A)
    (hm : m ≤ A * N ^ a) : m * (1 / N) ^ (a + d + 1) ≤ A / 1280 := by
  have hNpos : 0 < N := by linarith
  have h0 : 0 ≤ 1 / N := by positivity
  have h1 : 1 / N ≤ 1 / 1280 := by
    rw [div_le_div_iff₀ hNpos (by norm_num)]
    linarith
  have hd : (1 / N) ^ d ≤ 1 := pow_le_one₀ h0 (by linarith)
  have hNN : N * (1 / N) = 1 := by field_simp
  have e : A * N ^ a * (1 / N) ^ (a + d + 1) = A * ((1 / N) ^ d * (1 / N)) := by
    calc A * N ^ a * (1 / N) ^ (a + d + 1)
        = A * (N * (1 / N)) ^ a * ((1 / N) ^ d * (1 / N)) := by ring
      _ = A * ((1 / N) ^ d * (1 / N)) := by rw [hNN]; ring
  have h2 : (1 / N) ^ d * (1 / N) ≤ 1 * (1 / 1280) := mul_le_mul hd h1 h0 zero_le_one
  calc m * (1 / N) ^ (a + d + 1) ≤ A * N ^ a * (1 / N) ^ (a + d + 1) :=
        mul_le_mul_of_nonneg_right hm (pow_nonneg h0 _)
    _ = A * ((1 / N) ^ d * (1 / N)) := e
    _ ≤ A * (1 * (1 / 1280)) := mul_le_mul_of_nonneg_left h2 hA
    _ = A / 1280 := by ring

/-- The number of the bases with `a` or `b` elements (`a, b ≤ 3`) is at most `16·N^15`. -/
theorem thin4fg_index_card (D : StageData) (θ : ℝ) (F : thin4fg_Facts D θ) (a b : ℕ)
    (ha : a ≤ 3) (hb : b ≤ 3) :
    (((D.Cand.powersetCard a ∪ D.Cand.powersetCard b).card : ℕ) : ℝ) ≤ 16 * (D.N : ℝ) ^ 15 := by
  have hNr := F.hN
  have hQ1 : (1 : ℝ) ≤ 2 * (D.N : ℝ) ^ 5 := by
    have h : (1 : ℝ) ≤ (D.N : ℝ) ^ 5 := one_le_pow₀ (by linarith)
    linarith
  have hc0 : (0 : ℝ) ≤ (D.Cand.card : ℝ) := Nat.cast_nonneg _
  have hpow : ∀ k : ℕ, k ≤ 3 →
      (((D.Cand.powersetCard k).card : ℕ) : ℝ) ≤ (2 * (D.N : ℝ) ^ 5) ^ 3 := by
    intro k hk
    rw [Finset.card_powersetCard]
    calc ((D.Cand.card.choose k : ℕ) : ℝ) ≤ ((D.Cand.card ^ k : ℕ) : ℝ) := by
          exact_mod_cast thin4fg_choose_le _ _
      _ = (D.Cand.card : ℝ) ^ k := Nat.cast_pow _ _
      _ ≤ (2 * (D.N : ℝ) ^ 5) ^ k := pow_le_pow_left₀ hc0 F.hcand k
      _ ≤ (2 * (D.N : ℝ) ^ 5) ^ 3 := pow_le_pow_right₀ hQ1 hk
  have h1 : (((D.Cand.powersetCard a ∪ D.Cand.powersetCard b).card : ℕ) : ℝ) ≤
      ((D.Cand.powersetCard a).card : ℝ) + ((D.Cand.powersetCard b).card : ℝ) := by
    exact_mod_cast Finset.card_union_le _ _
  have h2 := hpow a ha
  have h3 := hpow b hb
  have e : (2 * (D.N : ℝ) ^ 5) ^ 3 = 8 * (D.N : ℝ) ^ 15 := by ring
  linarith

/- ## 6. The bad events with a fixed number `t ≥ 100` -/

/-- One base: if the mean of the family of the rests is at most `N^{-1/2}`, then the bad event
with `t ≥ 100` has probability at most `N^{-50}`. -/
theorem thin4fg_prob_small (D : StageData) (θ : ℝ) (F : thin4fg_Facts D θ)
    (B : Finset (ℤ × ℤ)) (s t : ℕ) (ht : 100 ≤ t)
    (hM : (thin4fg_cnt D.H0 B s : ℝ) * ((D.keepProb θ : ℝ≥0) : ℝ) ^ (s - B.card) ≤
      (D.N : ℝ) ^ (-(1 / 2) : ℝ)) :
    (((D.thinLaw θ).probability
        (fun ω => cover_Bad (thin4fg_fam D B s) (D.kept ω) t) : ℝ≥0) : ℝ) ≤
      (1 / (D.N : ℝ)) ^ 50 := by
  have hNr := F.hN
  have hNpos : (0 : ℝ) < (D.N : ℝ) := by linarith
  have h := thin4fg_prob D θ (thin4fg_fam D B s) (s - B.card) t (thin4fg_fam_sub D B s)
    (thin4fg_fam_card D B s)
  have hp0 : (0 : ℝ) ≤ ((D.keepProb θ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hcardle : ((thin4fg_fam D B s).card : ℝ) ≤ (thin4fg_cnt D.H0 B s : ℝ) := by
    unfold thin4fg_fam thin4fg_cnt
    exact_mod_cast Finset.card_image_le
  have hy0 : 0 ≤ ((thin4fg_fam D B s).card : ℝ) * ((D.keepProb θ : ℝ≥0) : ℝ) ^ (s - B.card) :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)
  have hyq : ((thin4fg_fam D B s).card : ℝ) * ((D.keepProb θ : ℝ≥0) : ℝ) ^ (s - B.card) ≤
      (D.N : ℝ) ^ (-(1 / 2) : ℝ) :=
    (mul_le_mul_of_nonneg_right hcardle (pow_nonneg hp0 _)).trans hM
  have hq1 : (D.N : ℝ) ^ (-(1 / 2) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hq0 : 0 ≤ (D.N : ℝ) ^ (-(1 / 2) : ℝ) := (Real.rpow_pos_of_pos hNpos _).le
  have hq2 : ((D.N : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = 1 / (D.N : ℝ) := by
    rw [pow_two, ← Real.rpow_add hNpos, show (-(1 / 2) : ℝ) + -(1 / 2) = -1 by norm_num,
      Real.rpow_neg_one, one_div]
  have hfact : (1 : ℝ) ≤ (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  calc (((D.thinLaw θ).probability
        (fun ω => cover_Bad (thin4fg_fam D B s) (D.kept ω) t) : ℝ≥0) : ℝ)
      ≤ (((thin4fg_fam D B s).card : ℝ) * ((D.keepProb θ : ℝ≥0) : ℝ) ^ (s - B.card)) ^ t /
          (t.factorial : ℝ) := h
    _ ≤ (((thin4fg_fam D B s).card : ℝ) * ((D.keepProb θ : ℝ≥0) : ℝ) ^ (s - B.card)) ^ t :=
        div_le_self (pow_nonneg hy0 _) hfact
    _ ≤ ((D.N : ℝ) ^ (-(1 / 2) : ℝ)) ^ t := pow_le_pow_left₀ hy0 hyq t
    _ ≤ ((D.N : ℝ) ^ (-(1 / 2) : ℝ)) ^ 100 := pow_le_pow_of_le_one hq0 hq1 ht
    _ = (((D.N : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2) ^ 50 := by rw [← pow_mul]
    _ = (1 / (D.N : ℝ)) ^ 50 := by rw [hq2]

/-- The sum of the probabilities of the bad events over all bases with `a` or `b` elements
(`a, b ≤ 3`, members with `|B| + e` elements, `t ≥ 100`) is at most `1/80`. -/
theorem thin4fg_sum_le (D : StageData) (θ : ℝ) (F : thin4fg_Facts D θ) (a b e t : ℕ)
    (ha : a ≤ 3) (hb : b ≤ 3) (ht : 100 ≤ t)
    (hterm : ∀ B : Finset (ℤ × ℤ), B ⊆ D.Cand → (B.card = a ∨ B.card = b) →
      (thin4fg_cnt D.H0 B (B.card + e) : ℝ) * ((D.keepProb θ : ℝ≥0) : ℝ) ^ e ≤
        (D.N : ℝ) ^ (-(1 / 2) : ℝ)) :
    ∑ B ∈ D.Cand.powersetCard a ∪ D.Cand.powersetCard b,
      (((D.thinLaw θ).probability
        (fun ω => cover_Bad (thin4fg_fam D B (B.card + e)) (D.kept ω) t) : ℝ≥0) : ℝ) ≤ 1 / 80 := by
  have hterm' : ∀ B ∈ D.Cand.powersetCard a ∪ D.Cand.powersetCard b,
      (((D.thinLaw θ).probability
        (fun ω => cover_Bad (thin4fg_fam D B (B.card + e)) (D.kept ω) t) : ℝ≥0) : ℝ) ≤
        (1 / (D.N : ℝ)) ^ 50 := by
    intro B hB
    have hB' : B ⊆ D.Cand ∧ (B.card = a ∨ B.card = b) := by
      rcases Finset.mem_union.mp hB with h | h
      · exact ⟨(Finset.mem_powersetCard.mp h).1, Or.inl (Finset.mem_powersetCard.mp h).2⟩
      · exact ⟨(Finset.mem_powersetCard.mp h).1, Or.inr (Finset.mem_powersetCard.mp h).2⟩
    apply thin4fg_prob_small D θ F B (B.card + e) t ht
    rw [Nat.add_sub_cancel_left]
    exact hterm B hB'.1 hB'.2
  refine (Finset.sum_le_sum hterm').trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := thin4fg_index_card D θ F a b ha hb
  have h : (((D.Cand.powersetCard a ∪ D.Cand.powersetCard b).card : ℕ) : ℝ) *
      (1 / (D.N : ℝ)) ^ 50 ≤ 16 / 1280 :=
    thin4fg_num (D.N : ℝ) F.hN 15 34 _ 16 (by norm_num) hcard
  calc _ ≤ (16 : ℝ) / 1280 := h
    _ = 1 / 80 := by norm_num

/-- A family with at most `4096·n` members and rests with one element has mean `≤ N^{-1/2}`. -/
theorem thin4fg_term1 (D : StageData) (θ : ℝ) (F : thin4fg_Facts D θ) (x : ℕ)
    (hx : x ≤ 4096 * D.n) :
    (x : ℝ) * ((D.keepProb θ : ℝ≥0) : ℝ) ^ 1 ≤ (D.N : ℝ) ^ (-(1 / 2) : ℝ) := by
  have hx' : (x : ℝ) ≤ 4096 * (D.n : ℝ) := by exact_mod_cast hx
  rw [pow_one]
  exact (mul_le_mul_of_nonneg_right hx' (NNReal.coe_nonneg _)).trans F.hm1

/-- A family with at most `4096·n²·W` members and rests with two elements has mean
`≤ N^{-1/2}`. -/
theorem thin4fg_term2 (D : StageData) (θ : ℝ) (F : thin4fg_Facts D θ) (x : ℕ)
    (hx : x ≤ 4096 * D.n ^ 2 * D.Wn) :
    (x : ℝ) * ((D.keepProb θ : ℝ≥0) : ℝ) ^ 2 ≤ (D.N : ℝ) ^ (-(1 / 2) : ℝ) := by
  have hx' : (x : ℝ) ≤ 4096 * (D.n : ℝ) ^ 2 * (D.Wn : ℝ) := by exact_mod_cast hx
  exact (mul_le_mul_of_nonneg_right hx' (pow_nonneg (NNReal.coe_nonneg _) 2)).trans F.hm2

/- ## 7. Lemma 4(f) -/

/-- **Lemma 4(f), first half** (PAPER_G §4): two candidates are in at most 100 triples of `H′`,
three candidates are in at most 100 quadruples of `H′`; failure probability at most `1/80`. -/
theorem lemma4f3 : Lemma4f3 paperThin (6 / 5) := by
  apply thinItem_of_bad_events
  intro C₁ hC
  obtain ⟨Nstar, hfacts⟩ := thin4fg_facts C₁ hC (6 / 5)
  refine ⟨Nstar, fun D hD _ => ?_⟩
  have F : thin4fg_Facts D paperThin.θ := hfacts D hD
  refine ⟨Finset (ℤ × ℤ), D.Cand.powersetCard 2 ∪ D.Cand.powersetCard 3,
    fun B ω => cover_Bad (thin4fg_fam D B (B.card + 1)) (D.kept ω) 101, ?_, ?_⟩
  · intro ω hω
    by_contra hno
    have hno' : ∀ B ∈ D.Cand.powersetCard 2 ∪ D.Cand.powersetCard 3,
        ¬ cover_Bad (thin4fg_fam D B (B.card + 1)) (D.kept ω) 101 :=
      fun B hB hbad => hno ⟨B, hB, hbad⟩
    apply hω
    have hΩ := thin_kept_subset D ω
    constructor
    · exact (thin4fg_bd_pair D (D.H' (D.kept ω)) 3 100).mpr
        (thin4fg_step D (D.kept ω) hΩ 2 1 101 1 100 le_rfl
          (fun B hB => hno' B (Finset.mem_union_left _ hB)) (thin4fg_bd_top D _ 3) (by norm_num))
    · exact (thin4fg_bd_triple D (D.H' (D.kept ω)) 4 100).mpr
        (thin4fg_step D (D.kept ω) hΩ 3 1 101 1 100 le_rfl
          (fun B hB => hno' B (Finset.mem_union_right _ hB)) (thin4fg_bd_top D _ 4) (by norm_num))
  · apply thin4fg_sum_le D paperThin.θ F 2 3 1 101 (by norm_num) (by norm_num) (by norm_num)
    intro B hB hc
    rcases hc with hc | hc
    · rw [hc]
      exact thin4fg_term1 D _ F _
        (((thin4fg_bd_pair D D.H0 3 (K_tri * D.n)).mp (h0Triples D F.hCR).2 B hB hc).trans
          (Nat.mul_le_mul_right _ (by unfold K_tri; norm_num)))
    · rw [hc]
      exact thin4fg_term1 D _ F _
        ((thin4fg_bd_triple D D.H0 4 (K_quad * D.n)).mp (h0Quads D F.hCR).2.2 B hB hc)

/-- **Lemma 4(f), second half** (PAPER_G §4): on the event of the first half, two candidates are
in at most `2·10⁴` quadruples of `H′`, and a candidate is in at most `2·10⁴` triples of `H′`;
failure probability at most `1/80`. -/
theorem lemma4f2 : Lemma4f2 paperThin (6 / 5) := by
  apply thinItem_of_bad_events
  intro C₁ hC
  obtain ⟨Nstar, hfacts⟩ := thin4fg_facts C₁ hC (6 / 5)
  refine ⟨Nstar, fun D hD _ => ?_⟩
  have F : thin4fg_Facts D paperThin.θ := hfacts D hD
  refine ⟨Finset (ℤ × ℤ), D.Cand.powersetCard 2 ∪ D.Cand.powersetCard 1,
    fun B ω => cover_Bad (thin4fg_fam D B (B.card + 2)) (D.kept ω) 100, ?_, ?_⟩
  · intro ω hω
    by_contra hno
    have hno' : ∀ B ∈ D.Cand.powersetCard 2 ∪ D.Cand.powersetCard 1,
        ¬ cover_Bad (thin4fg_fam D B (B.card + 2)) (D.kept ω) 100 :=
      fun B hB hbad => hno ⟨B, hB, hbad⟩
    apply hω
    intro hT2 hQ3
    have hΩ := thin_kept_subset D ω
    have b23 := (thin4fg_bd_pair D (D.H' (D.kept ω)) 3 100).mp hT2
    have b34 := (thin4fg_bd_triple D (D.H' (D.kept ω)) 4 100).mp hQ3
    constructor
    · exact (thin4fg_bd_pair D (D.H' (D.kept ω)) 4 20000).mpr
        (thin4fg_step D (D.kept ω) hΩ 2 2 100 100 20000 (by norm_num)
          (fun B hB => hno' B (Finset.mem_union_left _ hB)) b34 (by norm_num))
    · exact (thin4fg_bd_single D (D.H' (D.kept ω)) 3 20000).mpr
        (thin4fg_step D (D.kept ω) hΩ 1 2 100 100 20000 (by norm_num)
          (fun B hB => hno' B (Finset.mem_union_right _ hB)) b23 (by norm_num))
  · apply thin4fg_sum_le D paperThin.θ F 2 1 2 100 (by norm_num) (by norm_num) le_rfl
    intro B hB hc
    rcases hc with hc | hc
    · rw [hc]
      exact thin4fg_term2 D _ F _
        ((thin4fg_bd_pair D D.H0 4 (K_quad * D.n ^ 2 * D.Wn)).mp (h0Quads D F.hCR).2.1 B hB hc)
    · rw [hc]
      exact thin4fg_term2 D _ F _
        (((thin4fg_bd_single D D.H0 3 (K_tri * D.n ^ 2 * D.Wn)).mp (h0Triples D F.hCR).1 B hB
          hc).trans
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold K_tri; norm_num))))

/- ## 8. Lemma 4(g) -/

/-- **Lemma 4(g)** (PAPER_G §4): on the event "two candidates are in at most `2·10⁴` quadruples of
`H′`", a candidate is in at most `6·10⁴·(e²·8n³D₀³/W + 40·log N)` quadruples of `H′`; failure
probability at most `1/40`. -/
theorem lemma4g : Lemma4g paperThin (6 / 5) := by
  apply thinItem_of_bad_events
  intro C₁ hC
  obtain ⟨Nstar, hfacts⟩ := thin4fg_facts C₁ hC (6 / 5)
  refine ⟨Nstar, fun D hD _ => ?_⟩
  have F : thin4fg_Facts D paperThin.θ := hfacts D hD
  have hNr := F.hN
  have hNpos : (0 : ℝ) < (D.N : ℝ) := by linarith
  have hD0 := F.hD0
  have hWr := F.hW
  have hlog := F.hlog
  have hn0 : (0 : ℝ) ≤ (D.n : ℝ) := Nat.cast_nonneg _
  have hμ0 : 0 ≤ 8 * (D.n : ℝ) ^ 3 * D.D0 paperThin.θ ^ 3 / D.W := by positivity
  have hexp : (0 : ℝ) ≤ Real.exp 2 := (Real.exp_pos 2).le
  set t4 : ℝ := Real.exp 2 * 8 * (D.n : ℝ) ^ 3 * D.D0 paperThin.θ ^ 3 / D.W +
    40 * Real.log D.N with ht4
  have hμt : Real.exp 2 * (8 * (D.n : ℝ) ^ 3 * D.D0 paperThin.θ ^ 3 / D.W) + 40 * Real.log D.N =
      t4 := by
    rw [ht4]
    ring
  have ht4lo : 40 * Real.log D.N ≤ t4 := by
    have := mul_nonneg hexp hμ0
    linarith
  have ht4pos : 0 < t4 := by linarith
  refine ⟨Finset (ℤ × ℤ), D.Cand.powersetCard 1,
    fun B ω => cover_Bad (thin4fg_fam D B (B.card + 3)) (D.kept ω) ⌈t4⌉₊, ?_, ?_⟩
  · intro ω hω
    by_contra hno
    have hno' : ∀ B ∈ D.Cand.powersetCard 1,
        ¬ cover_Bad (thin4fg_fam D B (B.card + 3)) (D.kept ω) ⌈t4⌉₊ :=
      fun B hB hbad => hno ⟨B, hB, hbad⟩
    apply hω
    intro hQ2
    have b24 := (thin4fg_bd_pair D (D.H' (D.kept ω)) 4 20000).mp hQ2
    have b14 := thin4fg_step D (D.kept ω) (thin_kept_subset D ω) 1 3 ⌈t4⌉₊ 20000
      (3 * (⌈t4⌉₊ - 1) * 20000) (by norm_num) hno' b24 le_rfl
    have h1 := (thin4fg_bd_single D (D.H' (D.kept ω)) 4 (3 * (⌈t4⌉₊ - 1) * 20000)).mpr b14
    intro c hc
    have h2 := h1 c hc
    have h3 : ((((D.H' (D.kept ω)).filter (fun R => c ∈ R ∧ R.card = 4)).card : ℕ) : ℝ) ≤
        3 * ((⌈t4⌉₊ - 1 : ℕ) : ℝ) * 20000 := by exact_mod_cast h2
    have hceil : ((⌈t4⌉₊ - 1 : ℕ) : ℝ) ≤ t4 := by
      have h5 := Nat.ceil_lt_add_one ht4pos.le
      have h6 : 1 ≤ ⌈t4⌉₊ := Nat.one_le_ceil_iff.mpr ht4pos
      rw [Nat.cast_sub h6]
      push_cast
      linarith
    show ((((D.H' (D.kept ω)).filter (fun R => c ∈ R ∧ R.card = 4)).card : ℕ) : ℝ) ≤
      (60000 : ℝ) * t4
    linarith
  · have hterm : ∀ B ∈ D.Cand.powersetCard 1,
        (((D.thinLaw paperThin.θ).probability
          (fun ω => cover_Bad (thin4fg_fam D B (B.card + 3)) (D.kept ω) ⌈t4⌉₊) : ℝ≥0) : ℝ) ≤
          (1 / (D.N : ℝ)) ^ 40 := by
      intro B hB
      obtain ⟨hBs, hBc⟩ := Finset.mem_powersetCard.mp hB
      have h := thin4fg_prob D paperThin.θ (thin4fg_fam D B (B.card + 3)) (B.card + 3 - B.card)
        ⌈t4⌉₊ (thin4fg_fam_sub D B _) (thin4fg_fam_card D B _)
      rw [Nat.add_sub_cancel_left] at h
      have hcnt : thin4fg_cnt D.H0 B (B.card + 3) ≤ 8 * D.n ^ 3 * D.Wn ^ 2 := by
        rw [hBc]
        exact (thin4fg_bd_single D D.H0 4 _).mp (h0Quads D F.hCR).1 B hBs hBc
      have hfam : ((thin4fg_fam D B (B.card + 3)).card : ℝ) ≤
          8 * (D.n : ℝ) ^ 3 * (D.W : ℝ) ^ 2 := by
        have h1 : (thin4fg_fam D B (B.card + 3)).card ≤ 8 * D.n ^ 3 * D.Wn ^ 2 :=
          Finset.card_image_le.trans hcnt
        have h2 : ((thin4fg_fam D B (B.card + 3)).card : ℝ) ≤
            ((8 * D.n ^ 3 * D.Wn ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h2
        rw [F.hWn] at h2
        exact h2
      have hp0 : (0 : ℝ) ≤ ((D.keepProb paperThin.θ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      have hy0 : 0 ≤ ((thin4fg_fam D B (B.card + 3)).card : ℝ) *
          ((D.keepProb paperThin.θ : ℝ≥0) : ℝ) ^ 3 :=
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)
      have hy : ((thin4fg_fam D B (B.card + 3)).card : ℝ) *
          ((D.keepProb paperThin.θ : ℝ≥0) : ℝ) ^ 3 ≤
          8 * (D.n : ℝ) ^ 3 * D.D0 paperThin.θ ^ 3 / D.W := by
        rw [F.hp]
        calc ((thin4fg_fam D B (B.card + 3)).card : ℝ) * (D.D0 paperThin.θ / D.W) ^ 3
            ≤ 8 * (D.n : ℝ) ^ 3 * (D.W : ℝ) ^ 2 * (D.D0 paperThin.θ / D.W) ^ 3 :=
              mul_le_mul_of_nonneg_right hfam (by positivity)
          _ = 8 * (D.n : ℝ) ^ 3 * D.D0 paperThin.θ ^ 3 / D.W := by
              field_simp
      have hceil : t4 ≤ (⌈t4⌉₊ : ℝ) := Nat.le_ceil t4
      have htail := lemT_tail (8 * (D.n : ℝ) ^ 3 * D.D0 paperThin.θ ^ 3 / D.W)
        (40 * Real.log D.N) ⌈t4⌉₊ hμ0 (by linarith) (by linarith)
      have hexp40 : Real.exp (-(40 * Real.log (D.N : ℝ))) = (1 / (D.N : ℝ)) ^ 40 := by
        rw [show -(40 * Real.log (D.N : ℝ)) = ((40 : ℕ) : ℝ) * (-Real.log (D.N : ℝ)) by
          push_cast; ring, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hNpos, one_div]
      calc (((D.thinLaw paperThin.θ).probability
            (fun ω => cover_Bad (thin4fg_fam D B (B.card + 3)) (D.kept ω) ⌈t4⌉₊) : ℝ≥0) : ℝ)
          ≤ (((thin4fg_fam D B (B.card + 3)).card : ℝ) *
              ((D.keepProb paperThin.θ : ℝ≥0) : ℝ) ^ 3) ^ ⌈t4⌉₊ / (⌈t4⌉₊.factorial : ℝ) := h
        _ ≤ (8 * (D.n : ℝ) ^ 3 * D.D0 paperThin.θ ^ 3 / D.W) ^ ⌈t4⌉₊ /
              (⌈t4⌉₊.factorial : ℝ) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ hy0 hy _) (Nat.cast_nonneg _)
        _ ≤ Real.exp (-(40 * Real.log (D.N : ℝ))) := htail
        _ = (1 / (D.N : ℝ)) ^ 40 := hexp40
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Nat.choose_one_right]
    have h : (D.Cand.card : ℝ) * (1 / (D.N : ℝ)) ^ 40 ≤ 2 / 1280 :=
      thin4fg_num (D.N : ℝ) F.hN 5 34 _ 2 (by norm_num) F.hcand
    calc _ ≤ (2 : ℝ) / 1280 := h
      _ ≤ 1 / 40 := by norm_num

end Erdos1194Log
