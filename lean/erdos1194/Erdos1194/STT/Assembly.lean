import Erdos1194.STT.Statements

/-!
# Erdős 1194, upper side: the assembly of the Star Transversal Theorem (STT_PROOF §3.1, §3.4, §8)

Proved here (no `sorry`):

* `trim`, `trim_good`, `trim_trimmed`, `trim_degBound`: the trimmed system and Lemma D1 (§3.1);
* `State.res_card`: Lemma D2 (§3.2); `State.sum_res_weight_le`: the weight of the residues (§8);
* `initState_isState`: the initial state (§3.4);
* `finish`: the case `ω ≤ 1/8` (§8), from the counting finish;
* `exists_states`: the induction over the rounds;
* `starTransversal_of`: `STT.RoundLemma → STT.ScheduleLemma → CountingFinish → StarTransversalTheorem`
  (the statements of version 3, with `[Nonempty V]`).
-/

namespace Erdos1194Log
namespace STT

open Finset

variable {V K : Type} [DecidableEq V] [DecidableEq K]

/- ## 1. The trimmed system and Lemma D1 -/

/-- The trimmed system: the candidates of the lists `L0 d`, `d ∈ classes`, and the conflicts
inside them. -/
def trim (S : StarSystem V K) (L0 : K → Finset V) : StarSystem V K where
  cl := S.cl
  cand := S.classes.biUnion L0 ∩ S.cand
  classes := S.classes
  conf := S.conf.filter (fun R => R ⊆ S.classes.biUnion L0)
  conf_sub := fun R hR => subset_inter (mem_filter.mp hR).2 (S.conf_sub R (mem_filter.mp hR).1)
  conf_card := fun R hR => S.conf_card R (mem_filter.mp hR).1
  conf_inj := fun R hR => S.conf_inj R (mem_filter.mp hR).1

theorem mem_trim_cand {S : StarSystem V K} {L0 : K → Finset V}
    (hL0 : ∀ d ∈ S.classes, L0 d ⊆ S.list d) {c : V} :
    c ∈ (trim S L0).cand ↔ S.cl c ∈ S.classes ∧ c ∈ L0 (S.cl c) := by
  simp only [trim, mem_inter, mem_biUnion]
  constructor
  · rintro ⟨⟨d, hd, hc⟩, -⟩
    have h := (mem_filter.mp (hL0 d hd hc)).2
    rw [h]
    exact ⟨hd, hc⟩
  · rintro ⟨hd, hc⟩
    exact ⟨⟨_, hd, hc⟩, (mem_filter.mp (hL0 _ hd hc)).1⟩

theorem trim_list {S : StarSystem V K} {L0 : K → Finset V}
    (hL0 : ∀ d ∈ S.classes, L0 d ⊆ S.list d) {d : K} (hd : d ∈ S.classes) :
    (trim S L0).list d = L0 d := by
  ext c
  rw [StarSystem.list, mem_filter, mem_trim_cand hL0]
  constructor
  · rintro ⟨⟨-, hc⟩, h⟩
    have h' : S.cl c = d := h
    rw [h'] at hc
    exact hc
  · intro hc
    have h : S.cl c = d := (mem_filter.mp (hL0 d hd hc)).2
    refine ⟨?_, h⟩
    rw [h]
    exact ⟨hd, hc⟩

/-- Lemma D1: a good transversal of the trimmed system is a good transversal of `S`. -/
theorem trim_good {S : StarSystem V K} {L0 : K → Finset V}
    (hL0 : ∀ d ∈ S.classes, L0 d ⊆ S.list d) {s : K → V}
    (hs : (trim S L0).IsGoodTransversal s) : S.IsGoodTransversal s := by
  refine ⟨fun d hd => ?_, fun R hR hsub => ?_⟩
  · have h := hs.1 d hd
    rw [trim_list hL0 hd] at h
    exact hL0 d hd h
  · refine hs.2 R (mem_filter.mpr ⟨hR, fun x hx => ?_⟩) hsub
    obtain ⟨d, hd, rfl⟩ := mem_image.mp (hsub hx)
    have h := hs.1 d hd
    rw [trim_list hL0 hd] at h
    exact mem_biUnion.mpr ⟨d, hd, h⟩

/-- The trimmed system inherits (Q0), (Q2), (Q3), (Q4); its lists have exactly `ℓ` members. -/
theorem trim_trimmed {S : StarSystem V K} {L0 : K → Finset V} {k a k' a' ℓ₀ ℓ : ℕ} {α : ℝ}
    (hL0 : ∀ d ∈ S.classes, L0 d ⊆ S.list d) (hcard : ∀ d ∈ S.classes, (L0 d).card = ℓ)
    (hA : S.Admissible k a α ℓ₀ ℓ) (hk : k ≤ k') (ha : a ≤ a') (hℓ : 1 ≤ ℓ) :
    Trimmed (trim S L0) k' a' ℓ := by
  obtain ⟨-, h0, -, -, h2, h3, h4⟩ := hA
  have hsub : (trim S L0).cand ⊆ S.cand := inter_subset_right
  refine ⟨h0.trans (Nat.pow_le_pow_right hℓ ha), fun d hd => ?_, fun c hc => ?_,
    fun T hT hT2 => ?_, fun c hc f => ?_, fun c₁ hc₁ c₂ hc₂ hne => ?_⟩
  · have hd' : d ∈ S.classes := hd
    rw [trim_list hL0 hd']
    exact hcard d hd'
  · exact ((mem_trim_cand hL0).mp hc).1
  · refine le_trans (card_le_card ?_) ((h2 T (hT.trans hsub) hT2).trans hk)
    exact filter_subset_filter _ (filter_subset _ _)
  · refine le_trans (card_le_card ?_) ((h3 c (hsub hc) f).trans hk)
    exact filter_subset_filter _ (filter_subset _ _)
  · refine le_trans (card_le_card ?_) ((h4 c₁ (hsub hc₁) c₂ (hsub hc₂) hne).trans hk)
    intro x hx
    obtain ⟨hx0, hx1, hx2, ⟨R, hR, hR'⟩, ⟨R', hR2, hR2'⟩⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hsub hx0, hx1, hx2, ⟨R, (mem_filter.mp hR).1, hR'⟩,
      ⟨R', (mem_filter.mp hR2).1, hR2'⟩⟩

/-- The trimmed system inherits the degree part of (Q1). -/
theorem trim_degBound {S : StarSystem V K} {L0 : K → Finset V} {k a ℓ₀ ℓ : ℕ}
    (hA : S.Admissible k a alpha ℓ₀ ℓ) : DegBound (trim S L0) ℓ := by
  intro c hc j hj2 hj4
  have hsub : (trim S L0).cand ⊆ S.cand := inter_subset_right
  refine le_trans ?_ (hA.2.2.2.1 c (hsub hc) j hj2 hj4)
  have h : (trim S L0).deg j c ≤ S.deg j c :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  exact_mod_cast h

/- ## 2. Lemma D2 and the weight of the residues -/

namespace State

variable (S : StarSystem V K) (X : State V K)

theorem mem_live {R : Finset V} : R ∈ X.live S ↔ R ∈ S.conf ∧ X.res S R ⊆ X.listed :=
  mem_filter

theorem res_subset (R : Finset V) : X.res S R ⊆ R := sdiff_subset

/-- Lemma D2: the residue of a live conflict has 2, 3 or 4 members. -/
theorem res_card (h1 : X.J1 S) (h2 : X.J2 S) {R : Finset V} (hR : R ∈ X.live S) :
    2 ≤ (X.res S R).card ∧ (X.res S R).card ≤ 4 := by
  obtain ⟨hRc, hRl⟩ := (X.mem_live S).mp hR
  refine ⟨?_, (card_le_card (X.res_subset S R)).trans (S.conf_card R hRc).2⟩
  by_contra hlt
  have hle : (X.res S R).card ≤ 1 := by omega
  rcases Nat.eq_zero_or_pos (X.res S R).card with h0 | hpos
  · have hemp : R \ X.M S = ∅ := card_eq_zero.mp h0
    exact h1 R hRc (sdiff_eq_empty_iff_subset.mp hemp)
  · have hone : (X.res S R).card = 1 := by omega
    obtain ⟨c, hc⟩ := card_eq_one.mp hone
    have hcmem : c ∈ X.res S R := by rw [hc]; exact mem_singleton_self c
    refine h2 R hRc c (hRl hcmem) (X.res_subset S R hcmem) (fun x hx => ?_)
    obtain ⟨hxR, hxc⟩ := mem_sdiff.mp hx
    by_contra hxM
    have hxres : x ∈ X.res S R := mem_sdiff.mpr ⟨hxR, hxM⟩
    rw [hc] at hxres
    exact hxc hxres

/-- The members of a residue are in pairwise different classes. -/
theorem res_injOn {R : Finset V} (hR : R ∈ X.live S) :
    Set.InjOn S.cl (X.res S R : Set V) :=
  (S.conf_inj R ((X.mem_live S).mp hR).1).mono (by exact_mod_cast X.res_subset S R)

/-- The sum of `(2/λ)^(|res R| - 1)` over the live conflicts with `c` in the residue is
`2·d₂/λ + 4·d₃/λ² + 8·d₄/λ³`. -/
theorem sum_res_weight (h1 : X.J1 S) (h2 : X.J2 S) (c : V) :
    ∑ R ∈ (X.live S).filter (fun R => c ∈ X.res S R),
        (2 / (X.lam : ℝ)) ^ ((X.res S R).card - 1) =
      (X.d S 2 c : ℝ) * (2 / (X.lam : ℝ)) ^ 1 + (X.d S 3 c : ℝ) * (2 / (X.lam : ℝ)) ^ 2 +
        (X.d S 4 c : ℝ) * (2 / (X.lam : ℝ)) ^ 3 := by
  have hmaps : ∀ R ∈ (X.live S).filter (fun R => c ∈ X.res S R),
      (X.res S R).card ∈ ({2, 3, 4} : Finset ℕ) := by
    intro R hR
    have h := X.res_card S h1 h2 (mem_filter.mp hR).1
    have : (X.res S R).card = 2 ∨ (X.res S R).card = 3 ∨ (X.res S R).card = 4 := by omega
    simpa using this
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hinner : ∀ j : ℕ,
      ∑ R ∈ ((X.live S).filter (fun R => c ∈ X.res S R)).filter (fun R => (X.res S R).card = j),
        (2 / (X.lam : ℝ)) ^ ((X.res S R).card - 1) =
      (X.d S j c : ℝ) * (2 / (X.lam : ℝ)) ^ (j - 1) := by
    intro j
    rw [filter_filter]
    have hcongr : ∀ R ∈ (X.live S).filter (fun R => c ∈ X.res S R ∧ (X.res S R).card = j),
        (2 / (X.lam : ℝ)) ^ ((X.res S R).card - 1) = (2 / (X.lam : ℝ)) ^ (j - 1) := by
      intro R hR
      rw [(mem_filter.mp hR).2.2]
    rw [sum_congr rfl hcongr, sum_const, nsmul_eq_mul]
    rfl
  simp only [hinner]
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

/-- §8: if `w(c) ≤ 1/8` then the weight of the live residues through `c` is at most `1/2`. -/
theorem sum_res_weight_le (h1 : X.J1 S) (h2 : X.J2 S) (hlam : 1 ≤ X.lam) (c : V)
    (hw : X.w S c ≤ 1 / 8) :
    ∑ R ∈ (X.live S).filter (fun R => c ∈ X.res S R),
        (2 / (X.lam : ℝ)) ^ ((X.res S R).card - 1) ≤ 1 / 2 := by
  rw [X.sum_res_weight S h1 h2 c]
  have hl : (0 : ℝ) < X.lam := by exact_mod_cast hlam
  have ha : (0 : ℝ) ≤ (X.d S 2 c : ℝ) / X.lam := by positivity
  have hb : (0 : ℝ) ≤ (X.d S 3 c : ℝ) / (X.lam : ℝ) ^ 2 := by positivity
  have hc : (0 : ℝ) ≤ (X.d S 4 c : ℝ) / (X.lam : ℝ) ^ 3 := by positivity
  have e : (X.d S 2 c : ℝ) * (2 / (X.lam : ℝ)) ^ 1 + (X.d S 3 c : ℝ) * (2 / (X.lam : ℝ)) ^ 2 +
      (X.d S 4 c : ℝ) * (2 / (X.lam : ℝ)) ^ 3 =
      2 * ((X.d S 2 c : ℝ) / X.lam) + 4 * ((X.d S 3 c : ℝ) / (X.lam : ℝ) ^ 2) +
        8 * ((X.d S 4 c : ℝ) / (X.lam : ℝ) ^ 3) := by
    field_simp
    ring
  have hw' : (X.d S 2 c : ℝ) / X.lam + 2 * ((X.d S 3 c : ℝ) / (X.lam : ℝ) ^ 2) +
      3 * ((X.d S 4 c : ℝ) / (X.lam : ℝ) ^ 3) ≤ 1 / 8 := by
    have e2 : X.w S c = (X.d S 2 c : ℝ) / X.lam + 2 * ((X.d S 3 c : ℝ) / (X.lam : ℝ) ^ 2) +
        3 * ((X.d S 4 c : ℝ) / (X.lam : ℝ) ^ 3) := by
      unfold State.w
      ring
    rw [← e2]
    exact hw
  rw [e]
  linarith

end State

/- ## 3. The initial state (§3.4) -/

/-- The initial state: all classes unserved, the full lists, `λ = ℓ`, `ω = ω₀`. -/
noncomputable def initState [Nonempty V] (S : StarSystem V K) (ℓ : ℕ) : State V K where
  U := S.classes
  m := fun _ => Classical.arbitrary V
  L := S.list
  lam := ℓ
  om := om0 ℓ

theorem initState_isState [Nonempty V] (S : StarSystem V K) {k a ℓ : ℕ}
    (hT : Trimmed S k a ℓ) (hD : DegBound S ℓ) (hℓ : 2 ≤ ℓ) : (initState S ℓ).IsState S := by
  have hM : (initState S ℓ).M S = ∅ := by simp [State.M, initState]
  have hlisted : (initState S ℓ).listed = S.cand := by
    ext c
    simp only [State.listed, initState, mem_biUnion, StarSystem.list, mem_filter]
    constructor
    · rintro ⟨d, -, hc, -⟩
      exact hc
    · intro hc
      exact ⟨S.cl c, hT.2.2.1 c hc, hc, rfl⟩
  have hres : ∀ R, (initState S ℓ).res S R = R := by
    intro R
    simp [State.res, hM]
  have hlive : (initState S ℓ).live S = S.conf := by
    unfold State.live
    refine filter_true_of_mem (fun R hR => ?_)
    rw [hres, hlisted]
    exact S.conf_sub R hR
  have hd : ∀ j c, (initState S ℓ).d S j c = S.deg j c := by
    intro j c
    unfold State.d State.Rj StarSystem.deg
    rw [hlive]
    simp only [hres]
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hlog : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast (by omega : 1 < ℓ))
  refine ⟨⟨subset_rfl, fun d hd' => ?_, fun d hd' => ⟨subset_rfl, hT.2.1 d hd'⟩⟩, ?_, ?_,
    fun R hR hsub => ?_, fun R hR c _ _ hsub => ?_, fun c hc => ?_⟩
  · simp [initState] at hd'
  · show 1 ≤ ℓ
    omega
  · show 0 < om0 ℓ
    unfold om0 alpha
    positivity
  · rw [hM, subset_empty] at hsub
    have := (S.conf_card R hR).1
    rw [hsub] at this
    simp at this
  · rw [hM, subset_empty, sdiff_eq_empty_iff_subset] at hsub
    have h1 := (S.conf_card R hR).1
    have h2 := card_le_card hsub
    rw [card_singleton] at h2
    omega
  · rw [hlisted] at hc
    have h2 := hD c hc 2 le_rfl (by norm_num)
    have h3 := hD c hc 3 (by norm_num) (by norm_num)
    have h4 := hD c hc 4 (by norm_num) le_rfl
    norm_num at h2 h3 h4
    show (initState S ℓ).w S c ≤ om0 ℓ
    unfold State.w
    rw [hd, hd, hd]
    show (S.deg 2 c : ℝ) / (ℓ : ℝ) + 2 * (S.deg 3 c : ℝ) / (ℓ : ℝ) ^ 2 +
      3 * (S.deg 4 c : ℝ) / (ℓ : ℝ) ^ 3 ≤ om0 ℓ
    have e2 : (S.deg 2 c : ℝ) / (ℓ : ℝ) ≤ alpha * Real.log ℓ := by
      rw [div_le_iff₀ hℓ0]
      linarith
    have e3 : 2 * (S.deg 3 c : ℝ) / (ℓ : ℝ) ^ 2 ≤ 2 * (alpha * Real.log ℓ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have e4 : 3 * (S.deg 4 c : ℝ) / (ℓ : ℝ) ^ 3 ≤ 3 * (alpha * Real.log ℓ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    unfold om0
    linarith

/- ## 4. The finish (§8) -/

/-- The system of the residues of a state: classes `U`, candidates `𝓛`, and the SET of the
residues of the live conflicts. -/
def resSystem (S : StarSystem V K) (X : State V K) (h1 : X.J1 S) (h2 : X.J2 S) :
    StarSystem V K where
  cl := S.cl
  cand := X.listed
  classes := X.U
  conf := (X.live S).image (X.res S)
  conf_sub := by
    intro Q hQ
    obtain ⟨R, hR, rfl⟩ := mem_image.mp hQ
    exact ((X.mem_live S).mp hR).2
  conf_card := by
    intro Q hQ
    obtain ⟨R, hR, rfl⟩ := mem_image.mp hQ
    exact X.res_card S h1 h2 hR
  conf_inj := by
    intro Q hQ
    obtain ⟨R, hR, rfl⟩ := mem_image.mp hQ
    exact X.res_injOn S hR

/-- A state with `U = ∅` gives a good transversal (the map `m`). -/
theorem good_of_U_empty (S : StarSystem V K) (X : State V K) (hX : X.IsState S)
    (hU : X.U = ∅) : S.IsGoodTransversal X.m := by
  obtain ⟨⟨-, hm, -⟩, -, -, h1, -, -⟩ := hX
  refine ⟨fun d hd => hm d (by rw [hU]; simpa using hd), fun R hR hsub => h1 R hR ?_⟩
  unfold State.M
  rw [hU, sdiff_empty]
  exact hsub

/-- §8, the case `ω ≤ 1/8`: a state with `ω ≤ 1/8` gives a good transversal. -/
theorem finish [Nonempty V] (hF : CountingFinish) (S : StarSystem V K) (X : State V K)
    (hX : X.IsState S) (hom : X.om ≤ 1 / 8) : ∃ s : K → V, S.IsGoodTransversal s := by
  obtain ⟨⟨hU, hm, hL⟩, hlam, -, h1, h2, h3⟩ := hX
  have hLlisted : ∀ d ∈ X.U, X.L d ⊆ X.listed := fun d hd c hc =>
    mem_biUnion.mpr ⟨d, hd, hc⟩
  have hlistedcl : ∀ c ∈ X.listed, S.cl c ∈ X.U ∧ c ∈ X.L (S.cl c) := by
    intro c hc
    obtain ⟨d, hd, hcd⟩ := mem_biUnion.mp hc
    have h : S.cl c = d := (mem_filter.mp ((hL d hd).1 hcd)).2
    rw [h]
    exact ⟨hd, hcd⟩
  obtain ⟨t, ht1, ht2⟩ := hF V K (resSystem S X h1 h2) X.lam hlam
    (fun d hd => by
      have hd' : d ∈ X.U := hd
      rw [← (hL d hd').2]
      refine card_le_card (fun c hc => ?_)
      exact mem_filter.mpr ⟨hLlisted d hd' hc, (mem_filter.mp ((hL d hd').1 hc)).2⟩)
    (fun c hc => by
      have hc' : c ∈ X.listed := hc
      show ∑ Q ∈ ((X.live S).image (X.res S)).filter (fun Q => c ∈ Q),
        (2 / (X.lam : ℝ)) ^ (Q.card - 1) ≤ 1 / 2
      rw [filter_image]
      refine le_trans (sum_image_le_of_nonneg (fun Q _ => by positivity)) ?_
      exact X.sum_res_weight_le S h1 h2 hlam c ((h3 c hc').trans hom))
  -- the members of the transversal `t` of the residue system
  have htmem : ∀ d ∈ X.U, t d ∈ X.L d := by
    intro d hd
    have h := mem_filter.mp (ht1 d hd)
    have hcl : S.cl (t d) = d := h.2
    have h' := (hlistedcl (t d) h.1).2
    rw [hcl] at h'
    exact h'
  refine ⟨fun d => if d ∈ X.U then t d else X.m d, fun d hd => ?_, fun R hR hsub => ?_⟩
  · by_cases hdU : d ∈ X.U
    · simp only [if_pos hdU]
      exact (hL d hdU).1 (htmem d hdU)
    · simp only [if_neg hdU]
      exact hm d (mem_sdiff.mpr ⟨hd, hdU⟩)
  · -- every member of `R` outside `M` is a value of `t` on `U`
    have hkey : ∀ x ∈ X.res S R, x ∈ X.U.image t := by
      intro x hx
      obtain ⟨hxR, hxM⟩ := mem_sdiff.mp hx
      obtain ⟨d, hd, hdx⟩ := mem_image.mp (hsub hxR)
      by_cases hdU : d ∈ X.U
      · rw [if_pos hdU] at hdx
        exact mem_image.mpr ⟨d, hdU, hdx⟩
      · rw [if_neg hdU] at hdx
        exact absurd (mem_image.mpr ⟨d, mem_sdiff.mpr ⟨hd, hdU⟩, hdx⟩) hxM
    have hlive : R ∈ X.live S := by
      refine (X.mem_live S).mpr ⟨hR, fun x hx => ?_⟩
      obtain ⟨d, hd, rfl⟩ := mem_image.mp (hkey x hx)
      exact hLlisted d hd (htmem d hd)
    exact ht2 (X.res S R) (mem_image_of_mem _ hlive) hkey

/- ## 5. The induction over the rounds and the theorem -/

/-- The induction of §8: for every round `i ≤ T` there is a good transversal, or a state with
the scheduled `λ_i`, `ω_i`. -/
theorem exists_states [Nonempty V] {k a ℓ T : ℕ} (S : StarSystem V K) (hk : 1 ≤ k) (ha : 1 ≤ a)
    (hT : Trimmed S k a ℓ) (hD : DegBound S ℓ) (hℓ : 2 ≤ ℓ)
    (hround : ∀ X : State V K, RoundCtx k a S ℓ X →
      ∃ X' : State V K, X'.IsState S ∧ X'.U ⊆ X.U ∧ (∀ d ∈ S.classes \ X.U, X'.m d = X.m d) ∧
        X'.lam = nextLam ℓ X.lam X.om ∧ X'.om = X.om * (1 - eps ℓ / 2))
    (hrc : ∀ i, i < T → RoundCond k a ℓ (lamSeq ℓ i) (omSeq ℓ i)) :
    ∀ i, i ≤ T → (∃ s : K → V, S.IsGoodTransversal s) ∨
      ∃ X : State V K, X.IsState S ∧ X.lam = lamSeq ℓ i ∧ X.om = omSeq ℓ i := by
  intro i
  induction i with
  | zero =>
    intro _
    refine Or.inr ⟨initState S ℓ, initState_isState S hT hD hℓ, rfl, ?_⟩
    show om0 ℓ = omSeq ℓ 0
    simp [omSeq]
  | succ i ih =>
    intro hi
    rcases ih (by omega) with h | ⟨X, hX, hlam, hom⟩
    · exact Or.inl h
    · by_cases hU : X.U = ∅
      · exact Or.inl ⟨X.m, good_of_U_empty S X hX hU⟩
      · have hrc' := hrc i (by omega)
        rw [← hlam, ← hom] at hrc'
        obtain ⟨X', hX', -, -, hlam', hom'⟩ :=
          hround X ⟨hk, ha, hT, hX, nonempty_iff_ne_empty.mpr hU, hrc'⟩
        refine Or.inr ⟨X', hX', ?_, ?_⟩
        · rw [hlam', hlam, hom]
          rfl
        · rw [hom', hom]
          simp only [omSeq]
          ring

/-- The assembly of §8 for one admissible system with a non-empty type of candidates.  `ℓR` and
`ℓS` are the thresholds of the Round Lemma and of the schedule lemma for `k`, `a`. -/
theorem good_of_admissible [Nonempty V] (hF : CountingFinish) {k a ℓR ℓS k0 a0 : ℕ}
    (hk : 1 ≤ k) (ha : 1 ≤ a) (hk0 : k0 ≤ k) (ha0 : a0 ≤ a)
    (hR' : ∀ (S : StarSystem V K) (ℓ : ℕ) (X : State V K), ℓR ≤ ℓ → RoundCtx k a S ℓ X →
      ∃ X' : State V K, X'.IsState S ∧ X'.U ⊆ X.U ∧ (∀ d ∈ S.classes \ X.U, X'.m d = X.m d) ∧
        X'.lam = nextLam ℓ X.lam X.om ∧ X'.om = X.om * (1 - eps ℓ / 2))
    (hS' : ∀ ℓ : ℕ, ℓS ≤ ℓ → CondE1 k a ℓ ∧ CondE2 k a ℓ ∧ CondE3 ℓ ∧
      ∃ T : ℕ, omSeq ℓ T ≤ 1 / 8 ∧ (∀ i, i < T → 1 / 8 < omSeq ℓ i) ∧
        (∀ i, omSeq ℓ i ≤ om0 ℓ) ∧
        (∀ i, eps ℓ * omSeq ℓ i + gamma * eps ℓ ≤ 1 / 10 ^ 7) ∧
        (∀ i, i ≤ T → (ℓ : ℝ) ^ (3 / 4 : ℝ) ≤ lamSeq ℓ i ∧ lamSeq ℓ i ≤ ℓ ∧
          10 ^ 10 * (k : ℝ) ^ 2 * (1 + om0 ℓ) * sPar a ℓ ^ 4 ≤ eps ℓ * lamSeq ℓ i))
    (S : StarSystem V K) (ℓ : ℕ) (hA : S.Admissible k0 a0 alpha (max (max ℓR ℓS) 2) ℓ) :
    ∃ s : K → V, S.IsGoodTransversal s := by
  have hℓ2 : 2 ≤ ℓ := (le_max_right _ _).trans hA.1
  have hℓR : ℓR ≤ ℓ := ((le_max_left _ _).trans (le_max_left _ _)).trans hA.1
  have hℓS : ℓS ≤ ℓ := ((le_max_right _ _).trans (le_max_left _ _)).trans hA.1
  -- the lists of exactly `ℓ` candidates
  have hex : ∀ d : K, ∃ t : Finset V, d ∈ S.classes → t ⊆ S.list d ∧ t.card = ℓ := by
    intro d
    by_cases hd : d ∈ S.classes
    · obtain ⟨t, ht, htc⟩ := exists_subset_card_eq (hA.2.2.1 d hd)
      exact ⟨t, fun _ => ⟨ht, htc⟩⟩
    · exact ⟨∅, fun h => absurd h hd⟩
  choose L0 hL0 using hex
  have hsub : ∀ d ∈ S.classes, L0 d ⊆ S.list d := fun d hd => (hL0 d hd).1
  have hTr : Trimmed (trim S L0) k a ℓ :=
    trim_trimmed hsub (fun d hd => (hL0 d hd).2) hA hk0 ha0 (by omega)
  have hDeg : DegBound (trim S L0) ℓ := trim_degBound hA
  obtain ⟨hE1, -, -, T, hT1, hT2, hT3, -, hT5⟩ := hS' ℓ hℓS
  have hrc : ∀ i, i < T → RoundCond k a ℓ (lamSeq ℓ i) (omSeq ℓ i) := by
    intro i hi
    obtain ⟨h1, h2, h3⟩ := hT5 i hi.le
    exact ⟨hT2 i hi, hT3 i, h1, h2, h3, hE1⟩
  have hgood : ∃ s : K → V, (trim S L0).IsGoodTransversal s := by
    rcases exists_states (trim S L0) hk ha hTr hDeg hℓ2
        (fun X hX => hR' (trim S L0) ℓ X hℓR hX) hrc T le_rfl with h | ⟨X, hX, -, hom⟩
    · exact h
    · exact finish hF (trim S L0) X hX (by rw [hom]; exact hT1)
  obtain ⟨s, hs⟩ := hgood
  exact ⟨s, trim_good hsub hs⟩

end STT

open STT

/-- **The assembly of the Star Transversal Theorem** (repaired statements): the Round Lemma, the
schedule lemma and the counting finish give the Star Transversal Theorem, with `α = 1/200`. -/
theorem starTransversal_of :
    RoundLemma → ScheduleLemma → CountingFinish → StarTransversalTheorem := by
  intro hR hS hF k a
  obtain ⟨ℓR, hR'⟩ := hR (max k 1) (max a 1)
  obtain ⟨ℓS, hS'⟩ := hS (max k 1) (max a 1) (le_max_right _ _) (le_max_right _ _)
  refine ⟨alpha, by unfold alpha; norm_num, max (max ℓR ℓS) 2, ?_⟩
  intro V K _ _ _ S ℓ hA
  exact good_of_admissible hF (le_max_right _ _) (le_max_right _ _) (le_max_left _ _)
    (le_max_left _ _) (fun S ℓ X => hR' V K S ℓ X) hS' S ℓ hA

end Erdos1194Log
