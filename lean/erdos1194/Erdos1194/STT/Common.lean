import Erdos1194.STT.Round

/-!
# Erdős 1194, upper side: common lemmas of the round (no `sorry`)

Moved here from package C1 (`STT/ClaimA.lean`, §1 and §2) at merge round 3, so that every module
of the round can use them (the names keep the prefix `claimA_`):

* basic facts of a state: (3.1) `claimA_d_le`, `claimA_P_card_le`;
* **the cut of `coordP` is inactive under (RC)**: `claimA_prob_bounds`
  (`0 ≤ p ≤ 1`, `0 ≤ κ ≤ 1`, `0 ≤ ρ_c ≤ κ`), `claimA_coordP_sel`, `claimA_coordP_coin`;
* the encoding of sets of `sel`-coordinates (`claimA_lift`) and of weighted sums
  (`claimA_wt`, `claimA_wsum`, `claimA_mean`).

Structural lemmas on lists and residues: `STT/Destroy.lean` (prefix `r3_`) and
`STT/Deterministic.lean` (prefix `det_`).
-/

namespace Erdos1194Log

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

namespace STT

variable {V K : Type} [DecidableEq V] [DecidableEq K]

/- ## 1. Basic facts of a state -/

section Basics

variable (S : StarSystem V K) (ℓ : ℕ) (X : State V K)

/-- A candidate of the list of an unserved class is listed. -/
theorem claimA_mem_listed {d : K} (hd : d ∈ X.U) {c : V} (hc : c ∈ X.L d) : c ∈ X.listed :=
  mem_biUnion.mpr ⟨d, hd, hc⟩

/-- A candidate of `L(d)` has the class `d`. -/
theorem claimA_cl_eq (hX : X.Struct S) {d : K} (hd : d ∈ X.U) {c : V} (hc : c ∈ X.L d) :
    S.cl c = d :=
  (mem_filter.mp ((hX.2.2 d hd).1 hc)).2

/-- (3.1): `d₂ ≤ ω·λ`, `d₃ ≤ ω·λ²/2`, `d₄ ≤ ω·λ³/3` for a listed candidate. -/
theorem claimA_d_le (hlam : 1 ≤ X.lam) (h3 : X.J3 S) {c : V} (hc : c ∈ X.listed) :
    (X.d S 2 c : ℝ) ≤ X.om * X.lam ∧ (X.d S 3 c : ℝ) ≤ X.om * (X.lam : ℝ) ^ 2 / 2 ∧
      (X.d S 4 c : ℝ) ≤ X.om * (X.lam : ℝ) ^ 3 / 3 := by
  have hl : (0 : ℝ) < X.lam := by exact_mod_cast hlam
  have hw := h3 c hc
  unfold State.w at hw
  have h2 : (0 : ℝ) ≤ (X.d S 2 c : ℝ) / X.lam := by positivity
  have h3' : (0 : ℝ) ≤ 2 * (X.d S 3 c : ℝ) / (X.lam : ℝ) ^ 2 := by positivity
  have h4 : (0 : ℝ) ≤ 3 * (X.d S 4 c : ℝ) / (X.lam : ℝ) ^ 3 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h : (X.d S 2 c : ℝ) / X.lam ≤ X.om := by linarith
    rwa [div_le_iff₀ hl] at h
  · have h : 2 * (X.d S 3 c : ℝ) / (X.lam : ℝ) ^ 2 ≤ X.om := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  · have h : 3 * (X.d S 4 c : ℝ) / (X.lam : ℝ) ^ 3 ≤ X.om := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    linarith

/-- `|P(c)| ≤ d₂(c)`. -/
theorem claimA_P_card_le (c : V) : (X.P S c).card ≤ X.d S 2 c := by
  have hsub : X.P S c ⊆ (X.Rj S 2 c).biUnion (fun R => X.res S R \ {c}) := by
    intro s hs
    rw [State.P, mem_filter] at hs
    obtain ⟨-, hsc, R, hR, hres⟩ := hs
    refine mem_biUnion.mpr ⟨R, ?_, ?_⟩
    · rw [State.Rj, mem_filter]
      refine ⟨hR, ?_, ?_⟩
      · rw [hres]; exact mem_insert_self _ _
      · rw [hres]; exact card_pair (Ne.symm hsc)
    · rw [hres, mem_sdiff, mem_singleton]
      exact ⟨mem_insert_of_mem (mem_singleton_self s), hsc⟩
  calc (X.P S c).card ≤ ((X.Rj S 2 c).biUnion (fun R => X.res S R \ {c})).card :=
        card_le_card hsub
    _ ≤ ∑ R ∈ X.Rj S 2 c, (X.res S R \ {c}).card := card_biUnion_le
    _ ≤ ∑ _R ∈ X.Rj S 2 c, 1 := by
        refine sum_le_sum (fun R hR => ?_)
        rw [State.Rj, mem_filter] at hR
        rw [sdiff_singleton_eq_erase, card_erase_of_mem hR.2.1, hR.2.2]
    _ = X.d S 2 c := by rw [sum_const, smul_eq_mul, mul_one]; rfl

/-- The cut of `coordP` is inactive for a `sel`-coordinate: its probability is `p`. -/
theorem claimA_coordP_sel (hp0 : 0 ≤ X.pSel ℓ) (hp1 : X.pSel ℓ ≤ 1) (x : {c // c ∈ X.listed}) :
    ((X.coordP S ℓ (x, true) : ℝ≥0) : ℝ) = X.pSel ℓ := by
  show ((min 1 (Real.toNNReal (X.pSel ℓ)) : ℝ≥0) : ℝ) = X.pSel ℓ
  rw [min_eq_right (Real.toNNReal_le_one.mpr hp1), Real.coe_toNNReal _ hp0]

/-- The cut of `coordP` is inactive for a `coin`-coordinate: its probability is `ρ_c`. -/
theorem claimA_coordP_coin (x : {c // c ∈ X.listed}) (h0 : 0 ≤ X.rho S ℓ x.1)
    (h1 : X.rho S ℓ x.1 ≤ 1) :
    ((X.coordP S ℓ (x, false) : ℝ≥0) : ℝ) = X.rho S ℓ x.1 := by
  show ((min 1 (Real.toNNReal (X.rho S ℓ x.1)) : ℝ≥0) : ℝ) = X.rho S ℓ x.1
  rw [min_eq_right (Real.toNNReal_le_one.mpr h1), Real.coe_toNNReal _ h0]

/-- `0 ≤ p ≤ 1`, `0 ≤ κ ≤ 1` and `0 ≤ ρ_c ≤ κ ≤ 1` (§5.1) from the numerical conditions. -/
theorem claimA_prob_bounds {k : ℕ} {s : ℝ} (N : NumCond k (eps ℓ) X.om (X.lam : ℝ) s)
    (h3 : X.J3 S) :
    0 ≤ X.pSel ℓ ∧ X.pSel ℓ ≤ 1 ∧ 0 ≤ X.kap ℓ ∧ X.kap ℓ ≤ 1 ∧
      ∀ c ∈ X.listed, 0 ≤ X.rho S ℓ c ∧ X.rho S ℓ c ≤ X.kap ℓ := by
  have hε := N.eps_pos
  have hlam : (0 : ℝ) < X.lam := by linarith [N.lam_ge]
  have hlam1 : 1 ≤ X.lam := by exact_mod_cast N.lam_ge
  have hom : 0 < X.om := by linarith [N.om_gt]
  have hp0 : 0 ≤ X.pSel ℓ := div_nonneg hε.le hlam.le
  have hκ0 : 0 ≤ X.kap ℓ := mul_nonneg hε.le hom.le
  refine ⟨hp0, ?_, hκ0, ?_, ?_⟩
  · unfold State.pSel
    rw [div_le_one hlam]
    linarith [N.eps_le, N.lam_ge]
  · have h := N.n1b
    unfold State.kap at hκ0 ⊢
    linarith
  · intro c hc
    have h1 : ((X.P S c).card : ℝ) ≤ X.om * X.lam :=
      (Nat.cast_le.mpr (claimA_P_card_le S X c)).trans (claimA_d_le S X hlam1 h3 hc).1
    have h2 : X.pSel ℓ * ((X.P S c).card : ℝ) ≤ X.pSel ℓ * (X.om * X.lam) :=
      mul_le_mul_of_nonneg_left h1 hp0
    have h4 : X.pSel ℓ * (X.om * X.lam) = X.kap ℓ := by
      unfold State.pSel State.kap
      field_simp
    have h5 : 0 ≤ X.pSel ℓ * ((X.P S c).card : ℝ) := mul_nonneg hp0 (Nat.cast_nonneg _)
    unfold State.rho
    constructor <;> linarith

end Basics

/- ## 2. Encoding: sets of `sel`-coordinates, weighted sums -/

section Encoding

variable (X : State V K)

/-- The set of the `sel`-coordinates of the listed members of `Q`. -/
def claimA_lift (Q : Finset V) : Finset X.Coord :=
  (X.listed.attach.filter (fun s => s.1 ∈ Q)).image (fun s => (s, true))

theorem claimA_mem_lift (Q : Finset V) (e : X.Coord) :
    e ∈ claimA_lift X Q ↔ e.2 = true ∧ e.1.1 ∈ Q := by
  unfold claimA_lift
  rw [mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨rfl, (mem_filter.mp hs).2⟩
  · rintro ⟨h2, hQ⟩
    exact ⟨e.1, mem_filter.mpr ⟨mem_attach _ _, hQ⟩, Prod.ext rfl h2.symm⟩

/-- The lift of a set of listed candidates has the same number of elements. -/
theorem claimA_lift_card {Q : Finset V} (hQ : Q ⊆ X.listed) :
    (claimA_lift X Q).card = Q.card := by
  unfold claimA_lift
  rw [card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
    ← card_image_of_injective _ Subtype.val_injective]
  congr 1
  ext x
  simp only [mem_image, mem_filter, mem_attach, true_and]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact hs
  · intro hx
    exact ⟨⟨x, hQ hx⟩, hx, rfl⟩

theorem claimA_mem_Sel (o : X.Coord → Bool) (x : {c // c ∈ X.listed}) :
    x.1 ∈ X.Sel o ↔ o (x, true) = true := by
  unfold State.Sel
  rw [mem_image]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have h := Subtype.ext hyx
    subst h
    exact (mem_filter.mp hy).2
  · intro h
    exact ⟨x, mem_filter.mpr ⟨mem_attach _ _, h⟩, rfl⟩

/-- A set of selected candidates lifts to a set of selected coordinates. -/
theorem claimA_lift_subset_selected (o : X.Coord → Bool) {Q : Finset V} (hQ : Q ⊆ X.Sel o) :
    claimA_lift X Q ⊆ selectedByBits o := by
  intro e he
  obtain ⟨h2, h1⟩ := (claimA_mem_lift X Q e).mp he
  rw [mem_selectedByBits_iff]
  have h := (claimA_mem_Sel X o e.1).mp (hQ h1)
  obtain ⟨x, b⟩ := e
  have hb : b = true := h2
  subst hb
  exact h

/-- The weight of a coordinate: `A c` for `(c, sel)`, `B c` for `(c, coin)`. -/
def claimA_wt (A B : V → ℝ) (e : X.Coord) : ℝ := if e.2 then A e.1.1 else B e.1.1

/-- The weighted sum of an outcome is `Σ_{s ∈ Sel} A s + Σ_{c : Z_c = 1} B c`. -/
theorem claimA_wsum (o : X.Coord → Bool) (A B : V → ℝ) :
    wsum (claimA_wt X A B) o = ∑ s ∈ X.Sel o, A s + ∑ c ∈ X.Coin o, B c := by
  unfold wsum
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [sum_add_distrib]
  congr 1
  · unfold State.Sel
    rw [sum_image (fun a _ b _ h => Subtype.ext h), sum_filter]
    rfl
  · unfold State.Coin
    rw [sum_image (fun a _ b _ h => Subtype.ext h), sum_filter]
    rfl

/-- The mean of the weighted sum, if the cut of `coordP` is inactive. -/
theorem claimA_mean (S : StarSystem V K) (ℓ : ℕ) (A B : V → ℝ)
    (hsel : ∀ x, ((X.coordP S ℓ (x, true) : ℝ≥0) : ℝ) = X.pSel ℓ)
    (hcoin : ∀ x : {c // c ∈ X.listed},
      ((X.coordP S ℓ (x, false) : ℝ≥0) : ℝ) = X.rho S ℓ x.1) :
    ∑ e, claimA_wt X A B e * ((X.coordP S ℓ e : ℝ≥0) : ℝ) =
      ∑ c ∈ X.listed, (A c * X.pSel ℓ + B c * X.rho S ℓ c) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, hsel, hcoin]
  exact Finset.sum_coe_sort X.listed (fun c => A c * X.pSel ℓ + B c * X.rho S ℓ c)

end Encoding

end STT

end Erdos1194Log
