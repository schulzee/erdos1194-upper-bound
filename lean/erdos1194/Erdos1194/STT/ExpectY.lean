import Erdos1194.Bernstein
import Erdos1194.LemmaT
import Erdos1194.STT.Round

/-!
# Erdős 1194, upper side: the expectation of `Y` and `Dist₂` (STT_PROOF §6.4, §6.6)

Proved here (no `sorry`):

* `State.expY_coordP_sel`, `State.expY_coordP_coin`: under (RC) the cut of `coordP` is inactive;
* `State.expY_wsum`, `State.expY_mean`: a linear form in the coordinates and its mean, as sums
  over the listed candidates;
* `State.expY_Y_eq`, `State.expY_mean_bounds`: `Y` is a linear form with coefficients in
  `[0, k² + k]`, and (6.3);
* `State.expY_main`: (6.4), from the lower tail (P2);
* `expectY_of_numerics`, `expectY_of`: the frozen statement `STT.ExpectY` (`LocalBounds` is not
  needed);
* `State.expY_emb`: the `sel` coordinates of a set of candidates; `State.expY_fam`: the family of
  §6.6, indexed by `(s, R′, R)` (a sigma type; the third component gives the multiplicity
  `G(cl s)`); `State.expY_fam_card`, `State.expY_double`: its counts;
* `State.expY_fam_mult`, `State.expY_fam_mu`: the hypotheses of Lemma T (multiplicity `i·k²`;
  `µ₀ = ε²ω²λ^(j−1)`, `µ₁ = 2kεω`, `µ₂ = µ₃ = 4k²p`);
* `State.expY_Dist2_le`: `Dist₂ ≤ D⁽²⁾ + D⁽³⁾ + D⁽⁴⁾` for every outcome;
* `State.expY_dist2_main`, `dist2_of`: the frozen statement `STT.Dist2`.

Both thresholds are `ℓ₀ = 0`: (RC) is sufficient.  All helpers have the prefix `expY_`.
-/

namespace Erdos1194Log
namespace STT

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

variable {V K : Type} [DecidableEq V] [DecidableEq K]

namespace State

variable (S : StarSystem V K) (ℓ : ℕ) (X : State V K)

/- ## 1. Lists, classes, degrees -/

/-- A candidate of the list of an unserved class `f` has the class `f`. -/
theorem expY_cl_of_mem_L (hS : X.Struct S) {f : K} (hf : f ∈ X.U) {c : V} (hc : c ∈ X.L f) :
    S.cl c = f :=
  (mem_filter.mp ((hS.2.2 f hf).1 hc)).2

/-- A listed candidate is in the list of its own class, and this class is unserved. -/
theorem expY_listed (hS : X.Struct S) {c : V} (hc : c ∈ X.listed) :
    S.cl c ∈ X.U ∧ c ∈ X.L (S.cl c) := by
  obtain ⟨f, hf, hcf⟩ := mem_biUnion.mp hc
  rw [X.expY_cl_of_mem_L S hS hf hcf]
  exact ⟨hf, hcf⟩

/-- `Σ_{s ∈ 𝓛} ψ(cl s)·φ(s) = Σ_{f ∈ U} ψ(f)·Σ_{s ∈ L(f)} φ(s)`. -/
theorem expY_sum_fiber (hS : X.Struct S) (ψ : K → ℕ) (φ : V → ℕ) :
    ∑ s ∈ X.listed, ψ (S.cl s) * φ s = ∑ f ∈ X.U, ψ f * ∑ s ∈ X.L f, φ s := by
  have hmaps : ∀ s ∈ X.listed, S.cl s ∈ X.U := fun s hs => (X.expY_listed S hS hs).1
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl (fun f hf => ?_)
  have hset : X.listed.filter (fun s => S.cl s = f) = X.L f := by
    ext s
    rw [mem_filter]
    constructor
    · rintro ⟨hl, rfl⟩
      exact (X.expY_listed S hS hl).2
    · intro hL
      exact ⟨mem_biUnion.mpr ⟨f, hf, hL⟩, X.expY_cl_of_mem_L S hS hf hL⟩
  rw [hset, mul_sum]
  exact sum_congr rfl (fun s hs => by rw [X.expY_cl_of_mem_L S hS hf hs])

/-- `Σ_{s ∈ 𝓛} ψ(cl s) = λ·Σ_{f ∈ U} ψ(f)`. -/
theorem expY_sum_listed (hS : X.Struct S) (ψ : K → ℕ) :
    ∑ s ∈ X.listed, ψ (S.cl s) = X.lam * ∑ f ∈ X.U, ψ f := by
  have h := X.expY_sum_fiber S hS ψ (fun _ => 1)
  simp only [mul_one, sum_const, smul_eq_mul] at h
  rw [h, mul_sum]
  exact sum_congr rfl (fun f hf => by rw [(hS.2.2 f hf).2, mul_comm])

/-- (3.1): `(j − 1)·d_j(c) ≤ ω·λ^(j−1)` for a listed candidate. -/
theorem expY_deg_le (hX : X.IsState S) {c : V} (hc : c ∈ X.listed) {j : ℕ} (hj2 : 2 ≤ j)
    (hj4 : j ≤ 4) : ((j : ℝ) - 1) * X.d S j c ≤ X.om * (X.lam : ℝ) ^ (j - 1) := by
  have hw := hX.2.2.2.2.2 c hc
  unfold State.w at hw
  have hl : (0 : ℝ) < X.lam := by exact_mod_cast hX.2.1
  have h2 : (0 : ℝ) ≤ (X.d S 2 c : ℝ) / X.lam := by positivity
  have h3 : (0 : ℝ) ≤ 2 * (X.d S 3 c : ℝ) / (X.lam : ℝ) ^ 2 := by positivity
  have h4 : (0 : ℝ) ≤ 3 * (X.d S 4 c : ℝ) / (X.lam : ℝ) ^ 3 := by positivity
  have e2 : (X.d S 2 c : ℝ) ≤ X.om * X.lam := by
    have : (X.d S 2 c : ℝ) / X.lam ≤ X.om := by linarith
    exact (div_le_iff₀ hl).mp this
  have e3 : 2 * (X.d S 3 c : ℝ) ≤ X.om * (X.lam : ℝ) ^ 2 := by
    have : 2 * (X.d S 3 c : ℝ) / (X.lam : ℝ) ^ 2 ≤ X.om := by linarith
    exact (div_le_iff₀ (by positivity)).mp this
  have e4 : 3 * (X.d S 4 c : ℝ) ≤ X.om * (X.lam : ℝ) ^ 3 := by
    have : 3 * (X.d S 4 c : ℝ) / (X.lam : ℝ) ^ 3 ≤ X.om := by linarith
    exact (div_le_iff₀ (by positivity)).mp this
  interval_cases j
  · norm_num
    linarith
  · norm_num
    linarith
  · norm_num
    linarith

theorem expY_mem_Rj {j : ℕ} {c : V} {R : Finset V} :
    R ∈ X.Rj S j c ↔ R ∈ X.live S ∧ c ∈ X.res S R ∧ (X.res S R).card = j :=
  mem_filter

/-- `P(c) ⊆ N₂(c)`. -/
theorem expY_P_subset_nbr (c : V) : X.P S c ⊆ X.nbr S 2 c := by
  intro s hs
  obtain ⟨-, hsc, R, hR, hres⟩ := mem_filter.mp hs
  refine mem_biUnion.mpr ⟨R, (X.expY_mem_Rj S).mpr ⟨hR, ?_, ?_⟩, ?_⟩
  · rw [hres]
    exact mem_insert_self _ _
  · rw [hres]
    exact card_pair (Ne.symm hsc)
  · rw [others, hres, mem_sdiff, mem_singleton]
    exact ⟨mem_insert_of_mem (mem_singleton_self s), hsc⟩

/-- `|P(c)| ≤ d₂(c)`. -/
theorem expY_card_P_le (c : V) : (X.P S c).card ≤ X.d S 2 c := by
  calc (X.P S c).card ≤ (X.nbr S 2 c).card := card_le_card (X.expY_P_subset_nbr S c)
    _ ≤ ∑ R ∈ X.Rj S 2 c, (X.others S c R).card := card_biUnion_le
    _ = ∑ _R ∈ X.Rj S 2 c, 1 := by
        refine sum_congr rfl (fun R hR => ?_)
        obtain ⟨-, hc, hj⟩ := (X.expY_mem_Rj S).mp hR
        rw [others, sdiff_singleton_eq_erase, card_erase_of_mem hc, hj]
    _ = X.d S 2 c := by rw [sum_const, smul_eq_mul, mul_one, d]

/- ## 2. The probabilities of the coordinates under (RC) -/

section Coord

variable {k a : ℕ} (ctx : RoundCtx k a S ℓ X)
  (hN : NumCond k (eps ℓ) X.om X.lam (sPar a ℓ))

include hN in
omit [DecidableEq V] in
theorem expY_pSel_nonneg : 0 ≤ X.pSel ℓ := by
  unfold State.pSel
  have h1 := hN.eps_pos
  have h2 := hN.lam_ge
  positivity

include hN in
omit [DecidableEq V] in
theorem expY_pSel_le_one : X.pSel ℓ ≤ 1 := by
  unfold State.pSel
  have h1 := hN.eps_le
  have h2 := hN.lam_ge
  rw [div_le_one (by linarith)]
  linarith

include hN in
omit [DecidableEq V] in
theorem expY_pSel_mul_lam : X.pSel ℓ * X.lam = eps ℓ := by
  unfold State.pSel
  have h2 := hN.lam_ge
  field_simp

include ctx hN in
/-- `0 ≤ ρ_c` for a listed candidate. -/
theorem expY_rho_nonneg {c : V} (hc : c ∈ X.listed) : 0 ≤ X.rho S ℓ c := by
  unfold State.rho State.kap State.pSel
  have hε := hN.eps_pos
  have hl := hN.lam_ge
  have h1 : ((X.P S c).card : ℝ) ≤ X.d S 2 c := by exact_mod_cast X.expY_card_P_le S c
  have h2 := X.expY_deg_le S ctx.isState hc (le_refl 2) (by norm_num)
  norm_num at h2
  have h3 : eps ℓ / X.lam * ((X.P S c).card : ℝ) ≤ eps ℓ / X.lam * (X.om * X.lam) :=
    mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  have h4 : eps ℓ / X.lam * (X.om * X.lam) = eps ℓ * X.om := by
    field_simp
  linarith

include hN in
/-- `ρ_c ≤ κ`. -/
theorem expY_rho_le_kap (c : V) : X.rho S ℓ c ≤ X.kap ℓ := by
  unfold State.rho
  have := X.expY_pSel_nonneg ℓ hN
  have h2 : (0 : ℝ) ≤ ((X.P S c).card : ℝ) := by positivity
  nlinarith

include hN in
omit [DecidableEq V] in
theorem expY_kap_le_one : X.kap ℓ ≤ 1 := by
  unfold State.kap
  have h1 := hN.n1b
  have h2 := hN.eps_pos
  have h3 := hN.om_gt
  nlinarith

include hN in
/-- The probability of a `sel` coordinate is `p`. -/
theorem expY_coordP_sel (x : {c : V // c ∈ X.listed}) :
    ((X.coordP S ℓ (x, true) : ℝ≥0) : ℝ) = X.pSel ℓ := by
  have h0 := X.expY_pSel_nonneg ℓ hN
  have h1 := X.expY_pSel_le_one ℓ hN
  show ((min 1 (Real.toNNReal (X.pSel ℓ)) : ℝ≥0) : ℝ) = _
  rw [min_eq_right (Real.toNNReal_le_one.mpr h1), Real.coe_toNNReal _ h0]

include ctx hN in
/-- The probability of a `coin` coordinate is `ρ_c`. -/
theorem expY_coordP_coin (x : {c : V // c ∈ X.listed}) :
    ((X.coordP S ℓ (x, false) : ℝ≥0) : ℝ) = X.rho S ℓ x.1 := by
  have h0 := X.expY_rho_nonneg S ℓ ctx hN x.2
  have h1 : X.rho S ℓ x.1 ≤ 1 := (X.expY_rho_le_kap S ℓ hN x.1).trans (X.expY_kap_le_one ℓ hN)
  show ((min 1 (Real.toNNReal (X.rho S ℓ x.1)) : ℝ≥0) : ℝ) = _
  rw [min_eq_right (Real.toNNReal_le_one.mpr h1), Real.coe_toNNReal _ h0]

end Coord

/- ## 3. Linear forms in the coordinates -/

omit [DecidableEq K] in
theorem expY_mem_Sel {o : X.Coord → Bool} {v : V} :
    v ∈ X.Sel o ↔ ∃ h : v ∈ X.listed, o (⟨v, h⟩, true) = true := by
  unfold State.Sel
  rw [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, (mem_filter.mp hx).2⟩
  · rintro ⟨h, ho⟩
    exact ⟨⟨v, h⟩, mem_filter.mpr ⟨mem_attach _ _, ho⟩, rfl⟩

omit [DecidableEq K] in
theorem expY_Sel_subset (o : X.Coord → Bool) : X.Sel o ⊆ X.listed := fun _ hv =>
  (X.expY_mem_Sel.mp hv).1

omit [DecidableEq K] in
theorem expY_Coin_subset (o : X.Coord → Bool) : X.Coin o ⊆ X.listed := by
  intro v hv
  unfold State.Coin at hv
  obtain ⟨x, -, rfl⟩ := mem_image.mp hv
  exact x.2

omit [DecidableEq K] in
/-- A linear form in the coordinates: the value. -/
theorem expY_wsum (o : X.Coord → Bool) (A B : V → ℝ) :
    wsum (fun e : X.Coord => if e.2 = true then A e.1.1 else B e.1.1) o =
      ∑ v ∈ X.Sel o, A v + ∑ v ∈ X.Coin o, B v := by
  unfold wsum State.Sel State.Coin
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
  rw [sum_add_distrib, sum_image (fun a _ b _ h => Subtype.ext h),
    sum_image (fun a _ b _ h => Subtype.ext h), sum_filter, sum_filter]
  rfl

/-- A linear form in the coordinates: the mean. -/
theorem expY_mean {k a : ℕ} (ctx : RoundCtx k a S ℓ X)
    (hN : NumCond k (eps ℓ) X.om X.lam (sPar a ℓ)) (A B : V → ℝ) :
    ∑ e : X.Coord, (if e.2 = true then A e.1.1 else B e.1.1) * ((X.coordP S ℓ e : ℝ≥0) : ℝ) =
      (∑ v ∈ X.listed, A v) * X.pSel ℓ + ∑ v ∈ X.listed, B v * X.rho S ℓ v := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
  simp only [X.expY_coordP_sel S ℓ hN, X.expY_coordP_coin S ℓ ctx hN]
  rw [sum_add_distrib, sum_mul, ← sum_coe_sort X.listed (fun v => A v * X.pSel ℓ),
    ← sum_coe_sort X.listed (fun v => B v * X.rho S ℓ v)]

/- ## 4. `Y` as a linear form, and its mean (STT_PROOF §6.4) -/

theorem expY_gW_eq_zero {j : ℕ} {c c' : V} (h : c' ∉ X.nbr S j c) : X.gW S j c c' = 0 := by
  unfold State.gW
  rw [card_eq_zero, filter_eq_empty_iff]
  intro R hR hc'
  exact h (mem_biUnion.mpr ⟨R, hR, hc'⟩)

theorem expY_nbr_subset (j : ℕ) (c : V) : X.nbr S j c ⊆ X.listed := by
  intro v hv
  obtain ⟨R, hR, hv⟩ := mem_biUnion.mp hv
  exact ((X.mem_live S).mp ((X.expY_mem_Rj S).mp hR).1).2 (mem_sdiff.mp hv).1

/-- The coefficient of `Sel(v)` in `Y`: `h(v)·1[v ≠ c] + G(cl v)`. -/
noncomputable def expY_A (j : ℕ) (c v : V) : ℝ :=
  (if v = c then 0 else (X.hW S j c v : ℝ)) + (X.GW S j c (S.cl v) : ℝ)

/-- `Y` is a linear form in the coordinates. -/
theorem expY_Y_eq (o : X.Coord → Bool) (j : ℕ) (c : V) :
    (X.Y S o j c : ℝ) = wsum (fun e : X.Coord => if e.2 = true then X.expY_A S j c e.1.1
        else (X.gW S j c e.1.1 : ℝ)) o := by
  rw [X.expY_wsum o (X.expY_A S j c) (fun v => (X.gW S j c v : ℝ))]
  unfold State.Y State.Yz State.Yb State.Yu State.expY_A
  push_cast
  rw [sum_add_distrib]
  have h1 : ∑ c' ∈ X.nbr S j c ∩ X.Coin o, (X.gW S j c c' : ℝ) =
      ∑ v ∈ X.Coin o, (X.gW S j c v : ℝ) := by
    refine sum_subset inter_subset_right (fun v hv hn => ?_)
    have : v ∉ X.nbr S j c := fun h => hn (mem_inter.mpr ⟨h, hv⟩)
    rw [X.expY_gW_eq_zero S this, Nat.cast_zero]
  have h2 : ∑ s ∈ (X.listed.erase c) ∩ X.Sel o, (X.hW S j c s : ℝ) =
      ∑ v ∈ X.Sel o, (if v = c then 0 else (X.hW S j c v : ℝ)) := by
    have hset : (X.listed.erase c) ∩ X.Sel o = (X.Sel o).filter (fun v => ¬ v = c) := by
      ext v
      rw [mem_inter, mem_erase, mem_filter]
      constructor
      · rintro ⟨⟨hne, -⟩, hs⟩
        exact ⟨hs, hne⟩
      · rintro ⟨hs, hne⟩
        exact ⟨⟨hne, X.expY_Sel_subset o hs⟩, hs⟩
    rw [hset, sum_filter]
    exact sum_congr rfl (fun v _ => by rw [ite_not])
  have h3 : X.listed ∩ X.Sel o = X.Sel o := inter_eq_right.mpr (X.expY_Sel_subset o)
  rw [h1, h2, h3]
  ring

/-- `Σ_{s ∈ 𝓛, s ≠ c} h(s) = Σ_{c′ ∈ N} g(c′)·|P(c′) ∖ {c}|`. -/
theorem expY_sum_h (j : ℕ) (c : V) :
    ∑ v ∈ X.listed, (if v = c then 0 else X.hW S j c v) =
      ∑ c' ∈ X.nbr S j c, X.gW S j c c' * ((X.P S c').erase c).card := by
  have h : ∀ c' ∈ X.nbr S j c, X.gW S j c c' * ((X.P S c').erase c).card =
      ∑ _s ∈ (X.P S c').erase c, X.gW S j c c' := by
    intro c' _
    rw [sum_const, smul_eq_mul, mul_comm]
  rw [sum_congr rfl h]
  have h0 : ∑ v ∈ X.listed, (if v = c then 0 else X.hW S j c v) =
      ∑ v ∈ X.listed.erase c, X.hW S j c v := by
    rw [← filter_ne', sum_filter]
    refine sum_congr rfl (fun v _ => ?_)
    by_cases hv : v = c <;> simp [hv]
  rw [h0]
  simp only [hW]
  refine sum_comm' (fun s c' => ?_)
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨hsc, -⟩, hc', hP⟩
    exact ⟨⟨hsc, hP⟩, hc'⟩
  · rintro ⟨⟨hsc, hP⟩, hc'⟩
    exact ⟨⟨hsc, (mem_filter.mp hP).1⟩, hc', hP⟩

/-- (6.3): `(j−1)·d·(κ − p + ε) ≤ E Y ≤ (j−1)·d·(κ + ε)`. -/
theorem expY_mean_bounds {k a : ℕ} (ctx : RoundCtx k a S ℓ X)
    (hN : NumCond k (eps ℓ) X.om X.lam (sPar a ℓ)) {c : V} {j : ℕ}
    (hj2 : 2 ≤ j)
    (hg : ∑ c' ∈ X.nbr S j c, X.gW S j c c' = (j - 1) * X.d S j c)
    (hG : ∑ f ∈ X.U, X.GW S j c f = (j - 1) * X.d S j c) :
    ((j : ℝ) - 1) * X.d S j c * (X.kap ℓ - X.pSel ℓ + eps ℓ) ≤
      ∑ e : X.Coord, (if e.2 = true then X.expY_A S j c e.1.1 else (X.gW S j c e.1.1 : ℝ)) *
        ((X.coordP S ℓ e : ℝ≥0) : ℝ) ∧
    ∑ e : X.Coord, (if e.2 = true then X.expY_A S j c e.1.1 else (X.gW S j c e.1.1 : ℝ)) *
        ((X.coordP S ℓ e : ℝ≥0) : ℝ) ≤ ((j : ℝ) - 1) * X.d S j c * (X.kap ℓ + eps ℓ) := by
  rw [X.expY_mean S ℓ ctx hN (X.expY_A S j c) (fun v => (X.gW S j c v : ℝ))]
  have hj1 : 1 ≤ j := by omega
  have hgR : ∑ c' ∈ X.nbr S j c, (X.gW S j c c' : ℝ) = ((j : ℝ) - 1) * X.d S j c := by
    have := congrArg (Nat.cast : ℕ → ℝ) hg
    push_cast [Nat.cast_sub hj1] at this
    exact this
  have hGR : ∑ f ∈ X.U, (X.GW S j c f : ℝ) = ((j : ℝ) - 1) * X.d S j c := by
    have := congrArg (Nat.cast : ℕ → ℝ) hG
    push_cast [Nat.cast_sub hj1] at this
    exact this
  have hA : ∑ v ∈ X.listed, X.expY_A S j c v =
      ∑ c' ∈ X.nbr S j c, (X.gW S j c c' : ℝ) * (((X.P S c').erase c).card : ℝ) +
        X.lam * (((j : ℝ) - 1) * X.d S j c) := by
    unfold State.expY_A
    rw [sum_add_distrib]
    congr 1
    · have := congrArg (Nat.cast : ℕ → ℝ) (X.expY_sum_h S j c)
      push_cast at this
      exact this
    · have := congrArg (Nat.cast : ℕ → ℝ) (X.expY_sum_listed S ctx.isState.1 (X.GW S j c))
      push_cast at this
      rw [this, hGR]
  have hB : ∑ v ∈ X.listed, (X.gW S j c v : ℝ) * X.rho S ℓ v =
      ∑ c' ∈ X.nbr S j c, (X.gW S j c c' : ℝ) * X.rho S ℓ c' := by
    symm
    refine sum_subset (X.expY_nbr_subset S j c) (fun v _ hn => ?_)
    rw [X.expY_gW_eq_zero S hn, Nat.cast_zero, zero_mul]
  have hE : (∑ v ∈ X.listed, X.expY_A S j c v) * X.pSel ℓ +
      ∑ v ∈ X.listed, (X.gW S j c v : ℝ) * X.rho S ℓ v =
      ∑ c' ∈ X.nbr S j c, (X.gW S j c c' : ℝ) *
        (X.rho S ℓ c' + X.pSel ℓ * (((X.P S c').erase c).card : ℝ)) +
        ((j : ℝ) - 1) * X.d S j c * eps ℓ := by
    rw [hA, hB, add_mul, sum_mul, add_right_comm, ← sum_add_distrib,
      ← X.expY_pSel_mul_lam ℓ hN]
    congr 1
    · exact sum_congr rfl (fun c' _ => by ring)
    · ring
  rw [hE]
  have hp := X.expY_pSel_nonneg ℓ hN
  have hterm : ∀ c' ∈ X.nbr S j c,
      (X.gW S j c c' : ℝ) * (X.kap ℓ - X.pSel ℓ) ≤ (X.gW S j c c' : ℝ) *
        (X.rho S ℓ c' + X.pSel ℓ * (((X.P S c').erase c).card : ℝ)) ∧
      (X.gW S j c c' : ℝ) * (X.rho S ℓ c' + X.pSel ℓ * (((X.P S c').erase c).card : ℝ)) ≤
        (X.gW S j c c' : ℝ) * X.kap ℓ := by
    intro c' _
    have h1 : (((X.P S c').erase c).card : ℝ) ≤ (X.P S c').card := by
      exact_mod_cast card_erase_le
    have h2 : ((X.P S c').card : ℝ) ≤ (((X.P S c').erase c).card : ℝ) + 1 := by
      have := pred_card_le_card_erase (s := X.P S c') (a := c)
      have h3 : (X.P S c').card ≤ ((X.P S c').erase c).card + 1 := by omega
      exact_mod_cast h3
    have hg0 : (0 : ℝ) ≤ (X.gW S j c c' : ℝ) := Nat.cast_nonneg _
    unfold State.rho
    constructor
    · apply mul_le_mul_of_nonneg_left _ hg0
      nlinarith
    · apply mul_le_mul_of_nonneg_left _ hg0
      nlinarith
  constructor
  · have := sum_le_sum (fun c' hc' => (hterm c' hc').1)
    rw [← sum_mul, hgR] at this
    linarith
  · have := sum_le_sum (fun c' hc' => (hterm c' hc').2)
    rw [← sum_mul, hgR] at this
    linarith

/-- (6.4): `Y ≥ (j−1)(κ + ε)·d_j(c) − 2δ·εωλ^(j−1)` except with probability `e^{-s}`. -/
theorem expY_main {k a : ℕ} (ctx : RoundCtx k a S ℓ X)
    (hN : NumCond k (eps ℓ) X.om X.lam (sPar a ℓ)) {c : V} (hc : c ∈ X.listed) {j : ℕ}
    (hj2 : 2 ≤ j) (hj4 : j ≤ 4)
    (hg : ∑ c' ∈ X.nbr S j c, X.gW S j c c' = (j - 1) * X.d S j c)
    (hG : ∑ f ∈ X.U, X.GW S j c f = (j - 1) * X.d S j c)
    (hgk : ∀ c', X.gW S j c c' ≤ k) (hGk : ∀ f ∈ X.U, X.GW S j c f ≤ k)
    (hhk : ∀ s, s ≠ c → X.hW S j c s ≤ k ^ 2) :
    (((X.law S ℓ).probability (fun o =>
      (X.Y S o j c : ℝ) < ((j : ℝ) - 1) * (X.kap ℓ + eps ℓ) * X.d S j c - 2 * X.err ℓ j) :
        ℝ≥0) : ℝ) ≤ Real.exp (-sPar a ℓ) := by
  obtain ⟨hlo, hhi⟩ := X.expY_mean_bounds S ℓ ctx hN (c := c) hj2 hg hG
  have hε0 := hN.eps_pos
  have hω := hN.om_gt
  have hl := hN.lam_ge
  have hs := hN.s_ge
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hN.k_ge
  have hδ : (0 : ℝ) < delta := by unfold delta; norm_num
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hd0 : (0 : ℝ) ≤ (X.d S j c : ℝ) := Nat.cast_nonneg _
  have hD0 : 0 ≤ ((j : ℝ) - 1) * X.d S j c := mul_nonneg (by linarith) hd0
  have hΛl : (X.lam : ℝ) ≤ (X.lam : ℝ) ^ (j - 1) := le_self_pow₀ hl (by omega)
  have hDle := X.expY_deg_le S ctx.isState hc hj2 hj4
  have herr : X.err ℓ j = delta * eps ℓ * X.om * (X.lam : ℝ) ^ (j - 1) := rfl
  have hkap : X.kap ℓ = eps ℓ * X.om := rfl
  have hp0 := X.expY_pSel_nonneg ℓ hN
  have hpδ : X.pSel ℓ ≤ eps ℓ * delta := by
    have h3 := hN.n3
    have e : X.pSel ℓ = eps ℓ * (1 / X.lam) := by unfold State.pSel; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h3 hε0.le
  generalize hΛ : (X.lam : ℝ) ^ (j - 1) = Λ at *
  generalize hDd : ((j : ℝ) - 1) * X.d S j c = D at *
  have hΛ1 : 1 ≤ Λ := hl.trans hΛl
  have hωΛ : 0 ≤ X.om * Λ := by nlinarith
  have hDp : D * X.pSel ℓ ≤ X.err ℓ j := by
    rw [herr]
    calc D * X.pSel ℓ ≤ (X.om * Λ) * (eps ℓ * delta) := mul_le_mul hDle hpδ hp0 hωΛ
      _ = delta * eps ℓ * X.om * Λ := by ring
  have hA0 : 0 < eps ℓ * X.om * Λ := by
    have : 0 < X.om := by linarith
    positivity
  have ht : 0 < X.err ℓ j := by
    rw [herr]
    have : 0 < X.om := by linarith
    positivity
  have hb : (0 : ℝ) < (k : ℝ) ^ 2 + k := by positivity
  have hcoef : ∀ e : X.Coord,
      0 ≤ (if e.2 = true then X.expY_A S j c e.1.1 else (X.gW S j c e.1.1 : ℝ)) ∧
      (if e.2 = true then X.expY_A S j c e.1.1 else (X.gW S j c e.1.1 : ℝ)) ≤
        (k : ℝ) ^ 2 + k := by
    rintro ⟨x, b⟩
    cases b
    · simp only [Bool.false_eq_true, if_false]
      refine ⟨Nat.cast_nonneg _, ?_⟩
      have : (X.gW S j c x.1 : ℝ) ≤ k := by exact_mod_cast hgk x.1
      nlinarith
    · simp only [if_true]
      unfold State.expY_A
      have hG1 : (X.GW S j c (S.cl x.1) : ℝ) ≤ k := by
        exact_mod_cast hGk _ (X.expY_listed S ctx.isState.1 x.2).1
      have hG0 : (0 : ℝ) ≤ (X.GW S j c (S.cl x.1) : ℝ) := Nat.cast_nonneg _
      by_cases hx : x.1 = c
      · rw [if_pos hx]
        constructor
        · linarith
        · nlinarith
      · rw [if_neg hx]
        have hh : (X.hW S j c x.1 : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hhk x.1 hx
        have hh0 : (0 : ℝ) ≤ (X.hW S j c x.1 : ℝ) := Nat.cast_nonneg _
        constructor
        · linarith
        · linarith
  have hμ : ∑ e : X.Coord,
      (if e.2 = true then X.expY_A S j c e.1.1 else (X.gW S j c e.1.1 : ℝ)) *
        ((X.coordP S ℓ e : ℝ≥0) : ℝ) ≤ X.om * Λ * (eps ℓ * (X.om + 1)) := by
    refine hhi.trans ?_
    rw [hkap]
    have h1 : eps ℓ * X.om + eps ℓ = eps ℓ * (X.om + 1) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right hDle (by nlinarith)
  have hB := bernsteinLower X.Coord (X.coordP S ℓ) (fun _ => min_le_left _ _)
    (fun e : X.Coord => if e.2 = true then X.expY_A S j c e.1.1 else (X.gW S j c e.1.1 : ℝ))
    ((k : ℝ) ^ 2 + k) (X.om * Λ * (eps ℓ * (X.om + 1))) (X.err ℓ j) hb hcoef hμ ht
  refine le_trans ?_ (hB.trans ?_)
  · have hmono : (X.law S ℓ).probability (fun o =>
        (X.Y S o j c : ℝ) < ((j : ℝ) - 1) * (X.kap ℓ + eps ℓ) * X.d S j c - 2 * X.err ℓ j) ≤
        (independentBits (X.coordP S ℓ) (fun _ => min_le_left _ _)).probability (fun o =>
          wsum (fun e : X.Coord => if e.2 = true then X.expY_A S j c e.1.1
            else (X.gW S j c e.1.1 : ℝ)) o ≤
          (∑ e : X.Coord, (if e.2 = true then X.expY_A S j c e.1.1
            else (X.gW S j c e.1.1 : ℝ)) * ((X.coordP S ℓ e : ℝ≥0) : ℝ)) - X.err ℓ j) := by
      apply probability_mono
      intro o ho
      rw [X.expY_Y_eq S o j c] at ho
      have e1 : ((j : ℝ) - 1) * (X.kap ℓ + eps ℓ) * X.d S j c = D * (X.kap ℓ + eps ℓ) := by
        rw [← hDd]
        ring
      rw [e1] at ho
      nlinarith
    exact_mod_cast hmono
  · apply Real.exp_le_exp.mpr
    have hpos : 0 < 2 * ((k : ℝ) ^ 2 + k) * (X.om * Λ * (eps ℓ * (X.om + 1))) := by
      have : 0 < X.om := by linarith
      positivity
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hpos]
    have h7 := hN.n7
    have hq : 2 * sPar a ℓ * ((k : ℝ) ^ 2 + k) * (X.om + 1) ≤
        delta ^ 2 * eps ℓ * X.om * Λ := by
      have s1 : 2 * sPar a ℓ * ((k : ℝ) ^ 2 + k) * (X.om + 1) ≤
          2 * sPar a ℓ * ((k : ℝ) ^ 2 + k) * (9 * X.om) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have s2 : 18 * ((k : ℝ) ^ 2 + k) * sPar a ℓ * X.om ≤
          delta ^ 2 * (eps ℓ * X.lam) * X.om :=
        mul_le_mul_of_nonneg_right h7 (by linarith)
      have s3 : delta ^ 2 * eps ℓ * X.om * X.lam ≤ delta ^ 2 * eps ℓ * X.om * Λ :=
        mul_le_mul_of_nonneg_left hΛl (by have : 0 < X.om := by linarith
                                          positivity)
      nlinarith
    have := mul_le_mul_of_nonneg_left hq hA0.le
    rw [herr]
    calc sPar a ℓ * (2 * ((k : ℝ) ^ 2 + k) * (X.om * Λ * (eps ℓ * (X.om + 1))))
        = eps ℓ * X.om * Λ * (2 * sPar a ℓ * ((k : ℝ) ^ 2 + k) * (X.om + 1)) := by ring
      _ ≤ eps ℓ * X.om * Λ * (delta ^ 2 * eps ℓ * X.om * Λ) := this
      _ = (delta * eps ℓ * X.om * Λ) ^ 2 := by ring

/- ## 5. `Dist₂`: the `sel` coordinates of a set of candidates -/

/-- The `sel` coordinates of a set of candidates. -/
def expY_emb (Q : Finset V) : Finset X.Coord :=
  (X.listed.attach.filter (fun x => x.1 ∈ Q)).image (fun x => (x, true))

theorem expY_mem_emb {Q : Finset V} {e : X.Coord} :
    e ∈ X.expY_emb Q ↔ e.2 = true ∧ e.1.1 ∈ Q := by
  unfold State.expY_emb
  rw [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, (mem_filter.mp hx).2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨e.1, mem_filter.mpr ⟨mem_attach _ _, h2⟩, Prod.ext rfl h1.symm⟩

/-- A set of coordinates inside `emb Q` is the image of a subset of `Q` of the same size. -/
theorem expY_proj_subset {T : Finset X.Coord} {Q : Finset V} (h : T ⊆ X.expY_emb Q) :
    T.image (fun e : X.Coord => e.1.1) ⊆ Q ∧
      (T.image (fun e : X.Coord => e.1.1)).card = T.card := by
  constructor
  · intro v hv
    obtain ⟨e, he, rfl⟩ := mem_image.mp hv
    exact (X.expY_mem_emb.mp (h he)).2
  · apply card_image_of_injOn
    intro e he e' he' hee
    have h1 := (X.expY_mem_emb.mp (h (mem_coe.mp he))).1
    have h2 := (X.expY_mem_emb.mp (h (mem_coe.mp he'))).1
    exact Prod.ext (Subtype.ext hee) (h1.trans h2.symm)

theorem expY_proj_emb {Q : Finset V} (hQ : Q ⊆ X.listed) :
    (X.expY_emb Q).image (fun e : X.Coord => e.1.1) = Q := by
  ext v
  rw [mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact (X.expY_mem_emb.mp he).2
  · intro hv
    exact ⟨(⟨v, hQ hv⟩, true), X.expY_mem_emb.mpr ⟨rfl, hv⟩, rfl⟩

theorem expY_card_emb {Q : Finset V} (hQ : Q ⊆ X.listed) : (X.expY_emb Q).card = Q.card := by
  have h := (X.expY_proj_subset (subset_refl (X.expY_emb Q))).2
  rw [X.expY_proj_emb hQ] at h
  exact h.symm

theorem expY_emb_inj {Q Q' : Finset V} (hQ : Q ⊆ X.listed) (hQ' : Q' ⊆ X.listed)
    (h : X.expY_emb Q = X.expY_emb Q') : Q = Q' := by
  rw [← X.expY_proj_emb hQ, ← X.expY_proj_emb hQ', h]

/-- `emb Q` is selected (as a set of coordinates) iff `Q ⊆ Sel`. -/
theorem expY_emb_selected (o : X.Coord → Bool) {Q : Finset V} (hQ : Q ⊆ X.listed) :
    X.expY_emb Q ⊆ selectedByBits o ↔ Q ⊆ X.Sel o := by
  constructor
  · intro h v hv
    have := h ((X.expY_mem_emb (e := (⟨v, hQ hv⟩, true))).mpr ⟨rfl, hv⟩)
    exact X.expY_mem_Sel.mpr ⟨hQ hv, mem_selectedByBits_iff.mp this⟩
  · intro h e he
    obtain ⟨h1, h2⟩ := X.expY_mem_emb.mp he
    obtain ⟨hl, ho⟩ := X.expY_mem_Sel.mp (h h2)
    rw [mem_selectedByBits_iff]
    obtain ⟨⟨v, hv⟩, b⟩ := e
    simp only at h1
    subst h1
    exact ho

/-- The probability that the rest of `emb Q` is selected. -/
theorem expY_prod_emb {k a : ℕ} (hN : NumCond k (eps ℓ) X.om X.lam (sPar a ℓ)) {Q : Finset V}
    {T : Finset X.Coord} (hT : T ⊆ X.expY_emb Q) (hQ : Q ⊆ X.listed) :
    ∏ e ∈ X.expY_emb Q \ T, ((X.coordP S ℓ e : ℝ≥0) : ℝ) = X.pSel ℓ ^ (Q.card - T.card) := by
  have h : ∀ e ∈ X.expY_emb Q \ T, ((X.coordP S ℓ e : ℝ≥0) : ℝ) = X.pSel ℓ := by
    intro e he
    have h1 := (X.expY_mem_emb.mp (mem_sdiff.mp he).1).1
    obtain ⟨x, b⟩ := e
    simp only at h1
    subst h1
    exact X.expY_coordP_sel S ℓ hN x
  rw [prod_congr rfl h, prod_const, card_sdiff_of_subset hT, X.expY_card_emb hQ]

/- ## 6. `Dist₂`: the family of §6.6 and its counts -/

/-- The family of §6.6 for the residue size `i`: the indices `(s, R′, R)` with `s ∈ 𝓛`,
`R′ ∈ 𝓡_i(s)`, and `R ∈ 𝓡_j(c)` with a member of `𝓞(R)` in `L(cl s)` (there are `G(cl s)` such
`R`; this is the multiplicity `1 ≤ r ≤ G(cl s)` of the paper).  The set of the index is
`emb (res R′)`. -/
def expY_fam (i j : ℕ) (c : V) : Finset (Σ _ : V, Finset V × Finset V) :=
  X.listed.sigma (fun s => X.Rj S i s ×ˢ
    (X.Rj S j c).filter (fun R => (X.others S c R ∩ X.L (S.cl s)).Nonempty))

theorem expY_mem_fam {i j : ℕ} {c : V} {t : Σ _ : V, Finset V × Finset V} :
    t ∈ X.expY_fam S i j c ↔ t.1 ∈ X.listed ∧ t.2.1 ∈ X.Rj S i t.1 ∧
      t.2.2 ∈ (X.Rj S j c).filter (fun R => (X.others S c R ∩ X.L (S.cl t.1)).Nonempty) := by
  unfold State.expY_fam
  rw [mem_sigma, mem_product]

/-- The number of the members with a property of `(s, R′)`. -/
theorem expY_fam_card (i j : ℕ) (c : V) (q : V → Finset V → Prop) [∀ s R, Decidable (q s R)] :
    ((X.expY_fam S i j c).filter (fun t => q t.1 t.2.1)).card =
      ∑ s ∈ X.listed, X.GW S j c (S.cl s) * ((X.Rj S i s).filter (q s)).card := by
  rw [card_filter]
  unfold State.expY_fam
  rw [sum_sigma]
  refine sum_congr rfl (fun s _ => ?_)
  rw [sum_product, card_filter, mul_sum]
  refine sum_congr rfl (fun R _ => ?_)
  show ∑ _x ∈ (X.Rj S j c).filter (fun R' => (X.others S c R' ∩ X.L (S.cl s)).Nonempty),
    (if q s R then 1 else 0) = _
  rw [sum_const, smul_eq_mul]
  rfl

/-- `|family| = Σ_{s ∈ 𝓛} G(cl s)·d_i(s)`. -/
theorem expY_fam_card_all (i j : ℕ) (c : V) :
    (X.expY_fam S i j c).card = ∑ s ∈ X.listed, X.GW S j c (S.cl s) * X.d S i s := by
  unfold State.expY_fam
  rw [card_sigma]
  refine sum_congr rfl (fun s _ => ?_)
  rw [card_product, mul_comm]
  rfl

/-- Double count: `Σ_{s ∈ 𝓛} #{R ∈ 𝓡_i(s) : q R} = i·#{R live : |res R| = i, q R}`. -/
theorem expY_double (i : ℕ) (q : Finset V → Prop) [DecidablePred q] :
    ∑ s ∈ X.listed, ((X.Rj S i s).filter q).card =
      i * ((X.live S).filter (fun R => (X.res S R).card = i ∧ q R)).card := by
  have h1 : ∀ s ∈ X.listed, ((X.Rj S i s).filter q).card =
      ∑ _R ∈ (X.Rj S i s).filter q, 1 := fun s _ => card_eq_sum_ones _
  rw [sum_congr rfl h1]
  have h2 : ∑ s ∈ X.listed, ∑ _R ∈ (X.Rj S i s).filter q, 1 =
      ∑ R ∈ (X.live S).filter (fun R => (X.res S R).card = i ∧ q R), ∑ _s ∈ X.res S R, 1 := by
    refine sum_comm' (fun s R => ?_)
    simp only [mem_filter, State.Rj]
    constructor
    · rintro ⟨-, ⟨hl, hs, hc⟩, hq⟩
      exact ⟨hs, hl, hc, hq⟩
    · rintro ⟨hs, hl, hc, hq⟩
      exact ⟨((X.mem_live S).mp hl).2 hs, ⟨hl, hs, hc⟩, hq⟩
  rw [h2]
  have h3 : ∀ R ∈ (X.live S).filter (fun R => (X.res S R).card = i ∧ q R),
      ∑ _s ∈ X.res S R, 1 = i := fun R hR => by
    rw [← card_eq_sum_ones]
    exact (mem_filter.mp hR).2.1
  rw [sum_congr rfl h3, sum_const, smul_eq_mul, mul_comm]

/-- The members through a set `T` of candidates: at most `k·i·#{R live : |res R| = i, T ⊆ res R}`. -/
theorem expY_fam_card_through {k : ℕ} (hS : X.Struct S) {i j : ℕ} {c : V}
    (hGk : ∀ f ∈ X.U, X.GW S j c f ≤ k) (T : Finset V) :
    ((X.expY_fam S i j c).filter (fun t => T ⊆ X.res S t.2.1)).card ≤
      k * (i * ((X.live S).filter (fun R => (X.res S R).card = i ∧ T ⊆ X.res S R)).card) := by
  rw [X.expY_fam_card S i j c (fun _ R => T ⊆ X.res S R),
    ← X.expY_double S i (fun R => T ⊆ X.res S R), mul_sum]
  exact sum_le_sum (fun s hs => Nat.mul_le_mul_right _ (hGk _ (X.expY_listed S hS hs).1))

/- ## 7. `Dist₂`: the conditional means of Lemma T -/

/-- The bounds `µ₀ = ε²ω²λ^(j−1)`, `µ₁ = 2kεω`, `µ₂ = µ₃ = 4k²p` of §6.6. -/
noncomputable def expY_mu (k j l : ℕ) : ℝ :=
  if l = 0 then eps ℓ ^ 2 * X.om ^ 2 * (X.lam : ℝ) ^ (j - 1)
  else if l = 1 then 2 * k * eps ℓ * X.om else 4 * (k : ℝ) ^ 2 * X.pSel ℓ

omit [DecidableEq V] in
theorem expY_mu_zero (k j : ℕ) :
    X.expY_mu ℓ k j 0 = eps ℓ ^ 2 * X.om ^ 2 * (X.lam : ℝ) ^ (j - 1) := by
  unfold State.expY_mu
  rw [if_pos rfl]

omit [DecidableEq V] in
theorem expY_mu_one (k j : ℕ) : X.expY_mu ℓ k j 1 = 2 * k * eps ℓ * X.om := by
  unfold State.expY_mu
  rw [if_neg one_ne_zero, if_pos rfl]

omit [DecidableEq V] in
theorem expY_mu_ge (k j : ℕ) {l : ℕ} (hl : 2 ≤ l) :
    X.expY_mu ℓ k j l = 4 * (k : ℝ) ^ 2 * X.pSel ℓ := by
  unfold State.expY_mu
  rw [if_neg (by omega), if_neg (by omega)]

/-- `µ(∅)`: `|family|·p^i ≤ ε²ω²λ^(j−1)`. -/
theorem expY_fam_mu0 {k a : ℕ} (ctx : RoundCtx k a S ℓ X)
    (hN : NumCond k (eps ℓ) X.om X.lam (sPar a ℓ)) {c : V} (hc : c ∈ X.listed) {j : ℕ}
    (hj2 : 2 ≤ j) (hj4 : j ≤ 4) (hG : ∑ f ∈ X.U, X.GW S j c f = (j - 1) * X.d S j c)
    {i : ℕ} (hi2 : 2 ≤ i) (hi4 : i ≤ 4) :
    ((X.expY_fam S i j c).card : ℝ) * X.pSel ℓ ^ i ≤
      eps ℓ ^ 2 * X.om ^ 2 * (X.lam : ℝ) ^ (j - 1) := by
  have hε0 := hN.eps_pos
  have hε1 := hN.eps_le
  have hl := hN.lam_ge
  have hl0 : (0 : ℝ) < X.lam := by linarith
  have hω : 0 < X.om := by linarith [hN.om_gt]
  have hp0 := X.expY_pSel_nonneg ℓ hN
  have hDle := X.expY_deg_le S ctx.isState hc hj2 hj4
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hD0 : 0 ≤ ((j : ℝ) - 1) * X.d S j c := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hsum : (∑ s ∈ X.listed, (X.GW S j c (S.cl s) : ℝ)) =
      X.lam * (((j : ℝ) - 1) * X.d S j c) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (X.expY_sum_listed S ctx.isState.1 (X.GW S j c))
    rw [hG] at h
    push_cast [Nat.cast_sub (by omega : 1 ≤ j)] at h
    exact h
  have hcard : ((X.expY_fam S i j c).card : ℝ) ≤
      X.lam * (((j : ℝ) - 1) * X.d S j c) * (X.om * (X.lam : ℝ) ^ (i - 1)) := by
    rw [X.expY_fam_card_all S i j c, ← hsum, sum_mul]
    push_cast
    refine sum_le_sum (fun s hs => ?_)
    have h1 := X.expY_deg_le S ctx.isState hs hi2 hi4
    have h2 : (1 : ℝ) ≤ (i : ℝ) - 1 := by
      have : (2 : ℝ) ≤ i := by exact_mod_cast hi2
      linarith
    have h3 : (0 : ℝ) ≤ (X.d S i s : ℝ) := Nat.cast_nonneg _
    have h4 : (X.d S i s : ℝ) ≤ X.om * (X.lam : ℝ) ^ (i - 1) := by nlinarith
    exact mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
  have hp : X.pSel ℓ ^ i = eps ℓ ^ i / (X.lam : ℝ) ^ i := by
    unfold State.pSel
    rw [div_pow]
  have hpow : (X.lam : ℝ) ^ i = X.lam * (X.lam : ℝ) ^ (i - 1) := by
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ']
  have hεi : eps ℓ ^ i ≤ eps ℓ ^ 2 := pow_le_pow_of_le_one hε0.le hε1 hi2
  have hL1 : 0 < (X.lam : ℝ) ^ (i - 1) := pow_pos hl0 _
  generalize (X.lam : ℝ) ^ (i - 1) = L1 at *
  generalize (X.lam : ℝ) ^ (j - 1) = Λ at *
  generalize ((j : ℝ) - 1) * X.d S j c = D at *
  calc ((X.expY_fam S i j c).card : ℝ) * X.pSel ℓ ^ i
      ≤ X.lam * D * (X.om * L1) * X.pSel ℓ ^ i :=
        mul_le_mul_of_nonneg_right hcard (pow_nonneg hp0 i)
    _ = D * X.om * eps ℓ ^ i := by
        rw [hp, hpow]
        field_simp
    _ ≤ X.om * Λ * X.om * eps ℓ ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hDle hω.le) hεi (pow_nonneg hε0.le i)
          (by nlinarith [mul_nonneg hD0 hω.le])
    _ = eps ℓ ^ 2 * X.om ^ 2 * Λ := by ring

/-- `µ({x})`: at most `2kεω`. -/
theorem expY_fam_mu1 {k a : ℕ} (ctx : RoundCtx k a S ℓ X)
    (hN : NumCond k (eps ℓ) X.om X.lam (sPar a ℓ)) {i j : ℕ} {c : V}
    (hGk : ∀ f ∈ X.U, X.GW S j c f ≤ k) (hi2 : 2 ≤ i) (hi4 : i ≤ 4) {x : V}
    (hx : x ∈ X.listed) :
    (((X.expY_fam S i j c).filter (fun t => {x} ⊆ X.res S t.2.1)).card : ℝ) *
      X.pSel ℓ ^ (i - 1) ≤ 2 * k * eps ℓ * X.om := by
  have hε0 := hN.eps_pos
  have hε1 := hN.eps_le
  have hl := hN.lam_ge
  have hl0 : (0 : ℝ) < X.lam := by linarith
  have hω : 0 < X.om := by linarith [hN.om_gt]
  have hp0 := X.expY_pSel_nonneg ℓ hN
  have hN1 := X.expY_fam_card_through S ctx.isState.1 (i := i) hGk {x}
  have hsub : ((X.live S).filter (fun R => (X.res S R).card = i ∧ {x} ⊆ X.res S R)).card ≤
      X.d S i x := by
    apply card_le_card
    intro R hR
    obtain ⟨hl, hc, hx⟩ := mem_filter.mp hR
    exact (X.expY_mem_Rj S).mpr ⟨hl, singleton_subset_iff.mp hx, hc⟩
  have h1 := X.expY_deg_le S ctx.isState hx hi2 hi4
  have hNr : (((X.expY_fam S i j c).filter (fun t => {x} ⊆ X.res S t.2.1)).card : ℝ) ≤
      (k : ℝ) * ((i : ℝ) * X.d S i x) := by
    exact_mod_cast hN1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsub))
  have hi2R : (2 : ℝ) ≤ i := by exact_mod_cast hi2
  have hd0 : (0 : ℝ) ≤ (X.d S i x : ℝ) := Nat.cast_nonneg _
  have h2 : (i : ℝ) * X.d S i x ≤ 2 * (X.om * (X.lam : ℝ) ^ (i - 1)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hi2R) hd0]
  have hp : X.pSel ℓ ^ (i - 1) = eps ℓ ^ (i - 1) / (X.lam : ℝ) ^ (i - 1) := by
    unfold State.pSel
    rw [div_pow]
  have hεi : eps ℓ ^ (i - 1) ≤ eps ℓ := pow_le_of_le_one hε0.le hε1 (by omega)
  have hL1 : 0 < (X.lam : ℝ) ^ (i - 1) := pow_pos hl0 _
  generalize (X.lam : ℝ) ^ (i - 1) = L1 at *
  calc (((X.expY_fam S i j c).filter (fun t => {x} ⊆ X.res S t.2.1)).card : ℝ) *
        X.pSel ℓ ^ (i - 1)
      ≤ (k : ℝ) * (2 * (X.om * L1)) * X.pSel ℓ ^ (i - 1) :=
        mul_le_mul_of_nonneg_right
          (hNr.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))) (pow_nonneg hp0 _)
    _ = 2 * k * X.om * eps ℓ ^ (i - 1) := by
        rw [hp]
        field_simp
    _ ≤ 2 * k * X.om * eps ℓ := mul_le_mul_of_nonneg_left hεi (by positivity)
    _ = 2 * k * eps ℓ * X.om := by ring

/-- `µ(T)` for `|T| ≥ 2`: at most `4k²p`. -/
theorem expY_fam_mu2 {k a : ℕ} (ctx : RoundCtx k a S ℓ X)
    (hN : NumCond k (eps ℓ) X.om X.lam (sPar a ℓ))
    (hK2 : ∀ T : Finset V, T ⊆ X.listed → 2 ≤ T.card →
      ((X.live S).filter (fun R => T ⊆ R)).card ≤ k) {i j : ℕ} {c : V}
    (hGk : ∀ f ∈ X.U, X.GW S j c f ≤ k) (hi4 : i ≤ 4) {T : Finset V} (hT : T ⊆ X.listed)
    (hT2 : 2 ≤ T.card) (hTi : T.card < i) :
    (((X.expY_fam S i j c).filter (fun t => T ⊆ X.res S t.2.1)).card : ℝ) *
      X.pSel ℓ ^ (i - T.card) ≤ 4 * (k : ℝ) ^ 2 * X.pSel ℓ := by
  have hp0 := X.expY_pSel_nonneg ℓ hN
  have hp1 := X.expY_pSel_le_one ℓ hN
  have hN1 := X.expY_fam_card_through S ctx.isState.1 (i := i) hGk T
  have hsub : ((X.live S).filter (fun R => (X.res S R).card = i ∧ T ⊆ X.res S R)).card ≤ k :=
    (card_le_card (fun R hR => by
      obtain ⟨hl, -, hT'⟩ := mem_filter.mp hR
      exact mem_filter.mpr ⟨hl, hT'.trans (X.res_subset S R)⟩)).trans (hK2 T hT hT2)
  have hNr : (((X.expY_fam S i j c).filter (fun t => T ⊆ X.res S t.2.1)).card : ℝ) ≤
      4 * (k : ℝ) ^ 2 := by
    have h : ((X.expY_fam S i j c).filter (fun t => T ⊆ X.res S t.2.1)).card ≤ k * (4 * k) :=
      hN1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hi4 hsub))
    have h' : (((X.expY_fam S i j c).filter (fun t => T ⊆ X.res S t.2.1)).card : ℝ) ≤
        (k : ℝ) * (4 * k) := by exact_mod_cast h
    have e : (k : ℝ) * (4 * k) = 4 * (k : ℝ) ^ 2 := by ring
    linarith
  have hpp : X.pSel ℓ ^ (i - T.card) ≤ X.pSel ℓ := pow_le_of_le_one hp0 hp1 (by omega)
  exact mul_le_mul hNr hpp (pow_nonneg hp0 _) (by positivity)

/-- The hypothesis `hmu` of Lemma T for the family of §6.6. -/
theorem expY_fam_mu {k a : ℕ} (ctx : RoundCtx k a S ℓ X)
    (hN : NumCond k (eps ℓ) X.om X.lam (sPar a ℓ))
    (hK2 : ∀ T : Finset V, T ⊆ X.listed → 2 ≤ T.card →
      ((X.live S).filter (fun R => T ⊆ R)).card ≤ k) {c : V} (hc : c ∈ X.listed) {j : ℕ}
    (hj2 : 2 ≤ j) (hj4 : j ≤ 4) (hG : ∑ f ∈ X.U, X.GW S j c f = (j - 1) * X.d S j c)
    (hGk : ∀ f ∈ X.U, X.GW S j c f ≤ k) {i : ℕ} (hi2 : 2 ≤ i) (hi4 : i ≤ 4)
    (T : Finset X.Coord) (hT : T.card < i) :
    ∑ t ∈ (X.expY_fam S i j c).filter (fun t => T ⊆ X.expY_emb (X.res S t.2.1)),
      ∏ e ∈ X.expY_emb (X.res S t.2.1) \ T, ((X.coordP S ℓ e : ℝ≥0) : ℝ) ≤
        X.expY_mu ℓ k j T.card := by
  have hp0 := X.expY_pSel_nonneg ℓ hN
  have hε0 := hN.eps_pos
  have hω : 0 < X.om := by linarith [hN.om_gt]
  have hterm : ∀ t ∈ (X.expY_fam S i j c).filter (fun t => T ⊆ X.expY_emb (X.res S t.2.1)),
      ∏ e ∈ X.expY_emb (X.res S t.2.1) \ T, ((X.coordP S ℓ e : ℝ≥0) : ℝ) =
        X.pSel ℓ ^ (i - T.card) := by
    intro t ht
    obtain ⟨hfam, hsub⟩ := mem_filter.mp ht
    obtain ⟨-, hR, -⟩ := (X.expY_mem_fam S).mp hfam
    obtain ⟨hl, -, hci⟩ := (X.expY_mem_Rj S).mp hR
    rw [X.expY_prod_emb S ℓ hN hsub ((X.mem_live S).mp hl).2, hci]
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
  have hmu0 : 0 ≤ X.expY_mu ℓ k j T.card := by
    unfold State.expY_mu
    split_ifs <;> positivity
  rcases ((X.expY_fam S i j c).filter
      (fun t => T ⊆ X.expY_emb (X.res S t.2.1))).eq_empty_or_nonempty with hemp | ⟨t₀, ht₀⟩
  · rw [hemp, card_empty, Nat.cast_zero, zero_mul]
    exact hmu0
  obtain ⟨hfam₀, hsub₀⟩ := mem_filter.mp ht₀
  obtain ⟨-, hR₀, -⟩ := (X.expY_mem_fam S).mp hfam₀
  obtain ⟨hl₀, -, -⟩ := (X.expY_mem_Rj S).mp hR₀
  obtain ⟨T', hT'eq⟩ : ∃ T' : Finset V, T' = T.image (fun e : X.Coord => e.1.1) := ⟨_, rfl⟩
  have hT'l : T' ⊆ X.listed := by
    rw [hT'eq]
    exact (X.expY_proj_subset hsub₀).1.trans ((X.mem_live S).mp hl₀).2
  have hT'c : T'.card = T.card := by
    rw [hT'eq]
    exact (X.expY_proj_subset hsub₀).2
  have hle : ((X.expY_fam S i j c).filter
      (fun t => T ⊆ X.expY_emb (X.res S t.2.1))).card ≤
      ((X.expY_fam S i j c).filter (fun t => T' ⊆ X.res S t.2.1)).card :=
    card_le_card (fun t ht => by
      obtain ⟨h1, h2⟩ := mem_filter.mp ht
      refine mem_filter.mpr ⟨h1, ?_⟩
      rw [hT'eq]
      exact (X.expY_proj_subset h2).1)
  have hleR : (((X.expY_fam S i j c).filter
      (fun t => T ⊆ X.expY_emb (X.res S t.2.1))).card : ℝ) * X.pSel ℓ ^ (i - T.card) ≤
      (((X.expY_fam S i j c).filter (fun t => T' ⊆ X.res S t.2.1)).card : ℝ) *
        X.pSel ℓ ^ (i - T.card) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (pow_nonneg hp0 _)
  refine hleR.trans ?_
  rcases Nat.lt_or_ge T.card 1 with h0 | h1
  · have hT0 : T.card = 0 := by omega
    rw [hT0, Nat.sub_zero, X.expY_mu_zero]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp0 _))
      (X.expY_fam_mu0 S ℓ ctx hN hc hj2 hj4 hG hi2 hi4)
    exact_mod_cast card_filter_le _ _
  · rcases Nat.eq_or_lt_of_le h1 with h1 | h2
    · obtain ⟨x, hx⟩ := card_eq_one.mp (hT'c.trans h1.symm)
      rw [← h1, X.expY_mu_one, hx]
      exact X.expY_fam_mu1 S ℓ ctx hN hGk hi2 hi4 (hT'l (hx ▸ mem_singleton_self x))
    · rw [X.expY_mu_ge ℓ k j h2, ← hT'c]
      exact X.expY_fam_mu2 S ℓ ctx hN hK2 hGk hi4 hT'l (by omega) (by omega)

/-- The multiplicity of Lemma T: a set of coordinates occurs for at most `i·k²` indices. -/
theorem expY_fam_mult {k : ℕ} (hS : X.Struct S)
    (hK2 : ∀ T : Finset V, T ⊆ X.listed → 2 ≤ T.card →
      ((X.live S).filter (fun R => T ⊆ R)).card ≤ k) {i j : ℕ} {c : V}
    (hGk : ∀ f ∈ X.U, X.GW S j c f ≤ k) (hi2 : 2 ≤ i) (Q : Finset X.Coord) :
    ((X.expY_fam S i j c).filter (fun t => X.expY_emb (X.res S t.2.1) = Q)).card ≤
      i * k ^ 2 := by
  rcases ((X.expY_fam S i j c).filter
      (fun t => X.expY_emb (X.res S t.2.1) = Q)).eq_empty_or_nonempty with hemp | ⟨t₀, ht₀⟩
  · rw [hemp, card_empty]
    exact Nat.zero_le _
  obtain ⟨hfam₀, hQ₀⟩ := mem_filter.mp ht₀
  obtain ⟨-, hR₀, -⟩ := (X.expY_mem_fam S).mp hfam₀
  obtain ⟨hl₀, -, hc₀⟩ := (X.expY_mem_Rj S).mp hR₀
  have hQl : X.res S t₀.2.1 ⊆ X.listed := ((X.mem_live S).mp hl₀).2
  have hsub : (X.expY_fam S i j c).filter (fun t => X.expY_emb (X.res S t.2.1) = Q) ⊆
      (X.res S t₀.2.1).sigma (fun s => (X.live S).filter (fun R => X.res S t₀.2.1 ⊆ R) ×ˢ
        (X.Rj S j c).filter (fun R => (X.others S c R ∩ X.L (S.cl s)).Nonempty)) := by
    intro t ht
    obtain ⟨hfam, hQ⟩ := mem_filter.mp ht
    obtain ⟨-, hR, hG⟩ := (X.expY_mem_fam S).mp hfam
    obtain ⟨hl, hs, -⟩ := (X.expY_mem_Rj S).mp hR
    have hres : X.res S t.2.1 = X.res S t₀.2.1 :=
      X.expY_emb_inj ((X.mem_live S).mp hl).2 hQl (hQ.trans hQ₀.symm)
    rw [mem_sigma, mem_product]
    refine ⟨?_, mem_filter.mpr ⟨hl, ?_⟩, hG⟩
    · rw [← hres]
      exact hs
    · rw [← hres]
      exact X.res_subset S t.2.1
  refine (card_le_card hsub).trans ?_
  rw [card_sigma]
  calc ∑ s ∈ X.res S t₀.2.1, ((X.live S).filter (fun R => X.res S t₀.2.1 ⊆ R) ×ˢ
          (X.Rj S j c).filter (fun R => (X.others S c R ∩ X.L (S.cl s)).Nonempty)).card
      ≤ ∑ _s ∈ X.res S t₀.2.1, k * k := sum_le_sum (fun s hs => by
        rw [card_product]
        exact Nat.mul_le_mul (hK2 _ hQl (by omega)) (hGk _ (X.expY_listed S hS (hQl hs)).1))
    _ = i * k ^ 2 := by
        rw [sum_const, smul_eq_mul, hc₀]
        ring

/- ## 8. `Dist₂`: the deterministic bound and the tail -/

/-- `Dist₂ ≤ D⁽²⁾ + D⁽³⁾ + D⁽⁴⁾`: a selected blocked candidate has a live conflict with a selected
residue. -/
theorem expY_Dist2_le (hX : X.IsState S) (o : X.Coord → Bool) (j : ℕ) (c : V) :
    X.Dist2 S o j c ≤ ∑ i ∈ ({2, 3, 4} : Finset ℕ),
      ((X.expY_fam S i j c).filter
        (fun t => X.expY_emb (X.res S t.2.1) ⊆ selectedByBits o)).card := by
  classical
  have hS := hX.1
  have h1 : X.Dist2 S o j c = ∑ s ∈ X.listed, X.GW S j c (S.cl s) *
      (if s ∈ X.Sel o ∧ X.Blocked S o s then 1 else 0) := by
    rw [X.expY_sum_fiber S hS (X.GW S j c)
      (fun s => if s ∈ X.Sel o ∧ X.Blocked S o s then 1 else 0)]
    unfold State.Dist2
    refine sum_congr rfl (fun f _ => ?_)
    congr 1
    rw [← card_filter, ← filter_mem_eq_inter, filter_filter]
  have h2 : ∀ i, ((X.expY_fam S i j c).filter
        (fun t => X.expY_emb (X.res S t.2.1) ⊆ selectedByBits o)).card =
      ∑ s ∈ X.listed, X.GW S j c (S.cl s) * ((X.Rj S i s).filter
        (fun R => X.expY_emb (X.res S R) ⊆ selectedByBits o)).card :=
    fun i => X.expY_fam_card S i j c (fun _ R => X.expY_emb (X.res S R) ⊆ selectedByBits o)
  rw [h1, sum_congr rfl (fun i _ => h2 i), sum_comm]
  refine sum_le_sum (fun s _ => ?_)
  rw [← mul_sum]
  apply Nat.mul_le_mul_left
  split_ifs with hb
  · obtain ⟨hsel, R, hR, hsR, hrest⟩ := hb
    have hcard := X.res_card S hX.2.2.2.1 hX.2.2.2.2.1 hR
    have hmem : (X.res S R).card ∈ ({2, 3, 4} : Finset ℕ) := by
      have : (X.res S R).card = 2 ∨ (X.res S R).card = 3 ∨ (X.res S R).card = 4 := by omega
      simpa using this
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hmem)
    apply card_pos.mpr
    refine ⟨R, mem_filter.mpr ⟨(X.expY_mem_Rj S).mpr ⟨hR, hsR, rfl⟩, ?_⟩⟩
    rw [X.expY_emb_selected o ((X.mem_live S).mp hR).2]
    intro v hv
    by_cases hvs : v = s
    · rw [hvs]
      exact hsel
    · exact hrest (mem_sdiff.mpr ⟨hv, by rwa [mem_singleton]⟩)
  · exact Nat.zero_le _

/-- The arithmetic of §6.6: `(4 + 18 + 96)·k²·max(e²µ₀, s)·s³ ≤ δεωλ^(j−1)`, from (n11). -/
theorem expY_dist2_arith {k a : ℕ} (hN : NumCond k (eps ℓ) X.om X.lam (sPar a ℓ)) {j : ℕ}
    (hj2 : 2 ≤ j) :
    4 * (k : ℝ) ^ 2 * max (Real.exp 2 * X.expY_mu ℓ k j 0) (sPar a ℓ) * sPar a ℓ +
      18 * (k : ℝ) ^ 2 * max (Real.exp 2 * X.expY_mu ℓ k j 0) (sPar a ℓ) * sPar a ℓ ^ 2 +
      96 * (k : ℝ) ^ 2 * max (Real.exp 2 * X.expY_mu ℓ k j 0) (sPar a ℓ) * sPar a ℓ ^ 3 ≤
      X.err ℓ j := by
  have hε0 := hN.eps_pos
  have hl := hN.lam_ge
  have hω : 0 < X.om := by linarith [hN.om_gt]
  have hs := hN.s_ge
  have hδ : (0 : ℝ) < delta := by unfold delta; norm_num
  have hΛl : (X.lam : ℝ) ≤ (X.lam : ℝ) ^ (j - 1) := le_self_pow₀ hl (by omega)
  have herr : X.err ℓ j = delta * eps ℓ * X.om * (X.lam : ℝ) ^ (j - 1) := rfl
  rw [herr, X.expY_mu_zero]
  generalize (X.lam : ℝ) ^ (j - 1) = Λ at *
  have hΛ0 : 0 < Λ := by linarith
  have hkey : 118 * (k : ℝ) ^ 2 *
      max (Real.exp 2 * (eps ℓ ^ 2 * X.om ^ 2 * Λ)) (sPar a ℓ) * sPar a ℓ ^ 3 ≤
      delta * eps ℓ * X.om * Λ := by
    rcases le_total (Real.exp 2 * (eps ℓ ^ 2 * X.om ^ 2 * Λ)) (sPar a ℓ) with h | h
    · rw [max_eq_right h]
      have hb := hN.n11b
      have h3 : delta * eps ℓ * X.om * X.lam ≤ delta * eps ℓ * X.om * Λ :=
        mul_le_mul_of_nonneg_left hΛl (by positivity)
      calc 118 * (k : ℝ) ^ 2 * sPar a ℓ * sPar a ℓ ^ 3 = 118 * (k : ℝ) ^ 2 * sPar a ℓ ^ 4 := by
            ring
        _ ≤ delta * eps ℓ * X.om * X.lam := hb
        _ ≤ delta * eps ℓ * X.om * Λ := h3
    · rw [max_eq_left h]
      have ha := hN.n11a
      have h3 := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ eps ℓ * X.om * Λ)
      calc 118 * (k : ℝ) ^ 2 * (Real.exp 2 * (eps ℓ ^ 2 * X.om ^ 2 * Λ)) * sPar a ℓ ^ 3
          = 118 * Real.exp 2 * (k : ℝ) ^ 2 * eps ℓ * X.om * sPar a ℓ ^ 3 *
              (eps ℓ * X.om * Λ) := by ring
        _ ≤ delta * (eps ℓ * X.om * Λ) := h3
        _ = delta * eps ℓ * X.om * Λ := by ring
  have hM0 : 0 ≤ max (Real.exp 2 * (eps ℓ ^ 2 * X.om ^ 2 * Λ)) (sPar a ℓ) :=
    le_trans (by linarith) (le_max_right _ _)
  generalize max (Real.exp 2 * (eps ℓ ^ 2 * X.om ^ 2 * Λ)) (sPar a ℓ) = M at *
  have hkM : 0 ≤ (k : ℝ) ^ 2 * M := by positivity
  have hs1 : sPar a ℓ ≤ sPar a ℓ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hs2 : sPar a ℓ ^ 2 ≤ sPar a ℓ ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  nlinarith [mul_nonneg hkM (sub_nonneg.mpr hs1), mul_nonneg hkM (sub_nonneg.mpr hs2), hkey]

/-- §6.6: `Dist₂ ≤ δ·εωλ^(j−1)` except with probability
`((1 + |E|) + (1 + |E|)² + (1 + |E|)³)·e^{-s}`. -/
theorem expY_dist2_main {k a : ℕ} (ctx : RoundCtx k a S ℓ X)
    (hN : NumCond k (eps ℓ) X.om X.lam (sPar a ℓ))
    (hK2 : ∀ T : Finset V, T ⊆ X.listed → 2 ≤ T.card →
      ((X.live S).filter (fun R => T ⊆ R)).card ≤ k) {c : V} (hc : c ∈ X.listed) {j : ℕ}
    (hj2 : 2 ≤ j) (hj4 : j ≤ 4) (hG : ∑ f ∈ X.U, X.GW S j c f = (j - 1) * X.d S j c)
    (hGk : ∀ f ∈ X.U, X.GW S j c f ≤ k) :
    (((X.law S ℓ).probability (fun o => X.err ℓ j < (X.Dist2 S o j c : ℝ)) : ℝ≥0) : ℝ) ≤
      ((1 + (X.nE : ℝ)) + (1 + (X.nE : ℝ)) ^ 2 + (1 + (X.nE : ℝ)) ^ 3) *
        Real.exp (-sPar a ℓ) := by
  have hs7 := hN.s_ge
  have hs1 : 1 ≤ sPar a ℓ := by linarith
  have hT : ∀ i ∈ ({2, 3, 4} : Finset ℕ), (((X.law S ℓ).probability (fun o =>
      ((i * k ^ 2 : ℕ) : ℝ) * i.factorial *
          ∏ l ∈ range i, max (Real.exp 2 * X.expY_mu ℓ k j l) (sPar a ℓ) <
        (((X.expY_fam S i j c).filter
          (fun t => X.expY_emb (X.res S t.2.1) ⊆ selectedByBits o)).card : ℝ)) : ℝ≥0) : ℝ) ≤
      (1 + (X.nE : ℝ)) ^ (i - 1) * Real.exp (-sPar a ℓ) := by
    intro i hi
    have hi24 : 2 ≤ i ∧ i ≤ 4 := by
      simp only [mem_insert, mem_singleton] at hi
      omega
    refine lemmaT X.Coord (Σ _ : V, Finset V × Finset V) (X.coordP S ℓ)
      (fun _ => min_le_left _ _) (X.expY_fam S i j c) (fun t => X.expY_emb (X.res S t.2.1)) i
      (i * k ^ 2) (X.expY_mu ℓ k j) (sPar a ℓ) (by omega) ?_ ?_ ?_ hs1
    · intro t ht
      obtain ⟨-, hR, -⟩ := (X.expY_mem_fam S).mp ht
      obtain ⟨hl, -, hci⟩ := (X.expY_mem_Rj S).mp hR
      rw [X.expY_card_emb ((X.mem_live S).mp hl).2, hci]
    · exact X.expY_fam_mult S ctx.isState.1 hK2 hGk hi24.1
    · exact X.expY_fam_mu S ℓ ctx hN hK2 hc hj2 hj4 hG hGk hi24.1 hi24.2
  have hU := prob_exists_le_real (X.law S ℓ) ({2, 3, 4} : Finset ℕ)
    (fun i o => ((i * k ^ 2 : ℕ) : ℝ) * i.factorial *
          ∏ l ∈ range i, max (Real.exp 2 * X.expY_mu ℓ k j l) (sPar a ℓ) <
        (((X.expY_fam S i j c).filter
          (fun t => X.expY_emb (X.res S t.2.1) ⊆ selectedByBits o)).card : ℝ))
    (fun i => (1 + (X.nE : ℝ)) ^ (i - 1) * Real.exp (-sPar a ℓ)) hT
  have ht1 : max (Real.exp 2 * X.expY_mu ℓ k j 1) (sPar a ℓ) = sPar a ℓ := by
    apply max_eq_right
    rw [X.expY_mu_one]
    exact le_of_eq_of_le (by ring) hN.n11c
  have ht2 : ∀ l, 2 ≤ l → max (Real.exp 2 * X.expY_mu ℓ k j l) (sPar a ℓ) = sPar a ℓ := by
    intro l hl
    apply max_eq_right
    rw [X.expY_mu_ge ℓ k j hl]
    exact le_of_eq_of_le (by unfold State.pSel; ring) hN.n11d
  have hb : ∑ i ∈ ({2, 3, 4} : Finset ℕ), ((i * k ^ 2 : ℕ) : ℝ) * i.factorial *
        ∏ l ∈ range i, max (Real.exp 2 * X.expY_mu ℓ k j l) (sPar a ℓ) =
      4 * (k : ℝ) ^ 2 * max (Real.exp 2 * X.expY_mu ℓ k j 0) (sPar a ℓ) * sPar a ℓ +
      18 * (k : ℝ) ^ 2 * max (Real.exp 2 * X.expY_mu ℓ k j 0) (sPar a ℓ) * sPar a ℓ ^ 2 +
      96 * (k : ℝ) ^ 2 * max (Real.exp 2 * X.expY_mu ℓ k j 0) (sPar a ℓ) * sPar a ℓ ^ 3 := by
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp only [prod_range_succ, prod_range_zero, one_mul, ht1, ht2 2 le_rfl,
      ht2 3 (by norm_num)]
    norm_num [Nat.factorial]
    ring
  refine le_trans ?_ (hU.trans ?_)
  · have hmono : (X.law S ℓ).probability (fun o => X.err ℓ j < (X.Dist2 S o j c : ℝ)) ≤
        (X.law S ℓ).probability (fun o => ∃ i ∈ ({2, 3, 4} : Finset ℕ),
          ((i * k ^ 2 : ℕ) : ℝ) * i.factorial *
            ∏ l ∈ range i, max (Real.exp 2 * X.expY_mu ℓ k j l) (sPar a ℓ) <
          (((X.expY_fam S i j c).filter
            (fun t => X.expY_emb (X.res S t.2.1) ⊆ selectedByBits o)).card : ℝ)) := by
      apply probability_mono
      intro o ho
      by_contra hcon
      have hall : ∀ i ∈ ({2, 3, 4} : Finset ℕ),
          (((X.expY_fam S i j c).filter
            (fun t => X.expY_emb (X.res S t.2.1) ⊆ selectedByBits o)).card : ℝ) ≤
          ((i * k ^ 2 : ℕ) : ℝ) * i.factorial *
            ∏ l ∈ range i, max (Real.exp 2 * X.expY_mu ℓ k j l) (sPar a ℓ) := by
        intro i hi
        by_contra hlt
        exact hcon ⟨i, hi, not_le.mp hlt⟩
      have h1 : (X.Dist2 S o j c : ℝ) ≤ ∑ i ∈ ({2, 3, 4} : Finset ℕ),
          (((X.expY_fam S i j c).filter
            (fun t => X.expY_emb (X.res S t.2.1) ⊆ selectedByBits o)).card : ℝ) := by
        exact_mod_cast X.expY_Dist2_le S ctx.isState o j c
      have h2 := sum_le_sum hall
      rw [hb] at h2
      have h3 := X.expY_dist2_arith ℓ hN hj2
      linarith
    exact_mod_cast hmono
  · rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
    apply le_of_eq
    norm_num
    ring

end State

end STT

/-- Module R4a, strong form: `STT.ExpectY` without the hypothesis `LocalBounds`.  The threshold
is `ℓ₀ = 0`. -/
theorem expectY_of_numerics : STT.Numerics → STT.DestroyInequality → STT.ExpectY := by
  intro hNum hD k a
  refine ⟨0, ?_⟩
  intro V K _ _ S ℓ X _ ctx c hc j hj2 hj4
  have hN := hNum k a ℓ X.lam X.om ctx.hk ctx.ha ctx.rc
  obtain ⟨-, hg, hG, hgk, hGk, -, hhk⟩ :=
    hD k a V K S ℓ ctx.trimmed X ctx.isState c hc j hj2 hj4
  exact X.expY_main S ℓ ctx hN hc hj2 hj4 hg hG hgk hGk hhk

/-- Module R4a: the frozen target of the work plan. -/
theorem expectY_of :
    STT.LocalBounds → STT.Numerics → STT.DestroyInequality → STT.ExpectY :=
  fun _ hNum hD => expectY_of_numerics hNum hD

/-- Module R4c: the frozen statement `STT.Dist2`.  The threshold is `ℓ₀ = 0`.  Of `LocalBounds`
only (K2) is used; of `DestroyInequality` only the second identity (6.1) and `G ≤ k`. -/
theorem dist2_of :
    STT.LocalBounds → STT.Numerics → STT.DestroyInequality → STT.Dist2 := by
  intro hLB hNum hD k a
  refine ⟨0, ?_⟩
  intro V K _ _ S ℓ X _ ctx c hc j hj2 hj4
  have hN := hNum k a ℓ X.lam X.om ctx.hk ctx.ha ctx.rc
  obtain ⟨-, -, hG, -, hGk, -, -⟩ :=
    hD k a V K S ℓ ctx.trimmed X ctx.isState c hc j hj2 hj4
  obtain ⟨hK2, -⟩ := hLB k a V K S ℓ ctx.trimmed X ctx.isState
  exact X.expY_dist2_main S ℓ ctx hN hK2 hc hj2 hj4 hG hGk

end Erdos1194Log
