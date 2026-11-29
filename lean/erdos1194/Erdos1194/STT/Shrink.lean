import Erdos1194.Bernstein
import Erdos1194.LemmaT
import Erdos1194.STT.Round
import Erdos1194.STT.Destroy
import Erdos1194.STT.Common

/-!
# Erdős 1194, upper side: (B-ii), (B-iii) and Dist₁ of the round (STT_PROOF §6.5, §6.8)

Proved here (no `sorry`):

* `State.shrink_coordP_sel`: under `0 ≤ p ≤ 1` the cut of `coordP` is inactive on a
  Sel-coordinate (the proofs of this file use Sel-coordinates only);
* `State.shrink_bernstein`: (P1) for a linear form `Σ_{v ∈ Sel} g(v)` of the round;
* `State.shrink_lemmaT2`: (P4) with `i = 2` for an indexed family of pairs of listed candidates;
* `State.shrink_bii`: (B-ii); `State.shrink_biii`: (B-iii); `State.shrink_dist1`: Dist₁;
* `claimShrink_of : STT.LocalBounds → STT.Numerics → STT.ClaimShrink`;
* `dist1_of : STT.LocalBounds → STT.Numerics → STT.DestroyInequality → STT.Dist1`.

Encodings.  A set `Q` of listed candidates is the set `shrink_lift Q` of Sel-coordinates.  The
families of Lemma T are indexed by conflicts (not by residues): for (B-iii) the index is a pair
(conflict `R ∈ 𝓡₄(c)`, 2-subset of `𝓞(R)`) in `Σ _ : Finset V, Finset V`; for Dist₁ the index is
(class `f ∈ U`, 2-subset of `L(f)`, number `r < 2·G(f)`) in `Σ _ : K, Finset V × ℕ`.
-/

namespace Erdos1194Log
namespace STT

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

variable {V K : Type} [DecidableEq V] [DecidableEq K]

/- ## 1. Numbers -/

/-- `C·max(a, s)·s ≤ B` from `C·a·s ≤ B` and `C·s·s ≤ B` (the two-part conditions of §6.10). -/
theorem shrink_max_bound {C a s B : ℝ} (h1 : C * a * s ≤ B) (h2 : C * s * s ≤ B) :
    C * (max a s * s) ≤ B := by
  rcases le_total a s with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

/-- `C(n, 2)·2G = G·n·(n − 1)`. -/
theorem shrink_choose_two (n G : ℕ) : n.choose 2 * (2 * G) = G * (n * (n - 1)) := by
  have h : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)]
  calc n.choose 2 * (2 * G) = (2 * n.choose 2) * G := by ring
    _ = G * (n * (n - 1)) := by rw [h]; ring

/-- The means of Lemma T with `i = 2`: `mu 0 = mu0`, `mu l = mu1` for `l ≥ 1`. -/
noncomputable def shrink_mu2 (mu0 mu1 : ℝ) (l : ℕ) : ℝ := if l = 0 then mu0 else mu1

theorem shrink_prod_mu2 (mu0 mu1 s : ℝ) :
    ∏ l ∈ range 2, max (Real.exp 2 * shrink_mu2 mu0 mu1 l) s =
      max (Real.exp 2 * mu0) s * max (Real.exp 2 * mu1) s := by
  rw [prod_range_succ, prod_range_succ, prod_range_zero, one_mul]
  simp [shrink_mu2]

/-- The exponent of (P1) in (B-ii): with `t = δ·μ`, `μ ≥ ελ/8` and (n8) it is at least `s`. -/
theorem shrink_bern_exponent {k s μ el : ℝ} (hk : 1 ≤ k) (hs : 0 ≤ s) (hμ : 0 < μ)
    (hel : el / 8 ≤ μ) (hn8 : 24 * k * s ≤ delta ^ 2 * el) :
    Real.exp (-((delta * μ) ^ 2) / (2 * k * (μ + delta * μ / 3))) ≤ Real.exp (-s) := by
  have hk0 : 0 < k := by linarith
  unfold delta at *
  have hden : 0 < 2 * k * (μ + 1 / 1000 * μ / 3) := by positivity
  rw [Real.exp_le_exp, neg_div, neg_le_neg_iff, le_div_iff₀ hden]
  have h3 : 3 * (k * s) ≤ (1 / 1000 : ℝ) ^ 2 * μ := by linarith
  have hks : 0 ≤ k * s := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h3 hμ.le, mul_nonneg hks hμ.le]

namespace State

variable (S : StarSystem V K) (ℓ : ℕ) (X : State V K)

/- ## 2. Basic facts (copies of `r3_` lemmas of the module of Lemma R3, and (3.1)) -/

omit [DecidableEq V] [DecidableEq K] in
/-- `0 ≤ p ≤ 1` and `p·λ = ε`. -/
theorem shrink_p {k : ℕ} {s : ℝ} (num : NumCond k (eps ℓ) X.om X.lam s) :
    0 ≤ X.pSel ℓ ∧ X.pSel ℓ ≤ 1 ∧ X.pSel ℓ * X.lam = eps ℓ := by
  have hl : (0 : ℝ) < X.lam := lt_of_lt_of_le one_pos num.lam_ge
  have h0 := num.eps_pos
  refine ⟨div_nonneg h0.le hl.le, ?_, div_mul_cancel₀ _ hl.ne'⟩
  unfold pSel
  rw [div_le_one hl]
  exact num.eps_le.trans num.lam_ge

omit [DecidableEq V] [DecidableEq K] in
theorem shrink_err_eq (j : ℕ) :
    X.err ℓ j = delta * (eps ℓ * X.om * (X.lam : ℝ) ^ (j - 1)) := by
  unfold err
  ring

omit [DecidableEq V] [DecidableEq K] in
/-- `ελ/8 ≤ εωλ^(j-1)` for `j ≥ 2`. -/
theorem shrink_mu_ge {k : ℕ} {s : ℝ} (num : NumCond k (eps ℓ) X.om X.lam s) {j : ℕ}
    (hj : 2 ≤ j) : eps ℓ * X.lam / 8 ≤ eps ℓ * X.om * (X.lam : ℝ) ^ (j - 1) := by
  have hP : (X.lam : ℝ) ≤ (X.lam : ℝ) ^ (j - 1) := le_self_pow₀ num.lam_ge (by omega)
  have h0 := num.eps_pos
  have hl : (0 : ℝ) < X.lam := lt_of_lt_of_le one_pos num.lam_ge
  have h1 : eps ℓ * X.lam ≤ eps ℓ * (X.lam : ℝ) ^ (j - 1) := mul_le_mul_of_nonneg_left hP h0.le
  have h2 : eps ℓ * (X.lam : ℝ) ^ (j - 1) * (1 / 8) ≤ eps ℓ * (X.lam : ℝ) ^ (j - 1) * X.om :=
    mul_le_mul_of_nonneg_left num.om_gt.le (by positivity)
  linarith

/-- `Σ_{R ∈ 𝓡_i(c)} |𝓞(R) ∩ T| = Σ_{v ∈ T} g_i(v)`. -/
theorem shrink_S1_eq (i : ℕ) (c : V) (T : Finset V) :
    ∑ R ∈ X.Rj S i c, (X.others S c R ∩ T).card = ∑ v ∈ T, X.gW S i c v := by
  have h1 : ∀ R ∈ X.Rj S i c, (X.others S c R ∩ T).card =
      ∑ v ∈ T, if v ∈ X.others S c R then 1 else 0 := by
    intro R _
    rw [inter_comm, ← filter_mem_eq_inter, card_filter]
  have h2 : ∀ v ∈ T, X.gW S i c v =
      ∑ R ∈ X.Rj S i c, if v ∈ X.others S c R then 1 else 0 := by
    intro v _
    rw [gW, card_filter]
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_comm]

/-- The identity (6.1) over all listed candidates: `Σ_{v ∈ 𝓛} g_i(v) = (i − 1)·d_i(c)`. -/
theorem shrink_sum_gW (i : ℕ) (c : V) :
    ∑ v ∈ X.listed, X.gW S i c v = (i - 1) * X.d S i c := by
  rw [← X.shrink_S1_eq S i c X.listed]
  have h : ∀ R ∈ X.Rj S i c, (X.others S c R ∩ X.listed).card = i - 1 := by
    intro R hR
    rw [inter_eq_left.mpr (fun v hv => X.r3_others_listed S hR hv),
      X.r3_card_others S hR]
  rw [sum_congr rfl h, sum_const, smul_eq_mul, mul_comm]
  rfl

/-- (3.1): `(j − 1)·d_j(c) ≤ ω·λ^(j-1)` for a listed candidate. -/
theorem shrink_d_le (hX : X.IsState S) {c : V} (hc : c ∈ X.listed) {j : ℕ} (hj2 : 2 ≤ j)
    (hj4 : j ≤ 4) : ((j : ℝ) - 1) * (X.d S j c : ℝ) ≤ X.om * (X.lam : ℝ) ^ (j - 1) := by
  have hw := hX.2.2.2.2.2 c hc
  unfold w at hw
  have hl : (0 : ℝ) < X.lam := by exact_mod_cast hX.2.1
  have a2 : (0 : ℝ) ≤ (X.d S 2 c : ℝ) / X.lam := by positivity
  have a3 : (0 : ℝ) ≤ 2 * (X.d S 3 c : ℝ) / (X.lam : ℝ) ^ 2 := by positivity
  have a4 : (0 : ℝ) ≤ 3 * (X.d S 4 c : ℝ) / (X.lam : ℝ) ^ 3 := by positivity
  have h2 : (X.d S 2 c : ℝ) / X.lam ≤ X.om := by linarith
  have h3 : 2 * (X.d S 3 c : ℝ) / (X.lam : ℝ) ^ 2 ≤ X.om := by linarith
  have h4 : 3 * (X.d S 4 c : ℝ) / (X.lam : ℝ) ^ 3 ≤ X.om := by linarith
  rw [div_le_iff₀ hl] at h2
  rw [div_le_iff₀ (by positivity)] at h3 h4
  have hj : j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hj with rfl | rfl | rfl
  · norm_num
    linarith
  · norm_num
    linarith
  · norm_num
    linarith

/- ## 3. Sel-coordinates -/

/-- The Sel-coordinates of a set of candidates. -/
def shrink_lift (Q : Finset V) : Finset X.Coord :=
  (X.listed.attach.filter (fun x => x.1 ∈ Q)).image (fun x => (x, true))

omit [DecidableEq K] in
theorem shrink_mem_lift {Q : Finset V} {e : X.Coord} :
    e ∈ X.shrink_lift Q ↔ e.2 = true ∧ e.1.1 ∈ Q := by
  unfold shrink_lift
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact ⟨rfl, (mem_filter.mp hx).2⟩
  · rintro ⟨h1, h2⟩
    exact mem_image.mpr ⟨e.1, mem_filter.mpr ⟨mem_attach _ _, h2⟩, Prod.ext rfl h1.symm⟩

omit [DecidableEq K] in
theorem shrink_card_lift {Q : Finset V} (hQ : Q ⊆ X.listed) :
    (X.shrink_lift Q).card = Q.card := by
  unfold shrink_lift
  rw [card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
  have h : (X.listed.attach.filter (fun x => x.1 ∈ Q)).image Subtype.val = Q := by
    ext v
    constructor
    · intro h
      obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hx).2
    · intro hv
      exact mem_image.mpr ⟨⟨v, hQ hv⟩, mem_filter.mpr ⟨mem_attach _ _, hv⟩, rfl⟩
  calc (X.listed.attach.filter (fun x => x.1 ∈ Q)).card
      = ((X.listed.attach.filter (fun x => x.1 ∈ Q)).image Subtype.val).card :=
        (card_image_of_injective _ Subtype.val_injective).symm
    _ = Q.card := by rw [h]

omit [DecidableEq K] in
theorem shrink_lift_sub {Q Q' : Finset V} (hQ : Q ⊆ X.listed)
    (h : X.shrink_lift Q ⊆ X.shrink_lift Q') : Q ⊆ Q' := by
  intro v hv
  have hmem : ((⟨v, hQ hv⟩ : {c : V // c ∈ X.listed}), true) ∈ X.shrink_lift Q :=
    X.shrink_mem_lift.mpr ⟨rfl, hv⟩
  exact (X.shrink_mem_lift.mp (h hmem)).2

omit [DecidableEq K] in
theorem shrink_lift_inj {Q Q' : Finset V} (hQ : Q ⊆ X.listed) (hQ' : Q' ⊆ X.listed)
    (h : X.shrink_lift Q = X.shrink_lift Q') : Q = Q' :=
  Subset.antisymm (X.shrink_lift_sub hQ (fun _ he => h ▸ he))
    (X.shrink_lift_sub hQ' (fun _ he => h.symm ▸ he))

omit [DecidableEq K] in
theorem shrink_mem_Sel {o : X.Coord → Bool} {v : V} :
    v ∈ X.Sel o ↔ ∃ h : v ∈ X.listed, o (⟨v, h⟩, true) = true := by
  unfold Sel
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact ⟨x.2, (mem_filter.mp hx).2⟩
  · rintro ⟨h, ho⟩
    exact mem_image.mpr ⟨⟨v, h⟩, mem_filter.mpr ⟨mem_attach _ _, ho⟩, rfl⟩

omit [DecidableEq K] in
/-- A set of listed candidates is selected iff its Sel-coordinates have the value 1. -/
theorem shrink_lift_subset_iff {Q : Finset V} (hQ : Q ⊆ X.listed) (o : X.Coord → Bool) :
    X.shrink_lift Q ⊆ selectedByBits o ↔ Q ⊆ X.Sel o := by
  constructor
  · intro h v hv
    have hmem : ((⟨v, hQ hv⟩ : {c : V // c ∈ X.listed}), true) ∈ X.shrink_lift Q :=
      X.shrink_mem_lift.mpr ⟨rfl, hv⟩
    exact X.shrink_mem_Sel.mpr ⟨hQ hv, mem_selectedByBits_iff.mp (h hmem)⟩
  · intro h e he
    obtain ⟨h1, h2⟩ := X.shrink_mem_lift.mp he
    obtain ⟨hl, ho⟩ := X.shrink_mem_Sel.mp (h h2)
    have he' : e = (⟨e.1.1, hl⟩, true) := Prod.ext rfl h1
    have ho' : o e = true := (congrArg o he').trans ho
    exact mem_selectedByBits_iff.mpr ho'

/-- Under `0 ≤ p ≤ 1` the cut of `coordP` is inactive on a Sel-coordinate. -/
theorem shrink_coordP_sel (hp0 : 0 ≤ X.pSel ℓ) (hp1 : X.pSel ℓ ≤ 1) {e : X.Coord}
    (he : e.2 = true) : ((X.coordP S ℓ e : ℝ≥0) : ℝ) = X.pSel ℓ := by
  obtain ⟨x, b⟩ := e
  have hb : b = true := he
  subst hb
  exact claimA_coordP_sel S ℓ X hp0 hp1 x

/- ## 4. (P1) for a linear form in the Sel-coordinates -/

/-- The weight `g(v)` on the Sel-coordinate of `v`, and `0` on the coin coordinates. -/
def shrink_wt (g : V → ℝ) (e : X.Coord) : ℝ := if e.2 = true then g e.1.1 else 0

omit [DecidableEq K] in
theorem shrink_wt_bounds (g : V → ℝ) {b : ℝ} (hb : 0 ≤ b) (hg : ∀ v, 0 ≤ g v ∧ g v ≤ b)
    (e : X.Coord) : 0 ≤ X.shrink_wt g e ∧ X.shrink_wt g e ≤ b := by
  unfold shrink_wt
  split_ifs
  · exact hg _
  · exact ⟨le_rfl, hb⟩

omit [DecidableEq K] in
theorem shrink_wsum (g : V → ℝ) (o : X.Coord → Bool) :
    wsum (X.shrink_wt g) o = ∑ v ∈ X.Sel o, g v := by
  have h : ∀ x : {c : V // c ∈ X.listed},
      (∑ b : Bool, if o (x, b) = true then X.shrink_wt g (x, b) else 0) =
        if o (x, true) = true then g x.1 else 0 := by
    intro x
    rw [Fintype.sum_bool]
    simp [shrink_wt]
  unfold wsum Sel
  rw [Fintype.sum_prod_type, Fintype.sum_congr _ _ h,
    sum_image (fun a _ b _ hab => Subtype.ext hab), sum_filter, univ_eq_attach]

theorem shrink_mean (hp0 : 0 ≤ X.pSel ℓ) (hp1 : X.pSel ℓ ≤ 1) (g : V → ℝ) :
    ∑ e, X.shrink_wt g e * ((X.coordP S ℓ e : ℝ≥0) : ℝ) = X.pSel ℓ * ∑ v ∈ X.listed, g v := by
  have h : ∀ x : {c : V // c ∈ X.listed},
      (∑ b : Bool, X.shrink_wt g (x, b) * ((X.coordP S ℓ (x, b) : ℝ≥0) : ℝ)) =
        X.pSel ℓ * g x.1 := by
    intro x
    rw [Fintype.sum_bool, X.shrink_coordP_sel S ℓ hp0 hp1 (e := (x, true)) rfl]
    simp [shrink_wt, mul_comm]
  rw [Fintype.sum_prod_type, Fintype.sum_congr _ _ h, ← mul_sum, sum_coe_sort X.listed g]

/-- (P1) for `Σ_{v ∈ Sel} g(v)`: the mean is `p·Σ_{v ∈ 𝓛} g(v)`. -/
theorem shrink_bernstein (hp0 : 0 ≤ X.pSel ℓ) (hp1 : X.pSel ℓ ≤ 1) (g : V → ℝ) (b μ t : ℝ)
    (hb : 0 < b) (hg : ∀ v, 0 ≤ g v ∧ g v ≤ b) (hμ : X.pSel ℓ * ∑ v ∈ X.listed, g v ≤ μ)
    (ht : 0 < t) :
    (((X.law S ℓ).probability
        (fun o => X.pSel ℓ * ∑ v ∈ X.listed, g v + t ≤ ∑ v ∈ X.Sel o, g v) : ℝ≥0) : ℝ) ≤
      Real.exp (-(t ^ 2) / (2 * b * (μ + t / 3))) := by
  have hmean := X.shrink_mean S ℓ hp0 hp1 g
  have hB := bernsteinUpper X.Coord (X.coordP S ℓ) (fun _ => min_le_left _ _) (X.shrink_wt g)
    b μ t hb (fun e => X.shrink_wt_bounds g hb.le hg e) (by rw [hmean]; exact hμ) ht
  refine le_trans (NNReal.coe_le_coe.mpr ?_) hB
  unfold State.law
  apply FiniteLaw.probability_mono
  intro o ho
  have hgoal : (∑ e, X.shrink_wt g e * ((X.coordP S ℓ e : ℝ≥0) : ℝ)) + t ≤
      wsum (X.shrink_wt g) o := by
    rw [hmean, X.shrink_wsum]
    exact ho
  exact hgoal

/- ## 5. (P4) with `i = 2` for a family of pairs of listed candidates -/

/-- Lemma T with `i = 2` for an indexed family `Q y`, `y ∈ A`, of pairs of listed candidates:
multiplicity `m`, `p²·|A| ≤ mu0`, and `p·#{y : x ∈ Q y} ≤ mu1` for every listed `x`. -/
theorem shrink_lemmaT2 (hp0 : 0 ≤ X.pSel ℓ) (hp1 : X.pSel ℓ ≤ 1) {J : Type} [DecidableEq J]
    (A : Finset J) (Q : J → Finset V) (m : ℕ) (mu0 mu1 s : ℝ)
    (hQ : ∀ y ∈ A, Q y ⊆ X.listed ∧ (Q y).card = 2)
    (hm : ∀ Y : Finset V, (A.filter (fun y => Q y = Y)).card ≤ m)
    (h0 : X.pSel ℓ ^ 2 * A.card ≤ mu0)
    (h1 : ∀ x ∈ X.listed, X.pSel ℓ * (A.filter (fun y => x ∈ Q y)).card ≤ mu1)
    (hs : 1 ≤ s) :
    (((X.law S ℓ).probability (fun o =>
        (m : ℝ) * 2 * (max (Real.exp 2 * mu0) s * max (Real.exp 2 * mu1) s) <
          ((A.filter (fun y => Q y ⊆ X.Sel o)).card : ℝ)) : ℝ≥0) : ℝ) ≤
      (1 + (X.nE : ℝ)) * Real.exp (-s) := by
  have hcard : ∀ y ∈ A, (X.shrink_lift (Q y)).card = 2 := by
    intro y hy
    rw [X.shrink_card_lift (hQ y hy).1]
    exact (hQ y hy).2
  have hmult : ∀ X' : Finset X.Coord,
      (A.filter (fun y => X.shrink_lift (Q y) = X')).card ≤ m := by
    intro X'
    rcases (A.filter (fun y => X.shrink_lift (Q y) = X')).eq_empty_or_nonempty with h | ⟨y0, hy0⟩
    · rw [h]
      exact Nat.zero_le _
    · obtain ⟨hy0A, hy0X⟩ := mem_filter.mp hy0
      refine le_trans (card_le_card ?_) (hm (Q y0))
      intro y hy
      obtain ⟨hyA, hyX⟩ := mem_filter.mp hy
      exact mem_filter.mpr
        ⟨hyA, X.shrink_lift_inj (hQ y hyA).1 (hQ y0 hy0A).1 (hyX.trans hy0X.symm)⟩
  have hmu : ∀ T : Finset X.Coord, T.card < 2 →
      ∑ y ∈ A.filter (fun y => T ⊆ X.shrink_lift (Q y)),
        ∏ e ∈ X.shrink_lift (Q y) \ T, ((X.coordP S ℓ e : ℝ≥0) : ℝ) ≤
          shrink_mu2 mu0 mu1 T.card := by
    intro T hT
    have hterm : ∀ y ∈ A.filter (fun y => T ⊆ X.shrink_lift (Q y)),
        ∏ e ∈ X.shrink_lift (Q y) \ T, ((X.coordP S ℓ e : ℝ≥0) : ℝ) =
          X.pSel ℓ ^ (2 - T.card) := by
      intro y hy
      obtain ⟨hyA, hTy⟩ := mem_filter.mp hy
      rw [prod_congr rfl (fun e he => X.shrink_coordP_sel S ℓ hp0 hp1
        (X.shrink_mem_lift.mp (mem_sdiff.mp he).1).1), prod_const, card_sdiff_of_subset hTy,
        hcard y hyA]
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
    unfold shrink_mu2
    rcases Nat.eq_zero_or_pos T.card with hc | hc
    · have hall : A.filter (fun y => T ⊆ X.shrink_lift (Q y)) = A := by
        rw [card_eq_zero.mp hc]
        exact filter_true_of_mem (fun _ _ => empty_subset _)
      rw [if_pos hc, hc, hall, Nat.sub_zero, mul_comm]
      exact h0
    · have hc1 : T.card = 1 := by omega
      obtain ⟨e, rfl⟩ := card_eq_one.mp hc1
      rw [card_singleton, if_neg one_ne_zero]
      have hsub : A.filter (fun y => {e} ⊆ X.shrink_lift (Q y)) ⊆
          A.filter (fun y => e.1.1 ∈ Q y) := by
        intro y hy
        obtain ⟨hyA, he⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨hyA, (X.shrink_mem_lift.mp (singleton_subset_iff.mp he)).2⟩
      have hle : ((A.filter (fun y => {e} ⊆ X.shrink_lift (Q y))).card : ℝ) ≤
          ((A.filter (fun y => e.1.1 ∈ Q y)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
      have hpow : X.pSel ℓ ^ (2 - 1) = X.pSel ℓ := pow_one _
      rw [hpow, mul_comm]
      exact (mul_le_mul_of_nonneg_left hle hp0).trans (h1 e.1.1 e.1.2)
  have hT := lemmaT X.Coord J (X.coordP S ℓ) (fun _ => min_le_left _ _) A
    (fun y => X.shrink_lift (Q y)) 2 m (shrink_mu2 mu0 mu1) s (by norm_num) hcard hmult hmu hs
  have hrhs : (1 + (Fintype.card X.Coord : ℝ)) ^ (2 - 1) * Real.exp (-s) =
      (1 + (X.nE : ℝ)) * Real.exp (-s) := by
    have h21 : (2 - 1 : ℕ) = 1 := rfl
    rw [h21, pow_one]
    rfl
  refine le_trans (NNReal.coe_le_coe.mpr ?_) (hT.trans (le_of_eq hrhs))
  unfold State.law
  apply FiniteLaw.probability_mono
  intro o ho
  have hf : A.filter (fun y => X.shrink_lift (Q y) ⊆ selectedByBits o) =
      A.filter (fun y => Q y ⊆ X.Sel o) :=
    filter_congr (fun y hy => X.shrink_lift_subset_iff (hQ y hy).1 o)
  have e1 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  have hgoal : (m : ℝ) * ((Nat.factorial 2 : ℕ) : ℝ) *
      ∏ l ∈ range 2, max (Real.exp 2 * shrink_mu2 mu0 mu1 l) s <
        ((A.filter (fun y => X.shrink_lift (Q y) ⊆ selectedByBits o)).card : ℝ) := by
    rw [hf, shrink_prod_mu2, e1]
    exact ho
  exact hgoal

/- ## 6. (B-ii) -/

/-- (B-ii), STT_PROOF §6.8: `S¹_{j+1}(c) ≤ j·d_{j+1}(c)·p + δεωλ^(j-1)` except with probability
`e^{-s}`.  Needs (K2), (J3) and (n8). -/
theorem shrink_bii {k : ℕ} {s : ℝ} (num : NumCond k (eps ℓ) X.om X.lam s) (hX : X.IsState S)
    (hK2 : ∀ T : Finset V, T ⊆ X.listed → 2 ≤ T.card →
      ((X.live S).filter (fun R => T ⊆ R)).card ≤ k)
    {c : V} (hc : c ∈ X.listed) {j : ℕ} (hj2 : 2 ≤ j) (hj3 : j ≤ 3) :
    (((X.law S ℓ).probability (fun o => ¬ X.BiiEvent S ℓ o j c) : ℝ≥0) : ℝ) ≤
      Real.exp (-s) := by
  obtain ⟨hp0, hp1, hpl⟩ := X.shrink_p ℓ num
  have hl : (0 : ℝ) < X.lam := lt_of_lt_of_le one_pos num.lam_ge
  have hε := num.eps_pos
  have hω : (0 : ℝ) < X.om := lt_trans (by norm_num) num.om_gt
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast num.k_ge
  have hs0 : (0 : ℝ) ≤ s := by linarith [num.s_ge]
  have hμge := X.shrink_mu_ge ℓ num hj2
  have herr := X.shrink_err_eq ℓ j
  have hpow : (X.lam : ℝ) ^ (j + 1 - 1) = (X.lam : ℝ) ^ (j - 1) * X.lam := by
    rw [← pow_succ]
    congr 1
    omega
  have hd := X.shrink_d_le S hX hc (j := j + 1) (by omega) (by omega)
  rw [hpow] at hd
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = (X.lam : ℝ) ^ (j - 1) := ⟨_, rfl⟩
  rw [← hPdef] at hμge herr hd
  have hP0 : 0 < P := by
    rw [hPdef]
    positivity
  have hμ0 : 0 < eps ℓ * X.om * P := by positivity
  -- the mean
  have hsum : ∑ v ∈ X.listed, (X.gW S (j + 1) c v : ℝ) = (j : ℝ) * (X.d S (j + 1) c : ℝ) := by
    have h := X.shrink_sum_gW S (j + 1) c
    rw [Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hd' : (j : ℝ) * (X.d S (j + 1) c : ℝ) ≤ X.om * (P * X.lam) := by
    push_cast at hd
    linarith
  have hmean : X.pSel ℓ * ∑ v ∈ X.listed, (X.gW S (j + 1) c v : ℝ) ≤ eps ℓ * X.om * P := by
    rw [hsum]
    calc X.pSel ℓ * ((j : ℝ) * (X.d S (j + 1) c : ℝ))
        ≤ X.pSel ℓ * (X.om * (P * X.lam)) := mul_le_mul_of_nonneg_left hd' hp0
      _ = (X.pSel ℓ * X.lam) * X.om * P := by ring
      _ = eps ℓ * X.om * P := by rw [hpl]
  have herrpos : 0 < X.err ℓ j := by
    rw [herr]
    unfold delta
    positivity
  have hB := X.shrink_bernstein S ℓ hp0 hp1 (fun v => (X.gW S (j + 1) c v : ℝ)) k
    (eps ℓ * X.om * P) (X.err ℓ j) (by linarith)
    (fun v => ⟨Nat.cast_nonneg _, by exact_mod_cast X.r3_gW_le S hK2 hc (j + 1) v⟩)
    hmean herrpos
  have hexp : Real.exp (-(X.err ℓ j ^ 2) / (2 * (k : ℝ) * (eps ℓ * X.om * P + X.err ℓ j / 3))) ≤
      Real.exp (-s) := by
    rw [herr]
    exact shrink_bern_exponent hk hs0 hμ0 hμge num.n8
  refine le_trans (NNReal.coe_le_coe.mpr ?_) (hB.trans hexp)
  apply FiniteLaw.probability_mono
  intro o ho
  have ho' : ¬ X.BiiEvent S ℓ o j c := ho
  rw [State.BiiEvent, not_le] at ho'
  have hS1 : (X.S1 S o (j + 1) c : ℝ) = ∑ v ∈ X.Sel o, (X.gW S (j + 1) c v : ℝ) := by
    unfold S1
    rw [X.shrink_S1_eq S (j + 1) c (X.Sel o)]
    push_cast
    rfl
  have hgoal : X.pSel ℓ * ∑ v ∈ X.listed, (X.gW S (j + 1) c v : ℝ) + X.err ℓ j ≤
      ∑ v ∈ X.Sel o, (X.gW S (j + 1) c v : ℝ) := by
    rw [hsum, ← hS1]
    linarith
  exact hgoal

/- ## 7. (B-iii) -/

/-- (B-iii), STT_PROOF §6.8: `S²₄(c) ≤ δεωλ` except with probability `(1 + |E|)·e^{-s}`.
Needs (K2), (J3), (n9a), (n9b), (n11d). -/
theorem shrink_biii {k : ℕ} {s : ℝ} (num : NumCond k (eps ℓ) X.om X.lam s) (hX : X.IsState S)
    (hK2 : ∀ T : Finset V, T ⊆ X.listed → 2 ≤ T.card →
      ((X.live S).filter (fun R => T ⊆ R)).card ≤ k)
    {c : V} (hc : c ∈ X.listed) :
    (((X.law S ℓ).probability (fun o => ¬ X.BiiiEvent S ℓ o c) : ℝ≥0) : ℝ) ≤
      (1 + (X.nE : ℝ)) * Real.exp (-s) := by
  obtain ⟨hp0, hp1, hpl⟩ := X.shrink_p ℓ num
  have hl : (0 : ℝ) < X.lam := lt_of_lt_of_le one_pos num.lam_ge
  have hε := num.eps_pos
  have hω : (0 : ℝ) < X.om := lt_trans (by norm_num) num.om_gt
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast num.k_ge
  have hs7 := num.s_ge
  obtain ⟨A, hA⟩ : ∃ A : Finset (Σ _ : Finset V, Finset V),
      A = (X.Rj S 4 c).sigma (fun R => (X.others S c R).powersetCard 2) := ⟨_, rfl⟩
  have hmem : ∀ y : (Σ _ : Finset V, Finset V),
      y ∈ A ↔ y.1 ∈ X.Rj S 4 c ∧ y.2 ⊆ X.others S c y.1 ∧ y.2.card = 2 := by
    intro y
    rw [hA, mem_sigma, mem_powersetCard]
  have hQ : ∀ y ∈ A, y.2 ⊆ X.listed ∧ y.2.card = 2 := by
    intro y hy
    obtain ⟨hR, hsub, hcard⟩ := (hmem y).mp hy
    exact ⟨fun v hv => X.r3_others_listed S hR (hsub hv), hcard⟩
  have hm : ∀ Y : Finset V, (A.filter (fun y => y.2 = Y)).card ≤ k := by
    intro Y
    rcases (A.filter (fun y => y.2 = Y)).eq_empty_or_nonempty with h | ⟨y0, hy0⟩
    · rw [h]
      exact Nat.zero_le _
    · obtain ⟨hy0A, hy0Y⟩ := mem_filter.mp hy0
      obtain ⟨hR0, hsub0, hcard0⟩ := (hmem y0).mp hy0A
      rw [hy0Y] at hsub0 hcard0
      have hcY : c ∉ Y := fun h => ((X.r3_mem_others S).mp (hsub0 h)).2 rfl
      have hTl : insert c Y ⊆ X.listed :=
        insert_subset hc (fun v hv => X.r3_others_listed S hR0 (hsub0 hv))
      have hT2 : 2 ≤ (insert c Y).card := by
        rw [card_insert_of_notMem hcY]
        omega
      refine le_trans (card_le_card_of_injOn (fun y => y.1) ?_ ?_) (hK2 _ hTl hT2)
      · intro y hy
        have hy' : y ∈ A.filter (fun y => y.2 = Y) := hy
        obtain ⟨hyA, hyY⟩ := mem_filter.mp hy'
        obtain ⟨hR, hsub, -⟩ := (hmem y).mp hyA
        obtain ⟨hlive, hcres, -⟩ := (X.r3_mem_Rj S).mp hR
        have hin : y.1 ∈ (X.live S).filter (fun R => insert c Y ⊆ R) := by
          refine mem_filter.mpr ⟨hlive, insert_subset (X.res_subset S _ hcres) (fun v hv => ?_)⟩
          rw [← hyY] at hv
          exact X.res_subset S _ ((X.r3_mem_others S).mp (hsub hv)).1
        exact hin
      · intro y hy y' hy' h
        have h1 : y ∈ A.filter (fun y => y.2 = Y) := hy
        have h2 : y' ∈ A.filter (fun y => y.2 = Y) := hy'
        exact Sigma.ext h (heq_of_eq ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm))
  have hcardA : A.card = X.d S 4 c * 3 := by
    rw [hA, card_sigma]
    have h : ∀ R ∈ X.Rj S 4 c, ((X.others S c R).powersetCard 2).card = 3 := by
      intro R hR
      rw [card_powersetCard, X.r3_card_others S hR]
      rfl
    rw [sum_congr rfl h, sum_const, smul_eq_mul]
    rfl
  have hd4 := X.shrink_d_le S hX hc (j := 4) (by norm_num) (by norm_num)
  norm_num at hd4
  have h0 : X.pSel ℓ ^ 2 * A.card ≤ eps ℓ ^ 2 * X.om * X.lam := by
    rw [hcardA]
    push_cast
    calc X.pSel ℓ ^ 2 * ((X.d S 4 c : ℝ) * 3)
        ≤ X.pSel ℓ ^ 2 * (X.om * (X.lam : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = (X.pSel ℓ * X.lam) ^ 2 * X.om * X.lam := by ring
      _ = eps ℓ ^ 2 * X.om * X.lam := by rw [hpl]
  have h1 : ∀ x ∈ X.listed, X.pSel ℓ * (A.filter (fun y => x ∈ y.2)).card ≤
      3 * k * X.pSel ℓ := by
    intro x _
    have hsub : A.filter (fun y => x ∈ y.2) ⊆
        ((X.Rj S 4 c).filter (fun R => x ∈ X.others S c R)).sigma
          (fun R => (X.others S c R).powersetCard 2) := by
      intro y hy
      obtain ⟨hyA, hx⟩ := mem_filter.mp hy
      obtain ⟨hR, hsub, hcard⟩ := (hmem y).mp hyA
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨hR, hsub hx⟩, mem_powersetCard.mpr ⟨hsub, hcard⟩⟩
    have hc3 : (((X.Rj S 4 c).filter (fun R => x ∈ X.others S c R)).sigma
        (fun R => (X.others S c R).powersetCard 2)).card = X.gW S 4 c x * 3 := by
      rw [card_sigma]
      have h : ∀ R ∈ (X.Rj S 4 c).filter (fun R => x ∈ X.others S c R),
          ((X.others S c R).powersetCard 2).card = 3 := by
        intro R hR
        rw [card_powersetCard, X.r3_card_others S (mem_filter.mp hR).1]
        rfl
      rw [sum_congr rfl h, sum_const, smul_eq_mul]
      rfl
    have hn : (A.filter (fun y => x ∈ y.2)).card ≤ k * 3 := by
      refine (card_le_card hsub).trans ?_
      rw [hc3]
      exact Nat.mul_le_mul_right 3 (X.r3_gW_le S hK2 hc 4 x)
    have hr : ((A.filter (fun y => x ∈ y.2)).card : ℝ) ≤ (k : ℝ) * 3 := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_left hr hp0]
  have hT := X.shrink_lemmaT2 S ℓ hp0 hp1 A (fun y => y.2) k (eps ℓ ^ 2 * X.om * X.lam)
    (3 * k * X.pSel ℓ) s hQ hm h0 h1 (by linarith)
  refine le_trans (NNReal.coe_le_coe.mpr ?_) hT
  apply FiniteLaw.probability_mono
  intro o ho
  have ho' : ¬ X.BiiiEvent S ℓ o c := ho
  rw [State.BiiiEvent, not_le] at ho'
  have hcount : (A.filter (fun y => y.2 ⊆ X.Sel o)).card = X.S2 S o 4 c := by
    have h : A.filter (fun y => y.2 ⊆ X.Sel o) =
        (X.Rj S 4 c).sigma (fun R => (X.others S c R ∩ X.Sel o).powersetCard 2) := by
      ext y
      rw [mem_filter, hmem, mem_sigma, mem_powersetCard, subset_inter_iff]
      tauto
    rw [h, card_sigma]
    rfl
  -- the numbers
  have herr2 : X.err ℓ 2 = delta * eps ℓ * X.om * X.lam := by
    unfold err
    norm_num
  have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hE := Real.exp_pos 2
  have hmax1 : max (Real.exp 2 * (3 * k * X.pSel ℓ)) s = s := by
    apply max_eq_right
    have hn := num.n11d
    have hpe : X.pSel ℓ = eps ℓ / X.lam := rfl
    rw [← hpe] at hn
    have hq : 0 ≤ Real.exp 2 * X.pSel ℓ := mul_nonneg hE.le hp0
    nlinarith [mul_le_mul_of_nonneg_left hkk hq, mul_nonneg hq (by linarith : (0 : ℝ) ≤ k)]
  have hbound : (k : ℝ) * 2 * (max (Real.exp 2 * (eps ℓ ^ 2 * X.om * X.lam)) s *
      max (Real.exp 2 * (3 * k * X.pSel ℓ)) s) ≤ X.err ℓ 2 := by
    rw [hmax1, herr2]
    apply shrink_max_bound
    · have h9 := num.n9a
      have hnn : 0 ≤ eps ℓ * X.om * X.lam := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h9 hnn]
    · have h9 := num.n9b
      nlinarith
  have hgoal : (k : ℝ) * 2 * (max (Real.exp 2 * (eps ℓ ^ 2 * X.om * X.lam)) s *
      max (Real.exp 2 * (3 * k * X.pSel ℓ)) s) <
        ((A.filter (fun y => y.2 ⊆ X.Sel o)).card : ℝ) := by
    rw [hcount]
    exact lt_of_le_of_lt hbound ho'
  exact hgoal

/- ## 8. Dist₁ -/

/-- Dist₁, STT_PROOF §6.5: `Dist₁ ≤ δεωλ^(j-1)` except with probability `(1 + |E|)·e^{-s}`.
Needs the identity (6.1) for `G`, the bound `G(f) ≤ k` for `f ∈ U`, (J3), (n10a)–(n10c). -/
theorem shrink_dist1 {k : ℕ} {s : ℝ} (num : NumCond k (eps ℓ) X.om X.lam s) (hX : X.IsState S)
    {c : V} (hc : c ∈ X.listed) {j : ℕ} (hj2 : 2 ≤ j) (hj4 : j ≤ 4)
    (hGsum : ∑ f ∈ X.U, X.GW S j c f = (j - 1) * X.d S j c)
    (hGle : ∀ f ∈ X.U, X.GW S j c f ≤ k) :
    (((X.law S ℓ).probability (fun o => X.err ℓ j < (X.Dist1 S o j c : ℝ)) : ℝ≥0) : ℝ) ≤
      (1 + (X.nE : ℝ)) * Real.exp (-s) := by
  obtain ⟨hp0, hp1, hpl⟩ := X.shrink_p ℓ num
  have hS := hX.1
  have hl : (0 : ℝ) < X.lam := lt_of_lt_of_le one_pos num.lam_ge
  have hε := num.eps_pos
  have hω : (0 : ℝ) < X.om := lt_trans (by norm_num) num.om_gt
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast num.k_ge
  have hs7 := num.s_ge
  have herr := X.shrink_err_eq ℓ j
  have hd := X.shrink_d_le S hX hc hj2 hj4
  have hPl : (X.lam : ℝ) ≤ (X.lam : ℝ) ^ (j - 1) := le_self_pow₀ num.lam_ge (by omega)
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = (X.lam : ℝ) ^ (j - 1) := ⟨_, rfl⟩
  rw [← hPdef] at herr hd hPl
  have hP0 : 0 < P := lt_of_lt_of_le hl hPl
  obtain ⟨A, hA⟩ : ∃ A : Finset (Σ _ : K, Finset V × ℕ),
      A = X.U.sigma (fun f => (X.L f).powersetCard 2 ×ˢ range (2 * X.GW S j c f)) := ⟨_, rfl⟩
  have hmem : ∀ y : (Σ _ : K, Finset V × ℕ), y ∈ A ↔
      y.1 ∈ X.U ∧ (y.2.1 ⊆ X.L y.1 ∧ y.2.1.card = 2) ∧ y.2.2 < 2 * X.GW S j c y.1 := by
    intro y
    rw [hA, mem_sigma, mem_product, mem_powersetCard, mem_range]
  have hQ : ∀ y ∈ A, y.2.1 ⊆ X.listed ∧ y.2.1.card = 2 := by
    intro y hy
    obtain ⟨hU, ⟨hsub, hcard⟩, -⟩ := (hmem y).mp hy
    exact ⟨fun v hv => mem_biUnion.mpr ⟨y.1, hU, hsub hv⟩, hcard⟩
  have hm : ∀ Y : Finset V, (A.filter (fun y => y.2.1 = Y)).card ≤ 2 * k := by
    intro Y
    have hle := card_le_card_of_injOn (s := A.filter (fun y => y.2.1 = Y)) (t := range (2 * k))
      (fun y => y.2.2) ?_ ?_
    · rwa [card_range] at hle
    · intro y hy
      have hy' : y ∈ A.filter (fun y => y.2.1 = Y) := hy
      obtain ⟨hU, -, hr⟩ := (hmem y).mp (mem_filter.mp hy').1
      have hG := hGle y.1 hU
      have hin : y.2.2 ∈ range (2 * k) := mem_range.mpr (by omega)
      exact hin
    · intro y hy y' hy' h
      have h1 : y ∈ A.filter (fun y => y.2.1 = Y) := hy
      have h2 : y' ∈ A.filter (fun y => y.2.1 = Y) := hy'
      obtain ⟨hyA, hyY⟩ := mem_filter.mp h1
      obtain ⟨hyA', hyY'⟩ := mem_filter.mp h2
      obtain ⟨hU, ⟨hsub, hcard⟩, -⟩ := (hmem y).mp hyA
      obtain ⟨hU', ⟨hsub', -⟩, -⟩ := (hmem y').mp hyA'
      have hne : y.2.1.Nonempty := card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hne
      have hv' : v ∈ y'.2.1 := by
        rw [hyY', ← hyY]
        exact hv
      have hcl : y.1 = y'.1 :=
        (X.r3_cl_of_mem_L S hS hU (hsub hv)).symm.trans
          (X.r3_cl_of_mem_L S hS hU' (hsub' hv'))
      exact Sigma.ext hcl (heq_of_eq (Prod.ext (hyY.trans hyY'.symm) h))
  -- the size of the family
  have hcardA : A.card = (j - 1) * X.d S j c * (X.lam * (X.lam - 1)) := by
    rw [hA, card_sigma]
    have h : ∀ f ∈ X.U, ((X.L f).powersetCard 2 ×ˢ range (2 * X.GW S j c f)).card =
        X.GW S j c f * (X.lam * (X.lam - 1)) := by
      intro f hf
      rw [card_product, card_powersetCard, card_range, (hS.2.2 f hf).2, shrink_choose_two]
    rw [sum_congr rfl h, ← sum_mul, hGsum]
  have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hAle : (A.card : ℝ) ≤ X.om * P * ((X.lam : ℝ) * X.lam) := by
    have h1 : A.card ≤ (j - 1) * X.d S j c * (X.lam * X.lam) := by
      rw [hcardA]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h2 : (A.card : ℝ) ≤ ((j - 1 : ℕ) : ℝ) * (X.d S j c : ℝ) * ((X.lam : ℝ) * X.lam) := by
      exact_mod_cast h1
    rw [hcast] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right hd (by positivity))
  have h0 : X.pSel ℓ ^ 2 * A.card ≤ eps ℓ ^ 2 * (X.om * P) := by
    calc X.pSel ℓ ^ 2 * (A.card : ℝ)
        ≤ X.pSel ℓ ^ 2 * (X.om * P * ((X.lam : ℝ) * X.lam)) :=
          mul_le_mul_of_nonneg_left hAle (sq_nonneg _)
      _ = (X.pSel ℓ * X.lam) ^ 2 * (X.om * P) := by ring
      _ = eps ℓ ^ 2 * (X.om * P) := by rw [hpl]
  have h1 : ∀ x ∈ X.listed, X.pSel ℓ * (A.filter (fun y => x ∈ y.2.1)).card ≤
      2 * k * eps ℓ := by
    intro x hx
    obtain ⟨hf0, hx0⟩ := X.r3_listed S hS hx
    have hsub : A.filter (fun y => x ∈ y.2.1) ⊆
        ((X.L (S.cl x)) ×ˢ range (2 * k)).image
          (fun w => (⟨S.cl x, ({x, w.1}, w.2)⟩ : Σ _ : K, Finset V × ℕ)) := by
      rintro ⟨f, Q, r⟩ hy
      obtain ⟨hyA, hxQ⟩ := mem_filter.mp hy
      obtain ⟨hU, ⟨hsubQ, hcard⟩, hr⟩ := (hmem _).mp hyA
      have hxQ' : x ∈ Q := hxQ
      have hU' : f ∈ X.U := hU
      have hsubQ' : Q ⊆ X.L f := hsubQ
      have hcard' : Q.card = 2 := hcard
      have hr' : r < 2 * X.GW S j c f := hr
      have hG := hGle f hU'
      have hf : S.cl x = f := X.r3_cl_of_mem_L S hS hU' (hsubQ' hxQ')
      subst hf
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hcard'
      have ha : a ∈ X.L (S.cl x) := hsubQ' (mem_insert_self _ _)
      have hb : b ∈ X.L (S.cl x) := hsubQ' (mem_insert_of_mem (mem_singleton_self _))
      rcases mem_insert.mp hxQ' with hxa | hxb
      · subst hxa
        exact mem_image.mpr ⟨(b, r), mem_product.mpr ⟨hb, mem_range.mpr (by omega)⟩, rfl⟩
      · have hxb' : x = b := mem_singleton.mp hxb
        subst hxb'
        refine mem_image.mpr ⟨(a, r), mem_product.mpr ⟨ha, mem_range.mpr (by omega)⟩, ?_⟩
        show (⟨S.cl x, ({x, a}, r)⟩ : Σ _ : K, Finset V × ℕ) = ⟨S.cl x, ({a, x}, r)⟩
        rw [pair_comm]
    have hn : (A.filter (fun y => x ∈ y.2.1)).card ≤ X.lam * (2 * k) := by
      refine (card_le_card hsub).trans (card_image_le.trans ?_)
      rw [card_product, card_range, (hS.2.2 _ hf0).2]
    have hr : ((A.filter (fun y => x ∈ y.2.1)).card : ℝ) ≤ (X.lam : ℝ) * (2 * k) := by
      exact_mod_cast hn
    calc X.pSel ℓ * ((A.filter (fun y => x ∈ y.2.1)).card : ℝ)
        ≤ X.pSel ℓ * ((X.lam : ℝ) * (2 * k)) := mul_le_mul_of_nonneg_left hr hp0
      _ = 2 * k * (X.pSel ℓ * X.lam) := by ring
      _ = 2 * k * eps ℓ := by rw [hpl]
  have hT := X.shrink_lemmaT2 S ℓ hp0 hp1 A (fun y => y.2.1) (2 * k) (eps ℓ ^ 2 * (X.om * P))
    (2 * k * eps ℓ) s hQ hm h0 h1 (by linarith)
  refine le_trans (NNReal.coe_le_coe.mpr ?_) hT
  apply FiniteLaw.probability_mono
  intro o ho
  have ho' : X.err ℓ j < (X.Dist1 S o j c : ℝ) := ho
  have hcount : (A.filter (fun y => y.2.1 ⊆ X.Sel o)).card = X.Dist1 S o j c := by
    have h : A.filter (fun y => y.2.1 ⊆ X.Sel o) =
        X.U.sigma (fun f => (X.L f ∩ X.Sel o).powersetCard 2 ×ˢ range (2 * X.GW S j c f)) := by
      ext y
      rw [mem_filter, hmem, mem_sigma, mem_product, mem_powersetCard, mem_range,
        subset_inter_iff]
      tauto
    rw [h, card_sigma]
    unfold State.Dist1
    refine sum_congr rfl (fun f _ => ?_)
    rw [card_product, card_powersetCard, card_range, shrink_choose_two]
  -- the numbers
  have hmax1 : max (Real.exp 2 * (2 * k * eps ℓ)) s = s := by
    apply max_eq_right
    have hn := num.n10c
    linarith
  have hnn : 0 ≤ eps ℓ * X.om * P := by positivity
  have hbound : ((2 * k : ℕ) : ℝ) * 2 * (max (Real.exp 2 * (eps ℓ ^ 2 * (X.om * P))) s *
      max (Real.exp 2 * (2 * k * eps ℓ)) s) ≤ X.err ℓ j := by
    rw [hmax1, herr]
    push_cast
    apply shrink_max_bound
    · have h10 := num.n10a
      unfold delta at h10 ⊢
      nlinarith [mul_le_mul_of_nonneg_right h10 hnn]
    · have h10 := num.n10b
      have hmono : eps ℓ * X.om * X.lam ≤ eps ℓ * X.om * P :=
        mul_le_mul_of_nonneg_left hPl (by positivity)
      unfold delta at h10 ⊢
      nlinarith
  have hgoal : ((2 * k : ℕ) : ℝ) * 2 * (max (Real.exp 2 * (eps ℓ ^ 2 * (X.om * P))) s *
      max (Real.exp 2 * (2 * k * eps ℓ)) s) <
        ((A.filter (fun y => y.2.1 ⊆ X.Sel o)).card : ℝ) := by
    rw [hcount]
    exact lt_of_le_of_lt hbound ho'
  exact hgoal

end State

/- ## 9. The statements of the round -/

/-- (B-ii) and (B-iii) from (K2) and the numerical conditions; the threshold is `ℓ₀ = 0`. -/
theorem shrink_claimShrink (hLB : LocalBounds) (hNum : Numerics) : ClaimShrink := by
  intro k a
  refine ⟨0, ?_⟩
  intro V K _ _ S ℓ X _ ctx c hc
  have num := hNum k a ℓ X.lam X.om ctx.hk ctx.ha ctx.rc
  obtain ⟨hK2, -⟩ := hLB k a V K S ℓ ctx.trimmed X ctx.isState
  exact ⟨fun j hj2 hj3 => X.shrink_bii S ℓ num ctx.isState hK2 hc hj2 hj3,
    X.shrink_biii S ℓ num ctx.isState hK2 hc⟩

/-- Dist₁ from Lemma R3 and the numerical conditions (`LocalBounds` is not needed); the
threshold is `ℓ₀ = 0`. -/
theorem shrink_dist1_of (hNum : Numerics) (hR3 : DestroyInequality) : Dist1 := by
  intro k a
  refine ⟨0, ?_⟩
  intro V K _ _ S ℓ X _ ctx c hc j hj2 hj4
  have num := hNum k a ℓ X.lam X.om ctx.hk ctx.ha ctx.rc
  obtain ⟨-, -, hGsum, -, hGle, -⟩ := hR3 k a V K S ℓ ctx.trimmed X ctx.isState c hc j hj2 hj4
  exact X.shrink_dist1 S ℓ num ctx.isState hc hj2 hj4 hGsum hGle

end STT

open STT

/-- Module R2: (B-ii) and (B-iii) (acceptance form). -/
theorem claimShrink_of : STT.LocalBounds → STT.Numerics → STT.ClaimShrink :=
  shrink_claimShrink

/-- Module R4b: Dist₁ (acceptance form). -/
theorem dist1_of : STT.LocalBounds → STT.Numerics → STT.DestroyInequality → STT.Dist1 :=
  fun _ hNum hR3 => shrink_dist1_of hNum hR3

end Erdos1194Log
