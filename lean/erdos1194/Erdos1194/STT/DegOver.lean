import Erdos1194.STT.Round
import Erdos1194.STT.Destroy
import Erdos1194.STT.DegOverTools

/-!
# Erdős 1194, upper side: module R4d, the tails of `Deg` and `Over` (STT_PROOF §6.7)

Proved here (no `sorry`):

* `degOver_of : STT.LocalBounds → STT.Numerics → STT.DestroyInequality → STT.DegOver`.

The route.  The causes of a conflict `R ∈ 𝓡_j(c)` get coordinates of the round
(`State.degOverCv`), and `Deg`, `Over` become the abstract quantities of `DegOverTools.lean`
(`degOver_Deg_eq`, `degOver_Over_eq`).  The counts that the abstract tail bounds need:

* `degOver_N_le_four`: at most 4 causes of one conflict have one variable;
* `degOver_sum_N_le`: at most `k² + k` pairs (conflict, cause) have one variable
  (`h(s) ≤ k²`, `G(cl s) ≤ k`, `g(c′) ≤ k`);
* `degOver_sigma_le`: the probabilities of the causes of one conflict have the sum
  `≤ 3·(2κ + ε)`;
* `degOver_card_mono_le`: one conflict has at most `2·(j−1)²·k` pairs of causes with one variable
  ((K3), (K4)).

`Deg`: (P1′) with `b = 4k²`, `μ = t = δεωλ^(j−1)/2`, conditions (n12).
`Over`: Lemma T with `i = 2`, `m = 4(k² + k)`, `μ₀ = (9/2)(2κ + ε)²·ωλ^(j−1)`,
`μ₁ = (k² + k)·3(2κ + ε)`, conditions (n13).  The threshold is `ℓ₀ = 0`.
-/

namespace Erdos1194Log
namespace STT

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

variable {V K : Type} [DecidableEq V] [DecidableEq K]

/- ## 0. Real arithmetic -/

theorem degOver_delta_pos : (0 : ℝ) < delta := by
  unfold delta
  norm_num

theorem degOver_choose_le {n : ℕ} (h : n ≤ 4) : n.choose 2 ≤ 2 * n := by
  interval_cases n <;> decide

/-- The mean of `Deg`: `(ε/λ)·d·2(j−1)²k ≤ δεωλ^(j−1)/2`, from `36k ≤ δλ`. -/
theorem degOver_arith_deg {k ε ω lam P jm d : ℝ} (hk : 0 ≤ k) (hε : 0 < ε) (hω : 0 < ω)
    (hl : 1 ≤ lam) (hP : 0 < P) (hjm0 : 0 ≤ jm) (hjm : jm ≤ 3) (hd0 : 0 ≤ d)
    (hd : jm * d ≤ ω * P) (h12a : 36 * k ≤ delta * lam) :
    ε / lam * (d * (2 * (jm * jm * k))) ≤ delta * ε * ω * P / 2 := by
  have hl0 : 0 < lam := by linarith
  have h1 : jm * (jm * d) ≤ 3 * (ω * P) := mul_le_mul hjm hd (mul_nonneg hjm0 hd0) (by norm_num)
  have h2 : d * (2 * (jm * jm * k)) ≤ 6 * k * (ω * P) := by
    have h := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hk)
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hl0]
  have h3 := mul_le_mul_of_nonneg_left h2 hε.le
  have hE : 0 ≤ ε * ω * P := mul_nonneg (mul_nonneg hε.le hω.le) hP.le
  have h4 := mul_le_mul_of_nonneg_left h12a hE
  have h5 : 0 ≤ ε * ω * P * k := mul_nonneg hE hk
  linarith

/-- The exponent of (P1′) for `Deg`. -/
theorem degOver_arith_exp {k s E : ℝ} (hk : 1 ≤ k) (hs : 0 ≤ s) (hE : 48 * k ^ 2 * s ≤ E) :
    -(3 * (E / 2)) / (8 * (4 * k ^ 2)) ≤ -s := by
  have hk0 : 0 < k := by linarith
  have hk2 : 0 < 8 * (4 * k ^ 2) := by
    have := pow_pos hk0 2
    linarith
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ hk2]
  have h1 : 0 ≤ k ^ 2 * s := mul_nonneg (sq_nonneg k) hs
  linarith

/-- The bound of Lemma T for `Over` is at most `δεωλ^(j−1)`, from (n13). -/
theorem degOver_arith_over {k ε ω lam s P : ℝ} (hk : 1 ≤ k) (hε : 0 < ε) (hω : 0 < ω)
    (hs : 1 ≤ s) (hlP : lam ≤ P) (hP : 0 < P)
    (h13a : 288 * Real.exp 2 * k ^ 2 * ε * (1 + ω) ^ 2 * s ≤ delta)
    (h13b : 16 * k ^ 2 * s ^ 2 ≤ delta * ε * ω * lam)
    (h13c : 12 * Real.exp 2 * k ^ 2 * ε * (1 + ω) ≤ s) :
    ((k ^ 2 + k) * 4) * 2 * (max (Real.exp 2 * (9 / 2 * (2 * (ε * ω) + ε) ^ 2 * (ω * P))) s *
      max (Real.exp 2 * ((k ^ 2 + k) * (3 * (2 * (ε * ω) + ε)))) s) ≤ delta * ε * ω * P := by
  have he : 0 < Real.exp 2 := Real.exp_pos 2
  have hδ : (0 : ℝ) < delta := degOver_delta_pos
  have hk0 : 0 < k := by linarith
  have hs0 : 0 < s := by linarith
  have hkk : k ≤ k ^ 2 := by nlinarith
  have hE : 0 ≤ ε * ω * P := mul_nonneg (mul_nonneg hε.le hω.le) hP.le
  have hεω : 0 ≤ ε * ω := mul_nonneg hε.le hω.le
  have hωP : 0 ≤ ω * P := mul_nonneg hω.le hP.le
  have hlin : 2 * (ε * ω) + ε ≤ 2 * ε * (1 + ω) := by linarith
  have hlin0 : 0 ≤ 2 * (ε * ω) + ε := by linarith
  have hm2 : max (Real.exp 2 * ((k ^ 2 + k) * (3 * (2 * (ε * ω) + ε)))) s = s := by
    refine max_eq_right (le_trans ?_ h13c)
    have h1 : (k ^ 2 + k) * (3 * (2 * (ε * ω) + ε)) ≤ (2 * k ^ 2) * (3 * (2 * ε * (1 + ω))) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 he.le
    linarith
  rw [hm2]
  have hμ : 9 / 2 * (2 * (ε * ω) + ε) ^ 2 * (ω * P) ≤ 18 * ε ^ 2 * (1 + ω) ^ 2 * (ω * P) := by
    have h1 : (2 * (ε * ω) + ε) ^ 2 ≤ (2 * ε * (1 + ω)) ^ 2 := pow_le_pow_left₀ hlin0 hlin 2
    have h2 := mul_le_mul_of_nonneg_right h1 hωP
    linarith
  have h16 : 0 ≤ 16 * k ^ 2 * s := by positivity
  have hM : max (Real.exp 2 * (9 / 2 * (2 * (ε * ω) + ε) ^ 2 * (ω * P))) s * (16 * k ^ 2 * s) ≤
      delta * ε * ω * P := by
    rw [max_mul_of_nonneg _ _ h16]
    refine max_le ?_ ?_
    · calc Real.exp 2 * (9 / 2 * (2 * (ε * ω) + ε) ^ 2 * (ω * P)) * (16 * k ^ 2 * s)
          ≤ Real.exp 2 * (18 * ε ^ 2 * (1 + ω) ^ 2 * (ω * P)) * (16 * k ^ 2 * s) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ he.le) h16
        _ = (288 * Real.exp 2 * k ^ 2 * ε * (1 + ω) ^ 2 * s) * (ε * ω * P) := by ring
        _ ≤ delta * (ε * ω * P) := mul_le_mul_of_nonneg_right h13a hE
        _ = delta * ε * ω * P := by ring
    · calc s * (16 * k ^ 2 * s) = 16 * k ^ 2 * s ^ 2 := by ring
        _ ≤ delta * ε * ω * lam := h13b
        _ ≤ delta * ε * ω * P :=
            mul_le_mul_of_nonneg_left hlP (mul_nonneg (mul_nonneg hδ.le hε.le) hω.le)
  have hM0 : 0 ≤ max (Real.exp 2 * (9 / 2 * (2 * (ε * ω) + ε) ^ 2 * (ω * P))) s * s :=
    mul_nonneg (le_trans hs0.le (le_max_right _ _)) hs0.le
  have h8 : (k ^ 2 + k) * 4 * 2 ≤ 16 * k ^ 2 := by linarith
  have h9 := mul_le_mul_of_nonneg_right h8 hM0
  linarith

namespace State

variable (S : StarSystem V K) (X : State V K)

/- ## 1. Basic facts about lists, residues and `𝓞(R)`: the lemmas `r3_…` of `STT/Destroy.lean`
(the copies `degOver_…` of this section were removed at merge round 4). -/

/- ## 2. The causes and their coordinates -/

theorem degOver_mem_causes_z {c c' : V} {R : Finset V} :
    Cause.z c' ∈ X.causes S c R ↔ c' ∈ X.others S c R := by
  simp [causes]

theorem degOver_mem_causes_b {c c' s : V} {R : Finset V} :
    Cause.b c' s ∈ X.causes S c R ↔ c' ∈ X.others S c R ∧ s ∈ (X.P S c').erase c := by
  simp [causes]

theorem degOver_mem_causes_u {c c' s : V} {R : Finset V} :
    Cause.u c' s ∈ X.causes S c R ↔ c' ∈ X.others S c R ∧ s ∈ X.L (S.cl c') := by
  simp [causes]

/-- The variable of a cause for `R ∈ 𝓡_j(c)` is a listed candidate. -/
theorem degOver_var_listed (hS : X.Struct S) {j : ℕ} {c : V} {R : Finset V}
    (hR : R ∈ X.Rj S j c) {e : Cause V} (he : e ∈ X.causes S c R) : e.var.1 ∈ X.listed := by
  cases e with
  | z c' => exact X.r3_others_listed S hR ((X.degOver_mem_causes_z S).mp he)
  | b c' s =>
    exact X.r3_P_subset S c' (mem_of_mem_erase ((X.degOver_mem_causes_b S).mp he).2)
  | u c' s =>
    obtain ⟨h1, h2⟩ := (X.degOver_mem_causes_u S).mp he
    exact X.r3_mem_listed
      (X.r3_listed S hS (X.r3_others_listed S hR h1)).1 h2

/-- The coordinate of the variable of a cause (the coordinate `(c, sel)` if the variable is not
a listed candidate; this case does not occur for the causes of a conflict of `𝓡_j(c)`). -/
def degOverCv {c : V} (hc : c ∈ X.listed) (e : Cause V) : X.Coord :=
  if h : e.var.1 ∈ X.listed then (⟨e.var.1, h⟩, e.var.2) else (⟨c, hc⟩, true)

omit [DecidableEq K] in
theorem degOver_cv_eq {c : V} (hc : c ∈ X.listed) {e : Cause V} (h : e.var.1 ∈ X.listed) :
    X.degOverCv hc e = (⟨e.var.1, h⟩, e.var.2) := dif_pos h

omit [DecidableEq K] in
theorem degOver_cv_inj {c : V} (hc : c ∈ X.listed) {e e' : Cause V} (h : e.var.1 ∈ X.listed)
    (h' : e'.var.1 ∈ X.listed) : X.degOverCv hc e = X.degOverCv hc e' ↔ e.var = e'.var := by
  simp only [X.degOver_cv_eq hc h, X.degOver_cv_eq hc h', Subtype.mk.injEq, Prod.ext_iff]

omit [DecidableEq K] in
/-- A variable has the value `1` iff its coordinate has the value `1`. -/
theorem degOver_on (o : X.Coord → Bool) {v : V} (hv : v ∈ X.listed) (b : Bool) :
    (v, b) ∈ X.onVars o ↔ o (⟨v, hv⟩, b) = true := by
  cases b <;> simp [onVars, Sel, Coin, hv]

/-- The true causes are the causes whose coordinate has the value `1`. -/
theorem degOver_trueCauses_eq (hS : X.Struct S) (o : X.Coord → Bool) {j : ℕ} {c : V}
    (hc : c ∈ X.listed) {R : Finset V} (hR : R ∈ X.Rj S j c) :
    X.trueCauses S o c R = degOverTrue (X.degOverCv hc) (X.causes S c) o R := by
  rw [trueCauses, degOverTrue]
  refine filter_congr (fun e he => ?_)
  have h := X.degOver_var_listed S hS hR he
  rw [X.degOver_cv_eq hc h]
  exact X.degOver_on o h e.var.2

/-- "One variable" for a set of causes of `R`, in the two encodings. -/
theorem degOver_mono_iff (hS : X.Struct S) {j : ℕ} {c : V} (hc : c ∈ X.listed) {R : Finset V}
    (hR : R ∈ X.Rj S j c) {Q : Finset (Cause V)} (hQ : Q ⊆ X.causes S c R) :
    (∃ v ∈ Q.image Cause.var, ∀ e ∈ Q, e.var = v) ↔
      ∃ v ∈ Q.image (X.degOverCv hc), ∀ e ∈ Q, X.degOverCv hc e = v := by
  have hl : ∀ e ∈ Q, e.var.1 ∈ X.listed := fun e he => X.degOver_var_listed S hS hR (hQ he)
  constructor
  · rintro ⟨v, hv, hall⟩
    obtain ⟨e0, he0, rfl⟩ := mem_image.mp hv
    exact ⟨_, mem_image_of_mem _ he0,
      fun e he => (X.degOver_cv_inj hc (hl e he) (hl e0 he0)).mpr (hall e he)⟩
  · rintro ⟨v, hv, hall⟩
    obtain ⟨e0, he0, rfl⟩ := mem_image.mp hv
    exact ⟨_, mem_image_of_mem _ he0,
      fun e he => (X.degOver_cv_inj hc (hl e he) (hl e0 he0)).mp (hall e he)⟩

/-- `Deg` in the abstract setting. -/
theorem degOver_Deg_eq (hS : X.Struct S) (o : X.Coord → Bool) {j : ℕ} {c : V}
    (hc : c ∈ X.listed) :
    X.Deg S o j c = degOverDeg (X.degOverCv hc) (X.Rj S j c) (X.causes S c) o := by
  rw [Deg, degOverDeg]
  refine sum_congr rfl (fun R hR => ?_)
  rw [X.degOver_trueCauses_eq S hS o hc hR]
  refine congrArg card (filter_congr (fun Q hQ => ?_))
  exact X.degOver_mono_iff S hS hc hR
    (fun e he => (mem_filter.mp ((mem_powersetCard.mp hQ).1 he)).1)

/-- `Over` in the abstract setting. -/
theorem degOver_Over_eq (hS : X.Struct S) (o : X.Coord → Bool) {j : ℕ} {c : V}
    (hc : c ∈ X.listed) :
    X.Over S o j c = degOverOver (X.degOverCv hc) (X.Rj S j c) (X.causes S c) o := by
  rw [Over, degOverOver]
  refine sum_congr rfl (fun R hR => ?_)
  rw [X.degOver_trueCauses_eq S hS o hc hR]
  refine congrArg card (filter_congr (fun Q hQ => ?_))
  exact not_congr (X.degOver_mono_iff S hS hc hR
    (fun e he => (mem_filter.mp ((mem_powersetCard.mp hQ).1 he)).1))

/- ## 3. The number of causes with a given variable -/

/-- The causes of `R` with the variable `Sel(s)`: type b and type u. -/
theorem degOver_filter_sel (hS : X.Struct S) {j : ℕ} {c : V} (hc : c ∈ X.listed)
    {R : Finset V} (hR : R ∈ X.Rj S j c) (x : {c // c ∈ X.listed}) :
    (X.causes S c R).filter (fun e => X.degOverCv hc e = (x, true)) ⊆
      ((X.others S c R).filter (fun c' => x.1 ∈ (X.P S c').erase c)).image
          (fun c' => Cause.b c' x.1) ∪
        ((X.others S c R).filter (fun c' => x.1 ∈ X.L (S.cl c'))).image
          (fun c' => Cause.u c' x.1) := by
  intro e he
  obtain ⟨he1, he2⟩ := mem_filter.mp he
  rw [X.degOver_cv_eq hc (X.degOver_var_listed S hS hR he1)] at he2
  have hv : e.var = (x.1, true) := congrArg (fun y : X.Coord => (y.1.1, y.2)) he2
  cases e with
  | z c' =>
    have h2 : false = true := congrArg Prod.snd hv
    exact absurd h2 (by decide)
  | b c' y =>
    have hy : y = x.1 := congrArg Prod.fst hv
    subst hy
    exact mem_union_left _ (mem_image.mpr
      ⟨c', mem_filter.mpr ((X.degOver_mem_causes_b S).mp he1), rfl⟩)
  | u c' y =>
    have hy : y = x.1 := congrArg Prod.fst hv
    subst hy
    exact mem_union_right _ (mem_image.mpr
      ⟨c', mem_filter.mpr ((X.degOver_mem_causes_u S).mp he1), rfl⟩)

/-- The causes of `R` with the variable `Z_x`: type z. -/
theorem degOver_filter_coin (hS : X.Struct S) {j : ℕ} {c : V} (hc : c ∈ X.listed)
    {R : Finset V} (hR : R ∈ X.Rj S j c) (x : {c // c ∈ X.listed}) :
    (X.causes S c R).filter (fun e => X.degOverCv hc e = (x, false)) ⊆
      ((X.others S c R).filter (fun c' => c' = x.1)).image Cause.z := by
  intro e he
  obtain ⟨he1, he2⟩ := mem_filter.mp he
  rw [X.degOver_cv_eq hc (X.degOver_var_listed S hS hR he1)] at he2
  have hv : e.var = (x.1, false) := congrArg (fun y : X.Coord => (y.1.1, y.2)) he2
  cases e with
  | z c' =>
    have hy : c' = x.1 := congrArg Prod.fst hv
    exact mem_image.mpr ⟨c', mem_filter.mpr ⟨(X.degOver_mem_causes_z S).mp he1, hy⟩, rfl⟩
  | b c' y =>
    have h2 : true = false := congrArg Prod.snd hv
    exact absurd h2 (by decide)
  | u c' y =>
    have h2 : true = false := congrArg Prod.snd hv
    exact absurd h2 (by decide)

theorem degOver_N_sel (hS : X.Struct S) {j : ℕ} {c : V} (hc : c ∈ X.listed)
    {R : Finset V} (hR : R ∈ X.Rj S j c) (x : {c // c ∈ X.listed}) :
    degOverN (X.degOverCv hc) (X.causes S c) R (x, true) ≤
      ((X.others S c R).filter (fun c' => x.1 ∈ (X.P S c').erase c)).card +
        ((X.others S c R).filter (fun c' => x.1 ∈ X.L (S.cl c'))).card :=
  (card_le_card (X.degOver_filter_sel S hS hc hR x)).trans
    ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))

theorem degOver_N_coin (hS : X.Struct S) {j : ℕ} {c : V} (hc : c ∈ X.listed)
    {R : Finset V} (hR : R ∈ X.Rj S j c) (x : {c // c ∈ X.listed}) :
    degOverN (X.degOverCv hc) (X.causes S c) R (x, false) ≤
      ((X.others S c R).filter (fun c' => c' = x.1)).card :=
  (card_le_card (X.degOver_filter_coin S hS hc hR x)).trans card_image_le

/-- At most one cause of `R` has the variable `Z_x`. -/
theorem degOver_N_coin_le_one (hS : X.Struct S) {j : ℕ} {c : V} (hc : c ∈ X.listed)
    {R : Finset V} (hR : R ∈ X.Rj S j c) (x : {c // c ∈ X.listed}) :
    degOverN (X.degOverCv hc) (X.causes S c) R (x, false) ≤ 1 :=
  (X.degOver_N_coin S hS hc hR x).trans (card_le_one.mpr
    (fun _ ha _ hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))

/-- At most one member of `𝓞(R)` is in the class of `s`. -/
theorem degOver_nu_le_one (hS : X.Struct S) {j : ℕ} {c : V} {R : Finset V}
    (hR : R ∈ X.Rj S j c) (s : V) :
    ((X.others S c R).filter (fun c' => s ∈ X.L (S.cl c'))).card ≤ 1 := by
  refine card_le_one.mpr (fun a ha b hb => ?_)
  obtain ⟨ha1, ha2⟩ := mem_filter.mp ha
  obtain ⟨hb1, hb2⟩ := mem_filter.mp hb
  have hUa := (X.r3_listed S hS (X.r3_others_listed S hR ha1)).1
  have hUb := (X.r3_listed S hS (X.r3_others_listed S hR hb1)).1
  have h1 := X.r3_cl_of_mem_L S hS hUa ha2
  have h2 := X.r3_cl_of_mem_L S hS hUb hb2
  exact X.r3_others_injOn S hR (mem_coe.mpr ha1) (mem_coe.mpr hb1) (h1.symm.trans h2)

/-- At most 4 causes of one conflict have one variable. -/
theorem degOver_N_le_four (hS : X.Struct S) {j : ℕ} {c : V} (hj : j ≤ 4) (hc : c ∈ X.listed)
    {R : Finset V} (hR : R ∈ X.Rj S j c) (v : X.Coord) :
    degOverN (X.degOverCv hc) (X.causes S c) R v ≤ 4 := by
  obtain ⟨x, b⟩ := v
  cases b
  · have h := X.degOver_N_coin_le_one S hS hc hR x
    omega
  · have h := X.degOver_N_sel S hS hc hR x
    have h1 : ((X.others S c R).filter (fun c' => x.1 ∈ (X.P S c').erase c)).card ≤ j - 1 :=
      (card_filter_le _ _).trans (le_of_eq (X.r3_card_others S hR))
    have h2 := X.degOver_nu_le_one S hS hR x.1
    omega

/-- `Σ_R #{c′ ∈ 𝓞(R) : s ∈ P(c′) ∖ {c}} ≤ h(s) ≤ k²`. -/
theorem degOver_sum_nb {k j : ℕ} {c : V} (hh : ∀ s, s ≠ c → X.hW S j c s ≤ k ^ 2) (s : V) :
    ∑ R ∈ X.Rj S j c, ((X.others S c R).filter (fun c' => s ∈ (X.P S c').erase c)).card ≤
      k ^ 2 := by
  have h0 : ∑ R ∈ X.Rj S j c,
      ((X.others S c R).filter (fun c' => s ∈ (X.P S c').erase c)).card =
      ∑ R ∈ X.Rj S j c, ∑ c' ∈ X.others S c R, (if s ∈ (X.P S c').erase c then 1 else 0) :=
    sum_congr rfl (fun R _ => card_filter _ _)
  rw [h0, ← X.r3_sum_gW S j c (fun c' => if s ∈ (X.P S c').erase c then 1 else 0)]
  by_cases hsc : s = c
  · refine le_trans (le_of_eq (sum_eq_zero (fun c' _ => ?_))) (Nat.zero_le _)
    rw [if_neg (fun hm => (mem_erase.mp hm).1 hsc), mul_zero]
  · refine le_trans (le_of_eq ?_) (hh s hsc)
    rw [hW, sum_filter]
    refine sum_congr rfl (fun c' _ => ?_)
    by_cases hP : s ∈ X.P S c'
    · rw [if_pos (mem_erase.mpr ⟨hsc, hP⟩), if_pos hP, mul_one]
    · rw [if_neg (fun hm => hP (mem_erase.mp hm).2), if_neg hP, mul_zero]

/-- `Σ_R #{c′ ∈ 𝓞(R) : s ∈ L(cl c′)} ≤ G(cl s) ≤ k`. -/
theorem degOver_sum_nu (hS : X.Struct S) {k j : ℕ} {c : V}
    (hG : ∀ f ∈ X.U, X.GW S j c f ≤ k) (s : V) :
    ∑ R ∈ X.Rj S j c, ((X.others S c R).filter (fun c' => s ∈ X.L (S.cl c'))).card ≤ k := by
  have h0 : ∑ R ∈ X.Rj S j c,
      ((X.others S c R).filter (fun c' => s ∈ X.L (S.cl c'))).card =
      ∑ R ∈ X.Rj S j c, ∑ c' ∈ X.others S c R, (if s ∈ X.L (S.cl c') then 1 else 0) :=
    sum_congr rfl (fun R _ => card_filter _ _)
  rw [h0, ← X.r3_sum_GW S hS j c (fun f => if s ∈ X.L f then 1 else 0)]
  have h1 : ∑ f ∈ X.U, X.GW S j c f * (if s ∈ X.L f then 1 else 0) =
      ∑ f ∈ X.U.filter (fun f => s ∈ X.L f), X.GW S j c f := by
    rw [sum_filter]
    refine sum_congr rfl (fun f _ => ?_)
    by_cases hf : s ∈ X.L f
    · rw [if_pos hf, if_pos hf, mul_one]
    · rw [if_neg hf, if_neg hf, mul_zero]
  rw [h1]
  have h2 : (X.U.filter (fun f => s ∈ X.L f)).card ≤ 1 := by
    refine card_le_one.mpr (fun f hf f' hf' => ?_)
    obtain ⟨hf1, hf2⟩ := mem_filter.mp hf
    obtain ⟨hf1', hf2'⟩ := mem_filter.mp hf'
    exact (X.r3_cl_of_mem_L S hS hf1 hf2).symm.trans
      (X.r3_cl_of_mem_L S hS hf1' hf2')
  calc ∑ f ∈ X.U.filter (fun f => s ∈ X.L f), X.GW S j c f
      ≤ (X.U.filter (fun f => s ∈ X.L f)).card • k :=
        sum_le_card_nsmul _ _ _ (fun f hf => hG f (mem_filter.mp hf).1)
    _ ≤ 1 * k := by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right k h2
    _ = k := one_mul k

/-- `Σ_R #{c′ ∈ 𝓞(R) : c′ = x} = g(x) ≤ k`. -/
theorem degOver_sum_nz {k j : ℕ} {c : V} (hg : ∀ c', X.gW S j c c' ≤ k) (x : V) :
    ∑ R ∈ X.Rj S j c, ((X.others S c R).filter (fun c' => c' = x)).card ≤ k := by
  have h0 : ∑ R ∈ X.Rj S j c, ((X.others S c R).filter (fun c' => c' = x)).card =
      ∑ R ∈ X.Rj S j c, ∑ c' ∈ X.others S c R, (if c' = x then 1 else 0) :=
    sum_congr rfl (fun R _ => card_filter _ _)
  rw [h0, ← X.r3_sum_gW S j c (fun c' => if c' = x then 1 else 0)]
  have h1 : ∀ c' ∈ X.nbr S j c, X.gW S j c c' * (if c' = x then 1 else 0) =
      if c' = x then X.gW S j c c' else 0 := by
    intro c' _
    by_cases h : c' = x
    · rw [if_pos h, if_pos h, mul_one]
    · rw [if_neg h, if_neg h, mul_zero]
  rw [sum_congr rfl h1, sum_ite_eq']
  split_ifs
  · exact hg x
  · exact Nat.zero_le _

/-- At most `k² + k` pairs (conflict, cause) have one variable. -/
theorem degOver_sum_N_le (hS : X.Struct S) {k j : ℕ} {c : V} (hc : c ∈ X.listed)
    (hg : ∀ c', X.gW S j c c' ≤ k) (hG : ∀ f ∈ X.U, X.GW S j c f ≤ k)
    (hh : ∀ s, s ≠ c → X.hW S j c s ≤ k ^ 2) (v : X.Coord) :
    ∑ R ∈ X.Rj S j c, degOverN (X.degOverCv hc) (X.causes S c) R v ≤ k ^ 2 + k := by
  obtain ⟨x, b⟩ := v
  cases b
  · calc ∑ R ∈ X.Rj S j c, degOverN (X.degOverCv hc) (X.causes S c) R (x, false)
        ≤ ∑ R ∈ X.Rj S j c, ((X.others S c R).filter (fun c' => c' = x.1)).card :=
          sum_le_sum (fun R hR => X.degOver_N_coin S hS hc hR x)
      _ ≤ k := X.degOver_sum_nz S hg x.1
      _ ≤ k ^ 2 + k := Nat.le_add_left _ _
  · calc ∑ R ∈ X.Rj S j c, degOverN (X.degOverCv hc) (X.causes S c) R (x, true)
        ≤ ∑ R ∈ X.Rj S j c,
            (((X.others S c R).filter (fun c' => x.1 ∈ (X.P S c').erase c)).card +
              ((X.others S c R).filter (fun c' => x.1 ∈ X.L (S.cl c'))).card) :=
          sum_le_sum (fun R hR => X.degOver_N_sel S hS hc hR x)
      _ = ∑ R ∈ X.Rj S j c,
            ((X.others S c R).filter (fun c' => x.1 ∈ (X.P S c').erase c)).card +
          ∑ R ∈ X.Rj S j c,
            ((X.others S c R).filter (fun c' => x.1 ∈ X.L (S.cl c'))).card := sum_add_distrib
      _ ≤ k ^ 2 + k := add_le_add (X.degOver_sum_nb S hh x.1) (X.degOver_sum_nu S hS hG x.1)

/- ## 4. Pairs of causes with one variable -/

/-- (K4): `|P(a) ∩ P(a′)| ≤ k` for two different listed candidates. -/
theorem degOver_PP_le {k : ℕ}
    (hK4 : ∀ c₁ ∈ X.listed, ∀ c₂ ∈ X.listed, c₁ ≠ c₂ →
      (X.listed.filter (fun x => x ≠ c₁ ∧ x ≠ c₂ ∧ (∃ R ∈ X.live S, c₁ ∈ R ∧ x ∈ R) ∧
        ∃ R ∈ X.live S, c₂ ∈ R ∧ x ∈ R)).card ≤ k)
    {a a' : V} (ha : a ∈ X.listed) (ha' : a' ∈ X.listed) (hne : a ≠ a') :
    (X.P S a ∩ X.P S a').card ≤ k := by
  refine (card_le_card ?_).trans (hK4 a ha a' ha' hne)
  intro s hs
  obtain ⟨h1, h2⟩ := mem_inter.mp hs
  obtain ⟨hsl, hsa, R, hR, hres⟩ := mem_filter.mp h1
  obtain ⟨-, hsa', R', hR', hres'⟩ := mem_filter.mp h2
  have m1 : a ∈ X.res S R := by
    rw [hres]
    exact mem_insert_self _ _
  have m2 : s ∈ X.res S R := by
    rw [hres]
    exact mem_insert_of_mem (mem_singleton_self _)
  have m3 : a' ∈ X.res S R' := by
    rw [hres']
    exact mem_insert_self _ _
  have m4 : s ∈ X.res S R' := by
    rw [hres']
    exact mem_insert_of_mem (mem_singleton_self _)
  exact mem_filter.mpr ⟨hsl, hsa, hsa', ⟨R, hR, X.res_subset S R m1, X.res_subset S R m2⟩,
    R', hR', X.res_subset S R' m3, X.res_subset S R' m4⟩

/-- (K3): `|P(a) ∩ L(f)| ≤ k` for a listed candidate and an unserved class. -/
theorem degOver_PL_le {k : ℕ}
    (hK3 : ∀ s ∈ X.listed, ∀ f ∈ X.U, ((X.L f).filter (fun c => s ∈ X.P S c)).card ≤ k)
    {a : V} (ha : a ∈ X.listed) {f : K} (hf : f ∈ X.U) : (X.P S a ∩ X.L f).card ≤ k := by
  refine (card_le_card ?_).trans (hK3 a ha f hf)
  intro s hs
  obtain ⟨h1, h2⟩ := mem_inter.mp hs
  obtain ⟨-, hsa, R, hR, hres⟩ := mem_filter.mp h1
  exact mem_filter.mpr ⟨h2, mem_filter.mpr ⟨ha, Ne.symm hsa, R, hR, hres.trans (pair_comm _ _)⟩⟩

/-- One conflict has at most `2·(j−1)²·k` pairs of causes with one variable: the pairs
`{(b, c′, s), (b, c″, s)}` with `c′ ≠ c″` and `{(b, c′, s), (u, c″, s)}`. -/
theorem degOver_card_mono_le (hS : X.Struct S) {k : ℕ}
    (hK3 : ∀ s ∈ X.listed, ∀ f ∈ X.U, ((X.L f).filter (fun c => s ∈ X.P S c)).card ≤ k)
    (hK4 : ∀ c₁ ∈ X.listed, ∀ c₂ ∈ X.listed, c₁ ≠ c₂ →
      (X.listed.filter (fun x => x ≠ c₁ ∧ x ≠ c₂ ∧ (∃ R ∈ X.live S, c₁ ∈ R ∧ x ∈ R) ∧
        ∃ R ∈ X.live S, c₂ ∈ R ∧ x ∈ R)).card ≤ k)
    {j : ℕ} {c : V} (hc : c ∈ X.listed) {R : Finset V} (hR : R ∈ X.Rj S j c) :
    (((X.causes S c R).powersetCard 2).filter
      (fun Q => ∃ v ∈ Q.image (X.degOverCv hc), ∀ e ∈ Q, X.degOverCv hc e = v)).card ≤
      2 * ((j - 1) * (j - 1) * k) := by
  have hcover : ((X.causes S c R).powersetCard 2).filter
      (fun Q => ∃ v ∈ Q.image (X.degOverCv hc), ∀ e ∈ Q, X.degOverCv hc e = v) ⊆
      (((X.others S c R) ×ˢ (X.others S c R)).filter (fun cc => cc.1 ≠ cc.2)).biUnion
          (fun cc => (X.P S cc.1 ∩ X.P S cc.2).image
            (fun s => ({Cause.b cc.1 s, Cause.b cc.2 s} : Finset (Cause V)))) ∪
        ((X.others S c R) ×ˢ (X.others S c R)).biUnion
          (fun cc => (X.P S cc.1 ∩ X.L (S.cl cc.2)).image
            (fun s => ({Cause.b cc.1 s, Cause.u cc.2 s} : Finset (Cause V)))) := by
    intro Q hQ
    obtain ⟨hQ2, hmono⟩ := mem_filter.mp hQ
    obtain ⟨e, e', he, he', hne, rfl⟩ := degOver_pair _ hQ2
    have hv : e.var = e'.var :=
      (X.degOver_cv_inj hc (X.degOver_var_listed S hS hR he)
        (X.degOver_var_listed S hS hR he')).mp ((degOver_mono_pair _ e e').mp hmono)
    cases e with
    | z a =>
      cases e' with
      | z a' =>
        have h1 : a = a' := congrArg Prod.fst hv
        exact absurd (congrArg Cause.z h1) hne
      | b a' s' =>
        have h2 : false = true := congrArg Prod.snd hv
        exact absurd h2 (by decide)
      | u a' s' =>
        have h2 : false = true := congrArg Prod.snd hv
        exact absurd h2 (by decide)
    | b a s =>
      obtain ⟨hO, hs⟩ := (X.degOver_mem_causes_b S).mp he
      cases e' with
      | z a' =>
        have h2 : true = false := congrArg Prod.snd hv
        exact absurd h2 (by decide)
      | b a' s' =>
        obtain ⟨hO', hs'⟩ := (X.degOver_mem_causes_b S).mp he'
        have h1 : s = s' := congrArg Prod.fst hv
        subst h1
        have haa : a ≠ a' := fun h => hne (by rw [h])
        exact mem_union_left _ (mem_biUnion.mpr ⟨(a, a'),
          mem_filter.mpr ⟨mem_product.mpr ⟨hO, hO'⟩, haa⟩,
          mem_image.mpr ⟨s, mem_inter.mpr ⟨mem_of_mem_erase hs, mem_of_mem_erase hs'⟩, rfl⟩⟩)
      | u a' s' =>
        obtain ⟨hO', hs'⟩ := (X.degOver_mem_causes_u S).mp he'
        have h1 : s = s' := congrArg Prod.fst hv
        subst h1
        exact mem_union_right _ (mem_biUnion.mpr ⟨(a, a'), mem_product.mpr ⟨hO, hO'⟩,
          mem_image.mpr ⟨s, mem_inter.mpr ⟨mem_of_mem_erase hs, hs'⟩, rfl⟩⟩)
    | u a s =>
      obtain ⟨hO, hs⟩ := (X.degOver_mem_causes_u S).mp he
      cases e' with
      | z a' =>
        have h2 : true = false := congrArg Prod.snd hv
        exact absurd h2 (by decide)
      | b a' s' =>
        obtain ⟨hO', hs'⟩ := (X.degOver_mem_causes_b S).mp he'
        have h1 : s = s' := congrArg Prod.fst hv
        subst h1
        exact mem_union_right _ (mem_biUnion.mpr ⟨(a', a), mem_product.mpr ⟨hO', hO⟩,
          mem_image.mpr ⟨s, mem_inter.mpr ⟨mem_of_mem_erase hs', hs⟩, pair_comm _ _⟩⟩)
      | u a' s' =>
        obtain ⟨hO', hs'⟩ := (X.degOver_mem_causes_u S).mp he'
        have h1 : s = s' := congrArg Prod.fst hv
        subst h1
        have hUa := (X.r3_listed S hS (X.r3_others_listed S hR hO)).1
        have hUa' := (X.r3_listed S hS (X.r3_others_listed S hR hO')).1
        have h3 := X.r3_cl_of_mem_L S hS hUa hs
        have h4 := X.r3_cl_of_mem_L S hS hUa' hs'
        have haa : a = a' :=
          X.r3_others_injOn S hR (mem_coe.mpr hO) (mem_coe.mpr hO') (h3.symm.trans h4)
        exact absurd (by rw [haa]) hne
  have hprod : ((X.others S c R) ×ˢ (X.others S c R)).card = (j - 1) * (j - 1) := by
    rw [card_product, X.r3_card_others S hR]
  have hB1 : ((((X.others S c R) ×ˢ (X.others S c R)).filter (fun cc => cc.1 ≠ cc.2)).biUnion
      (fun cc => (X.P S cc.1 ∩ X.P S cc.2).image
        (fun s => ({Cause.b cc.1 s, Cause.b cc.2 s} : Finset (Cause V))))).card ≤
      (j - 1) * (j - 1) * k := by
    refine (card_biUnion_le_card_mul _ _ k (fun cc hcc => ?_)).trans
      (Nat.mul_le_mul_right k ((card_filter_le _ _).trans (le_of_eq hprod)))
    obtain ⟨hcc1, hcc2⟩ := mem_filter.mp hcc
    obtain ⟨h1, h2⟩ := mem_product.mp hcc1
    exact card_image_le.trans (X.degOver_PP_le S hK4 (X.r3_others_listed S hR h1)
      (X.r3_others_listed S hR h2) hcc2)
  have hB2 : (((X.others S c R) ×ˢ (X.others S c R)).biUnion
      (fun cc => (X.P S cc.1 ∩ X.L (S.cl cc.2)).image
        (fun s => ({Cause.b cc.1 s, Cause.u cc.2 s} : Finset (Cause V))))).card ≤
      (j - 1) * (j - 1) * k := by
    refine (card_biUnion_le_card_mul _ _ k (fun cc hcc => ?_)).trans
      (Nat.mul_le_mul_right k (le_of_eq hprod))
    obtain ⟨h1, h2⟩ := mem_product.mp hcc
    exact card_image_le.trans (X.degOver_PL_le S hK3 (X.r3_others_listed S hR h1)
      (X.r3_listed S hS (X.r3_others_listed S hR h2)).1)
  have h := (card_le_card hcover).trans ((card_union_le _ _).trans (add_le_add hB1 hB2))
  omega

/- ## 5. The weights and the probabilities -/

/-- `|P(c′)| ≤ d₂(c′)`. -/
theorem degOver_card_P_le (c' : V) : (X.P S c').card ≤ X.d S 2 c' := by
  have hsub : X.P S c' ⊆ (X.Rj S 2 c').biUnion (X.others S c') := by
    intro s hs
    obtain ⟨-, hne, R, hR, hres⟩ := mem_filter.mp hs
    have m1 : c' ∈ X.res S R := by
      rw [hres]
      exact mem_insert_self _ _
    have m2 : s ∈ X.res S R := by
      rw [hres]
      exact mem_insert_of_mem (mem_singleton_self _)
    have m3 : (X.res S R).card = 2 := by
      rw [hres, card_pair (Ne.symm hne)]
    exact mem_biUnion.mpr ⟨R, (X.r3_mem_Rj S).mpr ⟨hR, m1, m3⟩,
      (X.r3_mem_others S).mpr ⟨m2, hne⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [sum_congr rfl (fun R hR => X.r3_card_others S hR), sum_const, smul_eq_mul, d]
  omega

/-- (3.1): `(j − 1)·d_j(c) ≤ ω·λ^(j−1)` for a listed candidate, from (J3). -/
theorem degOver_d_le (hJ3 : X.J3 S) (hlam : 1 ≤ X.lam) {c : V} (hc : c ∈ X.listed) {j : ℕ}
    (h2 : 2 ≤ j) (h4 : j ≤ 4) :
    ((j - 1 : ℕ) : ℝ) * X.d S j c ≤ X.om * (X.lam : ℝ) ^ (j - 1) := by
  have hw := hJ3 c hc
  have hl : (0 : ℝ) < X.lam := by exact_mod_cast hlam
  have ha : (0 : ℝ) ≤ (X.d S 2 c : ℝ) / X.lam := by positivity
  have hb : (0 : ℝ) ≤ 2 * (X.d S 3 c : ℝ) / (X.lam : ℝ) ^ 2 := by positivity
  have hd : (0 : ℝ) ≤ 3 * (X.d S 4 c : ℝ) / (X.lam : ℝ) ^ 3 := by positivity
  unfold State.w at hw
  have hj : j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hj with rfl | rfl | rfl
  · have h : (X.d S 2 c : ℝ) / X.lam ≤ X.om := by linarith
    rw [div_le_iff₀ hl] at h
    norm_num
    linarith
  · have h : 2 * (X.d S 3 c : ℝ) / (X.lam : ℝ) ^ 2 ≤ X.om := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    norm_num
    linarith
  · have h : 3 * (X.d S 4 c : ℝ) / (X.lam : ℝ) ^ 3 ≤ X.om := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    norm_num
    linarith

variable (ℓ : ℕ)

/-- `p·|P(c′)| ≤ κ` (this is `ρ_{c′} ≥ 0`). -/
theorem degOver_p_card_P_le (hJ3 : X.J3 S) (hlam : 1 ≤ X.lam) (hε : 0 ≤ eps ℓ) {c' : V}
    (hc' : c' ∈ X.listed) : X.pSel ℓ * (X.P S c').card ≤ X.kap ℓ := by
  have h1 : ((X.P S c').card : ℝ) ≤ X.d S 2 c' := by exact_mod_cast X.degOver_card_P_le S c'
  have h2' : (X.d S 2 c' : ℝ) ≤ X.om * X.lam := by
    have h2 := X.degOver_d_le S hJ3 hlam hc' (le_refl 2) (by norm_num)
    norm_num at h2
    exact h2
  have hl : (0 : ℝ) < X.lam := by exact_mod_cast hlam
  rw [pSel, kap, div_mul_eq_mul_div, div_le_iff₀ hl]
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2') hε
  linarith

/-- The probability of a `sel` coordinate is at most `p`. -/
theorem degOver_coordP_sel (hp : 0 ≤ X.pSel ℓ) (x : {c // c ∈ X.listed}) :
    ((X.coordP S ℓ (x, true) : ℝ≥0) : ℝ) ≤ X.pSel ℓ := by
  have h : X.coordP S ℓ (x, true) ≤ Real.toNNReal (X.pSel ℓ) := min_le_right _ _
  calc ((X.coordP S ℓ (x, true) : ℝ≥0) : ℝ)
      ≤ ((Real.toNNReal (X.pSel ℓ) : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr h
    _ = X.pSel ℓ := Real.coe_toNNReal _ hp

/-- The probability of a `coin` coordinate is at most `κ`. -/
theorem degOver_coordP_coin (hκ : 0 ≤ X.kap ℓ) (hp : 0 ≤ X.pSel ℓ) (x : {c // c ∈ X.listed}) :
    ((X.coordP S ℓ (x, false) : ℝ≥0) : ℝ) ≤ X.kap ℓ := by
  have h : X.coordP S ℓ (x, false) ≤ Real.toNNReal (X.rho S ℓ x.1) := min_le_right _ _
  have h1 : X.rho S ℓ x.1 ≤ X.kap ℓ := by
    have := mul_nonneg hp (Nat.cast_nonneg (α := ℝ) (X.P S x.1).card)
    rw [rho]
    linarith
  calc ((X.coordP S ℓ (x, false) : ℝ≥0) : ℝ)
      ≤ ((Real.toNNReal (X.rho S ℓ x.1) : ℝ≥0) : ℝ) := NNReal.coe_le_coe.mpr h
    _ = max (X.rho S ℓ x.1) 0 := Real.coe_toNNReal' _
    _ ≤ X.kap ℓ := max_le h1 hκ

/-- The weight of a cause: `p` for a `sel` variable, `κ` for a `coin` variable. -/
noncomputable def degOverW (e : Cause V) : ℝ := if e.var.2 = true then X.pSel ℓ else X.kap ℓ

omit [DecidableEq V] [DecidableEq K] in
theorem degOverW_z (c' : V) : X.degOverW ℓ (Cause.z c') = X.kap ℓ := by
  simp [degOverW, Cause.var]

omit [DecidableEq V] [DecidableEq K] in
theorem degOverW_b (c' s : V) : X.degOverW ℓ (Cause.b c' s) = X.pSel ℓ := by
  simp [degOverW, Cause.var]

omit [DecidableEq V] [DecidableEq K] in
theorem degOverW_u (c' s : V) : X.degOverW ℓ (Cause.u c' s) = X.pSel ℓ := by
  simp [degOverW, Cause.var]

/-- The probability of the coordinate of a cause is at most its weight. -/
theorem degOver_coordP_le (hp0 : 0 ≤ X.pSel ℓ) (hκ0 : 0 ≤ X.kap ℓ) (hS : X.Struct S) {j : ℕ}
    {c : V} (hc : c ∈ X.listed) {R : Finset V} (hR : R ∈ X.Rj S j c) {e : Cause V}
    (he : e ∈ X.causes S c R) :
    ((X.coordP S ℓ (X.degOverCv hc e) : ℝ≥0) : ℝ) ≤ X.degOverW ℓ e := by
  rw [X.degOver_cv_eq hc (X.degOver_var_listed S hS hR he), degOverW]
  cases h : e.var.2
  · rw [if_neg (by decide)]
    exact X.degOver_coordP_coin S ℓ hκ0 hp0 _
  · rw [if_pos rfl]
    exact X.degOver_coordP_sel S ℓ hp0 _

/-- `σ_R ≤ 3·(2κ + ε)`: the sum of the probabilities of the causes of one conflict. -/
theorem degOver_sigma_le (hS : X.Struct S) (hJ3 : X.J3 S) (hlam : 1 ≤ X.lam) (hε : 0 ≤ eps ℓ)
    (hom : 0 ≤ X.om) {j : ℕ} {c : V} (hj4 : j ≤ 4) (hc : c ∈ X.listed) {R : Finset V}
    (hR : R ∈ X.Rj S j c) :
    ∑ e ∈ X.causes S c R, ((X.coordP S ℓ (X.degOverCv hc e) : ℝ≥0) : ℝ) ≤
      3 * (2 * X.kap ℓ + eps ℓ) := by
  have hl : (0 : ℝ) < X.lam := by exact_mod_cast hlam
  have hp0 : 0 ≤ X.pSel ℓ := div_nonneg hε hl.le
  have hκ0 : 0 ≤ X.kap ℓ := mul_nonneg hε hom
  have hW0 : ∀ e, 0 ≤ X.degOverW ℓ e := fun e => by
    rw [degOverW]
    split_ifs <;> assumption
  have h1 : ∑ e ∈ X.causes S c R, ((X.coordP S ℓ (X.degOverCv hc e) : ℝ≥0) : ℝ) ≤
      ∑ e ∈ X.causes S c R, X.degOverW ℓ e :=
    sum_le_sum (fun e he => X.degOver_coordP_le S ℓ hp0 hκ0 hS hc hR he)
  have hz : ∑ e ∈ (X.others S c R).image Cause.z, X.degOverW ℓ e ≤
      ((X.others S c R).card : ℝ) * X.kap ℓ := by
    calc ∑ e ∈ (X.others S c R).image Cause.z, X.degOverW ℓ e
        ≤ ∑ c' ∈ X.others S c R, X.degOverW ℓ (Cause.z c') :=
          degOver_sum_image_le _ hW0 _ _
      _ = ((X.others S c R).card : ℝ) * X.kap ℓ := by
          rw [sum_congr rfl (fun c' _ => X.degOverW_z ℓ c'), sum_const, nsmul_eq_mul]
  have hb : ∑ e ∈ (X.others S c R).biUnion
        (fun c' => ((X.P S c').erase c).image (Cause.b c')), X.degOverW ℓ e ≤
      ((X.others S c R).card : ℝ) * X.kap ℓ := by
    calc ∑ e ∈ (X.others S c R).biUnion
          (fun c' => ((X.P S c').erase c).image (Cause.b c')), X.degOverW ℓ e
        ≤ ∑ c' ∈ X.others S c R, ∑ e ∈ ((X.P S c').erase c).image (Cause.b c'),
            X.degOverW ℓ e := degOver_sum_biUnion_le _ hW0 _ _
      _ ≤ ∑ _c' ∈ X.others S c R, X.kap ℓ := by
          refine sum_le_sum (fun c' hc' => ?_)
          refine (degOver_sum_image_le _ hW0 _ _).trans ?_
          rw [sum_congr rfl (fun s _ => X.degOverW_b ℓ c' s), sum_const, nsmul_eq_mul]
          have hcard : (((X.P S c').erase c).card : ℝ) ≤ (X.P S c').card := by
            exact_mod_cast card_le_card (erase_subset _ _)
          have h2 := X.degOver_p_card_P_le S ℓ hJ3 hlam hε (X.r3_others_listed S hR hc')
          have h3 := mul_le_mul_of_nonneg_left hcard hp0
          linarith
      _ = ((X.others S c R).card : ℝ) * X.kap ℓ := by rw [sum_const, nsmul_eq_mul]
  have hu : ∑ e ∈ (X.others S c R).biUnion
        (fun c' => (X.L (S.cl c')).image (Cause.u c')), X.degOverW ℓ e ≤
      ((X.others S c R).card : ℝ) * eps ℓ := by
    calc ∑ e ∈ (X.others S c R).biUnion
          (fun c' => (X.L (S.cl c')).image (Cause.u c')), X.degOverW ℓ e
        ≤ ∑ c' ∈ X.others S c R, ∑ e ∈ (X.L (S.cl c')).image (Cause.u c'),
            X.degOverW ℓ e := degOver_sum_biUnion_le _ hW0 _ _
      _ ≤ ∑ _c' ∈ X.others S c R, eps ℓ := by
          refine sum_le_sum (fun c' hc' => ?_)
          refine (degOver_sum_image_le _ hW0 _ _).trans ?_
          rw [sum_congr rfl (fun s _ => X.degOverW_u ℓ c' s), sum_const, nsmul_eq_mul,
            (hS.2.2 _ (X.r3_listed S hS (X.r3_others_listed S hR hc')).1).2, pSel]
          have h2 : (X.lam : ℝ) * (eps ℓ / X.lam) = eps ℓ := by field_simp
          exact le_of_eq h2
      _ = ((X.others S c R).card : ℝ) * eps ℓ := by rw [sum_const, nsmul_eq_mul]
  have hsplit : ∑ e ∈ X.causes S c R, X.degOverW ℓ e ≤
      ∑ e ∈ (X.others S c R).image Cause.z, X.degOverW ℓ e +
        ∑ e ∈ (X.others S c R).biUnion
          (fun c' => ((X.P S c').erase c).image (Cause.b c')), X.degOverW ℓ e +
        ∑ e ∈ (X.others S c R).biUnion
          (fun c' => (X.L (S.cl c')).image (Cause.u c')), X.degOverW ℓ e := by
    rw [causes]
    have h2 := degOver_sum_union_le (X.degOverW ℓ) hW0
      ((X.others S c R).image Cause.z ∪ (X.others S c R).biUnion
        (fun c' => ((X.P S c').erase c).image (Cause.b c')))
      ((X.others S c R).biUnion (fun c' => (X.L (S.cl c')).image (Cause.u c')))
    have h3 := degOver_sum_union_le (X.degOverW ℓ) hW0 ((X.others S c R).image Cause.z)
      ((X.others S c R).biUnion (fun c' => ((X.P S c').erase c).image (Cause.b c')))
    linarith
  have hcardO : ((X.others S c R).card : ℝ) ≤ 3 := by
    rw [X.r3_card_others S hR]
    exact_mod_cast (show j - 1 ≤ 3 by omega)
  have h4 := mul_le_mul_of_nonneg_right hcardO (by linarith : 0 ≤ 2 * X.kap ℓ + eps ℓ)
  linarith

/- ## 6. The two tail bounds -/

/-- The tail of `Deg` (STT_PROOF §6.7, first part). -/
theorem degOver_deg_bound {k a : ℕ} (hS : X.Struct S) (hlam : 1 ≤ X.lam) (hom : 0 < X.om)
    (hJ3 : X.J3 S) (hNC : NumCond k (eps ℓ) X.om X.lam (sPar a ℓ))
    (hK3 : ∀ s ∈ X.listed, ∀ f ∈ X.U, ((X.L f).filter (fun c => s ∈ X.P S c)).card ≤ k)
    (hK4 : ∀ c₁ ∈ X.listed, ∀ c₂ ∈ X.listed, c₁ ≠ c₂ →
      (X.listed.filter (fun x => x ≠ c₁ ∧ x ≠ c₂ ∧ (∃ R ∈ X.live S, c₁ ∈ R ∧ x ∈ R) ∧
        ∃ R ∈ X.live S, c₂ ∈ R ∧ x ∈ R)).card ≤ k)
    {j : ℕ} {c : V} (hc : c ∈ X.listed) (hg : ∀ c', X.gW S j c c' ≤ k)
    (hG : ∀ f ∈ X.U, X.GW S j c f ≤ k) (hh : ∀ s, s ≠ c → X.hW S j c s ≤ k ^ 2)
    (hj2 : 2 ≤ j) (hj4 : j ≤ 4) :
    (((X.law S ℓ).probability (fun o => X.err ℓ j < (X.Deg S o j c : ℝ)) : ℝ≥0) : ℝ) ≤
      Real.exp (-sPar a ℓ) := by
  have hε := hNC.eps_pos
  have hl : (1 : ℝ) ≤ X.lam := hNC.lam_ge
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hNC.k_ge
  have hs7 := hNC.s_ge
  have hP1 : (X.lam : ℝ) ≤ (X.lam : ℝ) ^ (j - 1) := by
    have h := pow_le_pow_right₀ hl (show 1 ≤ j - 1 by omega)
    rwa [pow_one] at h
  have hP0 : (0 : ℝ) < (X.lam : ℝ) ^ (j - 1) := by linarith
  have hp0 : 0 ≤ X.pSel ℓ := div_nonneg hε.le (by linarith)
  have herr : X.err ℓ j = delta * eps ℓ * X.om * (X.lam : ℝ) ^ (j - 1) := rfl
  have hDεω : 0 ≤ delta * eps ℓ * X.om :=
    mul_nonneg (mul_nonneg degOver_delta_pos.le hε.le) hom.le
  have herr48 : 48 * (k : ℝ) ^ 2 * sPar a ℓ ≤ X.err ℓ j := by
    have h1 := hNC.n12b
    have h2 := mul_le_mul_of_nonneg_left hP1 hDεω
    rw [herr]
    linarith
  have herr0 : 0 < X.err ℓ j := by
    rw [herr]
    exact mul_pos (mul_pos (mul_pos degOver_delta_pos hε) hom) hP0
  have ha : ∀ v : X.Coord, (∑ R ∈ X.Rj S j c,
      ((degOverN (X.degOverCv hc) (X.causes S c) R v).choose 2 : ℝ)) ≤ 4 * (k : ℝ) ^ 2 := by
    intro v
    have hnat : ∑ R ∈ X.Rj S j c, (degOverN (X.degOverCv hc) (X.causes S c) R v).choose 2 ≤
        2 * (k ^ 2 + k) := by
      calc ∑ R ∈ X.Rj S j c, (degOverN (X.degOverCv hc) (X.causes S c) R v).choose 2
          ≤ ∑ R ∈ X.Rj S j c, 2 * degOverN (X.degOverCv hc) (X.causes S c) R v :=
            sum_le_sum (fun R hR => degOver_choose_le (X.degOver_N_le_four S hS hj4 hc hR v))
        _ = 2 * ∑ R ∈ X.Rj S j c, degOverN (X.degOverCv hc) (X.causes S c) R v :=
            (mul_sum _ _ _).symm
        _ ≤ 2 * (k ^ 2 + k) := Nat.mul_le_mul_left 2 (X.degOver_sum_N_le S hS hc hg hG hh v)
    have hreal : ((∑ R ∈ X.Rj S j c,
        (degOverN (X.degOverCv hc) (X.causes S c) R v).choose 2 : ℕ) : ℝ) ≤
        ((2 * (k ^ 2 + k) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hreal
    have hkk := mul_le_mul_of_nonneg_left hk1 (by linarith : (0 : ℝ) ≤ k)
    nlinarith
  have hμ : ∑ v : X.Coord, (∑ R ∈ X.Rj S j c,
      ((degOverN (X.degOverCv hc) (X.causes S c) R v).choose 2 : ℝ)) *
        ((X.coordP S ℓ v : ℝ≥0) : ℝ) ≤ X.err ℓ j / 2 := by
    have hA : ∀ v : X.Coord, (∑ R ∈ X.Rj S j c,
        ((degOverN (X.degOverCv hc) (X.causes S c) R v).choose 2 : ℝ)) *
          ((X.coordP S ℓ v : ℝ≥0) : ℝ) ≤
        (∑ R ∈ X.Rj S j c,
          ((degOverN (X.degOverCv hc) (X.causes S c) R v).choose 2 : ℝ)) * X.pSel ℓ := by
      rintro ⟨x, b⟩
      cases b
      · have h0 : ∑ R ∈ X.Rj S j c,
            ((degOverN (X.degOverCv hc) (X.causes S c) R (x, false)).choose 2 : ℝ) = 0 :=
          sum_eq_zero (fun R hR => by
            have h1 := X.degOver_N_coin_le_one S hS hc hR x
            rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero])
        rw [h0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (X.degOver_coordP_sel S ℓ hp0 x)
          (sum_nonneg (fun R _ => Nat.cast_nonneg _))
    have hB : ∑ v : X.Coord, ∑ R ∈ X.Rj S j c,
        ((degOverN (X.degOverCv hc) (X.causes S c) R v).choose 2 : ℝ) ≤
        (X.d S j c : ℝ) * (2 * (((j - 1 : ℕ) : ℝ) * ((j - 1 : ℕ) : ℝ) * (k : ℝ))) := by
      have hnat : ∑ v : X.Coord, ∑ R ∈ X.Rj S j c,
          (degOverN (X.degOverCv hc) (X.causes S c) R v).choose 2 ≤
          X.d S j c * (2 * ((j - 1) * (j - 1) * k)) := by
        rw [sum_comm]
        calc ∑ R ∈ X.Rj S j c, ∑ v : X.Coord,
              (degOverN (X.degOverCv hc) (X.causes S c) R v).choose 2
            ≤ ∑ _R ∈ X.Rj S j c, 2 * ((j - 1) * (j - 1) * k) :=
              sum_le_sum (fun R hR =>
                (degOver_sum_choose_le (X.degOverCv hc) (X.causes S c) R).trans
                  (X.degOver_card_mono_le S hS hK3 hK4 hc hR))
          _ = X.d S j c * (2 * ((j - 1) * (j - 1) * k)) := by rw [sum_const, smul_eq_mul, d]
      exact_mod_cast hnat
    have hjm3 : ((j - 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show j - 1 ≤ 3 by omega)
    calc ∑ v : X.Coord, (∑ R ∈ X.Rj S j c,
          ((degOverN (X.degOverCv hc) (X.causes S c) R v).choose 2 : ℝ)) *
            ((X.coordP S ℓ v : ℝ≥0) : ℝ)
        ≤ ∑ v : X.Coord, (∑ R ∈ X.Rj S j c,
            ((degOverN (X.degOverCv hc) (X.causes S c) R v).choose 2 : ℝ)) * X.pSel ℓ :=
          sum_le_sum (fun v _ => hA v)
      _ = X.pSel ℓ * ∑ v : X.Coord, ∑ R ∈ X.Rj S j c,
            ((degOverN (X.degOverCv hc) (X.causes S c) R v).choose 2 : ℝ) := by
          rw [← sum_mul, mul_comm]
      _ ≤ X.pSel ℓ *
            ((X.d S j c : ℝ) * (2 * (((j - 1 : ℕ) : ℝ) * ((j - 1 : ℕ) : ℝ) * (k : ℝ)))) :=
          mul_le_mul_of_nonneg_left hB hp0
      _ ≤ X.err ℓ j / 2 := by
          rw [herr]
          exact degOver_arith_deg (by linarith) hε hom hl hP0 (Nat.cast_nonneg _) hjm3
            (Nat.cast_nonneg _) (X.degOver_d_le S hJ3 hlam hc hj2 hj4) hNC.n12a
  have hmain := degOver_deg_tail (X.degOverCv hc) (X.Rj S j c) (X.causes S c) (X.coordP S ℓ)
    (fun _ => min_le_left _ _) (4 * (k : ℝ) ^ 2) (X.err ℓ j / 2) (X.err ℓ j / 2)
    (by nlinarith) ha hμ (by linarith) le_rfl
  have hmono : (X.law S ℓ).probability (fun o => X.err ℓ j < (X.Deg S o j c : ℝ)) ≤
      (independentBits (X.coordP S ℓ) (fun _ => min_le_left _ _)).probability
        (fun o => X.err ℓ j / 2 + X.err ℓ j / 2 ≤
          (degOverDeg (X.degOverCv hc) (X.Rj S j c) (X.causes S c) o : ℝ)) :=
    (X.law S ℓ).probability_mono (fun o (ho : X.err ℓ j < (X.Deg S o j c : ℝ)) => by
      rw [← X.degOver_Deg_eq S hS o hc]
      linarith)
  refine le_trans (NNReal.coe_le_coe.mpr hmono) (hmain.trans (Real.exp_le_exp.mpr ?_))
  exact degOver_arith_exp hk1 (by linarith) herr48

/-- The tail of `Over` (STT_PROOF §6.7, second part). -/
theorem degOver_over_bound {k a : ℕ} (hS : X.Struct S) (hlam : 1 ≤ X.lam) (hom : 0 < X.om)
    (hJ3 : X.J3 S) (hNC : NumCond k (eps ℓ) X.om X.lam (sPar a ℓ))
    {j : ℕ} {c : V} (hc : c ∈ X.listed) (hg : ∀ c', X.gW S j c c' ≤ k)
    (hG : ∀ f ∈ X.U, X.GW S j c f ≤ k) (hh : ∀ s, s ≠ c → X.hW S j c s ≤ k ^ 2)
    (hj2 : 2 ≤ j) (hj4 : j ≤ 4) :
    (((X.law S ℓ).probability (fun o => X.err ℓ j < (X.Over S o j c : ℝ)) : ℝ≥0) : ℝ) ≤
      (1 + (X.nE : ℝ)) * Real.exp (-sPar a ℓ) := by
  have hε := hNC.eps_pos
  have hl : (1 : ℝ) ≤ X.lam := hNC.lam_ge
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hNC.k_ge
  have hs7 := hNC.s_ge
  have hP1 : (X.lam : ℝ) ≤ (X.lam : ℝ) ^ (j - 1) := by
    have h := pow_le_pow_right₀ hl (show 1 ≤ j - 1 by omega)
    rwa [pow_one] at h
  have hP0 : (0 : ℝ) < (X.lam : ℝ) ^ (j - 1) := by linarith
  have hκ0 : 0 ≤ X.kap ℓ := mul_nonneg hε.le hom.le
  have herr : X.err ℓ j = delta * eps ℓ * X.om * (X.lam : ℝ) ^ (j - 1) := rfl
  have hσ : ∀ R ∈ X.Rj S j c,
      ∑ e ∈ X.causes S c R, ((X.coordP S ℓ (X.degOverCv hc e) : ℝ≥0) : ℝ) ≤
        3 * (2 * X.kap ℓ + eps ℓ) :=
    fun R hR => X.degOver_sigma_le S ℓ hS hJ3 hlam hε.le hom.le hj4 hc hR
  have hσ0 : 0 ≤ 3 * (2 * X.kap ℓ + eps ℓ) := by linarith
  have hd := X.degOver_d_le S hJ3 hlam hc hj2 hj4
  have hμ0 : ∑ R ∈ X.Rj S j c,
      (∑ e ∈ X.causes S c R, ((X.coordP S ℓ (X.degOverCv hc e) : ℝ≥0) : ℝ)) ^ 2 / 2 ≤
      9 / 2 * (2 * X.kap ℓ + eps ℓ) ^ 2 * (X.om * (X.lam : ℝ) ^ (j - 1)) := by
    have hterm : ∀ R ∈ X.Rj S j c,
        (∑ e ∈ X.causes S c R, ((X.coordP S ℓ (X.degOverCv hc e) : ℝ≥0) : ℝ)) ^ 2 / 2 ≤
        (3 * (2 * X.kap ℓ + eps ℓ)) ^ 2 / 2 := by
      intro R hR
      have h0 : 0 ≤ ∑ e ∈ X.causes S c R, ((X.coordP S ℓ (X.degOverCv hc e) : ℝ≥0) : ℝ) :=
        sum_nonneg (fun e _ => NNReal.coe_nonneg _)
      have h1 := pow_le_pow_left₀ h0 (hσ R hR) 2
      linarith
    have hsum := sum_le_card_nsmul _ _ _ hterm
    rw [nsmul_eq_mul] at hsum
    have hdle : ((X.Rj S j c).card : ℝ) ≤ X.om * (X.lam : ℝ) ^ (j - 1) := by
      have hjm1 : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j - 1 by omega)
      have hd0 : (0 : ℝ) ≤ ((X.Rj S j c).card : ℝ) := Nat.cast_nonneg _
      have hd' : ((j - 1 : ℕ) : ℝ) * ((X.Rj S j c).card : ℝ) ≤
          X.om * (X.lam : ℝ) ^ (j - 1) := hd
      have h5 := mul_nonneg (sub_nonneg.mpr hjm1) hd0
      linarith
    have hc0 : 0 ≤ (3 * (2 * X.kap ℓ + eps ℓ)) ^ 2 / 2 := by positivity
    have h2 := mul_le_mul_of_nonneg_right hdle hc0
    calc ∑ R ∈ X.Rj S j c,
          (∑ e ∈ X.causes S c R, ((X.coordP S ℓ (X.degOverCv hc e) : ℝ≥0) : ℝ)) ^ 2 / 2
        ≤ ((X.Rj S j c).card : ℝ) * ((3 * (2 * X.kap ℓ + eps ℓ)) ^ 2 / 2) := hsum
      _ ≤ X.om * (X.lam : ℝ) ^ (j - 1) * ((3 * (2 * X.kap ℓ + eps ℓ)) ^ 2 / 2) := h2
      _ = 9 / 2 * (2 * X.kap ℓ + eps ℓ) ^ 2 * (X.om * (X.lam : ℝ) ^ (j - 1)) := by ring
  have hmain := degOver_over_tail (X.degOverCv hc) (X.Rj S j c) (X.causes S c) (X.coordP S ℓ)
    (fun _ => min_le_left _ _) 4 (k ^ 2 + k) (3 * (2 * X.kap ℓ + eps ℓ))
    (9 / 2 * (2 * X.kap ℓ + eps ℓ) ^ 2 * (X.om * (X.lam : ℝ) ^ (j - 1))) (sPar a ℓ)
    (fun R hR v => X.degOver_N_le_four S hS hj4 hc hR v)
    (fun v => X.degOver_sum_N_le S hS hc hg hG hh v) hσ hσ0 hμ0 (by linarith)
  have hbound : (((k ^ 2 + k) * 4 : ℕ) : ℝ) * 2 *
      (max (Real.exp 2 *
          (9 / 2 * (2 * X.kap ℓ + eps ℓ) ^ 2 * (X.om * (X.lam : ℝ) ^ (j - 1)))) (sPar a ℓ) *
        max (Real.exp 2 * (((k ^ 2 + k : ℕ) : ℝ) * (3 * (2 * X.kap ℓ + eps ℓ))))
          (sPar a ℓ)) ≤ X.err ℓ j := by
    have e1 : (((k ^ 2 + k) * 4 : ℕ) : ℝ) = ((k : ℝ) ^ 2 + k) * 4 := by push_cast; ring
    have e2 : ((k ^ 2 + k : ℕ) : ℝ) = (k : ℝ) ^ 2 + k := by push_cast; ring
    rw [e1, e2, herr]
    exact degOver_arith_over hk1 hε hom (by linarith) hP1 hP0 hNC.n13a hNC.n13b hNC.n13c
  have hmono : (X.law S ℓ).probability (fun o => X.err ℓ j < (X.Over S o j c : ℝ)) ≤
      (independentBits (X.coordP S ℓ) (fun _ => min_le_left _ _)).probability
        (fun o => (((k ^ 2 + k) * 4 : ℕ) : ℝ) * 2 *
          (max (Real.exp 2 *
              (9 / 2 * (2 * X.kap ℓ + eps ℓ) ^ 2 * (X.om * (X.lam : ℝ) ^ (j - 1))))
              (sPar a ℓ) *
            max (Real.exp 2 * (((k ^ 2 + k : ℕ) : ℝ) * (3 * (2 * X.kap ℓ + eps ℓ))))
              (sPar a ℓ)) <
          (degOverOver (X.degOverCv hc) (X.Rj S j c) (X.causes S c) o : ℝ)) :=
    (X.law S ℓ).probability_mono (fun o (ho : X.err ℓ j < (X.Over S o j c : ℝ)) => by
      rw [← X.degOver_Over_eq S hS o hc]
      exact lt_of_le_of_lt hbound ho)
  exact le_trans (NNReal.coe_le_coe.mpr hmono) hmain

end State

end STT

open STT

/-- Module R4d: the tails of `Deg` and `Over`.  The threshold is `ℓ₀ = 0`; the proof uses the
round conditions only through the conditions (n12), (n13) and the basic facts of `NumCond`. -/
theorem degOver_of :
    STT.LocalBounds → STT.Numerics → STT.DestroyInequality → STT.DegOver := by
  intro hLB hNum hDI k a
  refine ⟨0, ?_⟩
  intro V K _ _ S ℓ X _ hctx c hc j hj2 hj4
  obtain ⟨hk, ha, htrim, hst, -, hrc⟩ := hctx
  have hNC := hNum k a ℓ X.lam X.om hk ha hrc
  obtain ⟨-, -, hK3, hK4⟩ := hLB k a V K S ℓ htrim X hst
  obtain ⟨-, -, -, hg, hG, -, hh⟩ := hDI k a V K S ℓ htrim X hst c hc j hj2 hj4
  obtain ⟨hS, hlam, hom, -, -, hJ3⟩ := hst
  exact ⟨X.degOver_deg_bound S ℓ hS hlam hom hJ3 hNC hK3 hK4 hc hg hG hh hj2 hj4,
    X.degOver_over_bound S ℓ hS hlam hom hJ3 hNC hc hg hG hh hj2 hj4⟩

end Erdos1194Log
