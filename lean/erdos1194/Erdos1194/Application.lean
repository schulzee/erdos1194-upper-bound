import Erdos1194.Asymptotics
import Erdos1194.ProbBasics
import Erdos1194.H0Structure

/-!
# Erdős 1194, upper side: Lemma APP (package C6; complete proof, no `sorry`)

The thinned system `(Ω′, H′)` is a star system that satisfies the hypotheses (Q0)–(Q4) of the Star
Transversal Theorem with `k = 7·10⁷`, `a = 61` and the list size `ℓ = ⌊D₀/4⌋`, `D₀ = N^(1/60)`.
There is no trimming: `cand := Ω′`, `conf := H′`.

* `appSystem`: the star system.
* `app_deg2_le`, `app_deg3_le`, `app_deg4_le`, `app_codeg_le`, `app_classDeg_le`,
  `app_commonDeg_le`: the degree-type numbers of `appSystem` from the items of Lemma 4.
  They hold for every `ThinParams` and need no threshold.
* `app_real_deg2`, `app_real_deg3`, `app_real_deg4`: the three real inequalities of (Q1).
* `application`: the frozen target, with `C₁ := 10¹²/α` and
  `N* := max(N₁, ⌈M^60⌉)`, `M := 2·5^61 + 5ℓ₀ + 10¹¹/α` (`N₁` from `stageNumerics`).
-/

namespace Erdos1194Log

open Finset

/- ## 1. The star system -/

/-- Membership in `H′`. -/
theorem app_mem_H' {D : StageData} {Ω' R : Finset (ℤ × ℤ)} :
    R ∈ D.H' Ω' ↔ R ∈ D.H0 ∧ R ⊆ Ω' := by
  unfold StageData.H'
  exact mem_filter

/-- The star system of the application: the kept candidates `Ω′` with the conflicts `H′`. -/
def appSystem (D : StageData) (Ω' : Finset (ℤ × ℤ)) : StarSystem (ℤ × ℤ) ℤ where
  cl := Prod.fst
  cand := Ω'
  classes := D.I
  conf := D.H' Ω'
  conf_sub := fun _ hS => (app_mem_H'.1 hS).2
  conf_card := fun S hS =>
    ⟨(h0Structure D S (app_mem_H'.1 hS).1).1, (h0Structure D S (app_mem_H'.1 hS).1).2.1⟩
  conf_inj := fun S hS c hc c' hc' h => (h0Structure D S (app_mem_H'.1 hS).1).2.2 c hc c' hc' h

/-- A conflict of `appSystem` has 2, 3 or 4 members. -/
theorem app_card_mem {D : StageData} {Ω' R : Finset (ℤ × ℤ)} (hR : R ∈ (appSystem D Ω').conf) :
    R.card = 2 ∨ R.card = 3 ∨ R.card = 4 := by
  have h := (appSystem D Ω').conf_card R hR
  omega

/-- A set with two elements that contains `c` is `{c, c'}` with `c' ≠ c`. -/
theorem app_pair_eq {V : Type} [DecidableEq V] {R : Finset V} {c : V} (hc : c ∈ R)
    (h2 : R.card = 2) : ∃ c', c' ∈ R ∧ c' ≠ c ∧ R = {c, c'} := by
  have h1 : (R.erase c).card = 1 := by rw [card_erase_of_mem hc, h2]
  obtain ⟨c', hc'⟩ := card_eq_one.1 h1
  have hm : c' ∈ R.erase c := by rw [hc']; exact mem_singleton_self _
  refine ⟨c', mem_of_mem_erase hm, ne_of_mem_erase hm, ?_⟩
  calc R = insert c (R.erase c) := (insert_erase hc).symm
    _ = {c, c'} := by rw [hc']

/- ## 2. The degree-type numbers of the star system -/

section Degrees

variable {D : StageData} {T : ThinParams} {Ω' : Finset (ℤ × ℤ)}

/-- (Q1), `j = 2`: the pairs of `H′` through `c` inject into the kept partners of `c`. -/
theorem app_deg2_le (h : D.ThinPartners T Ω') {c : ℤ × ℤ} (hc : c ∈ D.Cand) :
    ((appSystem D Ω').deg 2 c : ℝ) ≤
      Real.exp 2 * (4 * D.n * D.Phi0.card) * (D.D0 T.θ / D.W) + 40 * Real.log D.N := by
  refine le_trans (Nat.cast_le.2 ?_) (h c hc)
  unfold StarSystem.deg
  refine le_trans (card_le_card ?_)
    (card_image_le (f := fun c' : ℤ × ℤ => ({c, c'} : Finset (ℤ × ℤ))))
  intro R hR
  rw [mem_filter] at hR
  obtain ⟨hR', hcR, h2⟩ := hR
  obtain ⟨hR0, hRs⟩ := app_mem_H'.1 hR'
  obtain ⟨c', hc', -, rfl⟩ := app_pair_eq hcR h2
  exact mem_image.2 ⟨c', mem_filter.2 ⟨hRs hc', hR0⟩, rfl⟩

/-- (Q1), `j = 3`. -/
theorem app_deg3_le (h : D.ThinTriples1 T Ω') {c : ℤ × ℤ} (hc : c ∈ D.Cand) :
    (appSystem D Ω').deg 3 c ≤ T.k₂ := by
  unfold StarSystem.deg
  refine le_trans (card_le_card ?_) (h c hc)
  intro R hR
  rw [mem_filter] at hR ⊢
  exact hR

/-- (Q1), `j = 4`. -/
theorem app_deg4_le (h : D.ThinQuads1 T Ω') {c : ℤ × ℤ} (hc : c ∈ D.Cand) :
    ((appSystem D Ω').deg 4 c : ℝ) ≤
      T.cg * (Real.exp 2 * 8 * (D.n : ℝ) ^ 3 * D.D0 T.θ ^ 3 / D.W + 40 * Real.log D.N) := by
  refine le_trans (Nat.cast_le.2 ?_) (h c hc)
  unfold StarSystem.deg
  refine card_le_card ?_
  intro R hR
  rw [mem_filter] at hR ⊢
  exact hR

/-- (Q2): a set of at least two kept candidates lies in at most `1 + k₁ + k₂` conflicts
(one pair, `k₁` triples, `k₂` quadruples through two of its members). -/
theorem app_codeg_le (hsub : Ω' ⊆ D.Cand) (h3 : D.ThinTriples2 T Ω') (h4 : D.ThinQuads2 T Ω')
    {X : Finset (ℤ × ℤ)} (hX : X ⊆ Ω') (hX2 : 2 ≤ X.card) :
    (appSystem D Ω').codeg X ≤ 1 + T.k₁ + T.k₂ := by
  obtain ⟨c, hc, c', hc', hne⟩ := Finset.one_lt_card.1 (by omega : 1 < X.card)
  have hcC := hsub (hX hc)
  have hc'C := hsub (hX hc')
  unfold StarSystem.codeg
  refine le_trans (card_le_card (t := ({({c, c'} : Finset (ℤ × ℤ))} ∪
      (D.H' Ω').filter (fun R => c ∈ R ∧ c' ∈ R ∧ R.card = 3)) ∪
      (D.H' Ω').filter (fun R => c ∈ R ∧ c' ∈ R ∧ R.card = 4)) ?_) ?_
  · intro R hR
    rw [mem_filter] at hR
    obtain ⟨hR', hXR⟩ := hR
    have hcR := hXR hc
    have hc'R := hXR hc'
    rcases app_card_mem hR' with h | h | h
    · refine mem_union_left _ (mem_union_left _ (mem_singleton.2 ?_))
      obtain ⟨c'', -, -, rfl⟩ := app_pair_eq hcR h
      rw [mem_insert, mem_singleton] at hc'R
      rcases hc'R with e | e
      · exact absurd e.symm hne
      · rw [e]
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hR', hcR, hc'R, h⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨hR', hcR, hc'R, h⟩)
  · refine le_trans (card_union_le _ _)
      (add_le_add (le_trans (card_union_le _ _) (add_le_add ?_ ?_)) ?_)
    · rw [card_singleton]
    · exact h3 c hcC c' hc'C hne
    · exact h4 c hcC c' hc'C hne

/-- (Q3): the conflicts through a kept candidate `c` that meet the class `f` in another
candidate: at most `k₁` pairs, `k₂` triples, `kh` quadruples. -/
theorem app_classDeg_le (hsub : Ω' ⊆ D.Cand) (h2 : D.ThinPartnersInClass T Ω')
    (h3 : D.ThinTriples1 T Ω') (h4 : D.ThinQuadsClass T Ω') {c : ℤ × ℤ} (hc : c ∈ Ω') (f : ℤ) :
    (appSystem D Ω').classDeg c f ≤ T.k₁ + T.k₂ + T.kh := by
  unfold StarSystem.classDeg
  refine le_trans (card_le_card (t :=
      ((Ω'.filter (fun c' => c'.1 = f ∧ ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0)).image
        (fun c' : ℤ × ℤ => ({c, c'} : Finset (ℤ × ℤ))) ∪
      (D.H' Ω').filter (fun R => c ∈ R ∧ R.card = 3)) ∪
      (D.H' Ω').filter (fun R => c ∈ R ∧ R.card = 4 ∧ ∃ c' ∈ R, c' ≠ c ∧ c'.1 = f)) ?_) ?_
  · intro R hR
    rw [mem_filter] at hR
    obtain ⟨hR', hcR, c', hc'R, hc'ne, hc'f⟩ := hR
    rcases app_card_mem hR' with h | h | h
    · refine mem_union_left _ (mem_union_left _ (mem_image.2 ?_))
      obtain ⟨hR0, hRs⟩ := app_mem_H'.1 hR'
      obtain ⟨c'', hc''R, -, rfl⟩ := app_pair_eq hcR h
      have e : c' = c'' := by
        rw [mem_insert, mem_singleton] at hc'R
        exact hc'R.resolve_left hc'ne
      subst e
      exact ⟨c', mem_filter.2 ⟨hRs hc''R, hc'f, hR0⟩, rfl⟩
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hR', hcR, h⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨hR', hcR, h, c', hc'R, hc'ne, hc'f⟩)
  · refine le_trans (card_union_le _ _)
      (add_le_add (le_trans (card_union_le _ _) (add_le_add ?_ ?_)) ?_)
    · exact le_trans card_image_le (h2 c (hsub hc) f)
    · exact h3 c (hsub hc)
    · exact h4 c hc f

/-- (Q4): item (i) of Lemma 4⁺, word for word. -/
theorem app_commonDeg_le (h : D.ThinCommonDeg T Ω') {c₁ c₂ : ℤ × ℤ} (h1 : c₁ ∈ Ω')
    (h2 : c₂ ∈ Ω') (hne : c₁ ≠ c₂) : (appSystem D Ω').commonDeg c₁ c₂ ≤ T.ki := by
  unfold StarSystem.commonDeg
  refine le_trans (card_le_card ?_) (h c₁ h1 c₂ h2 hne)
  intro x hx
  rw [mem_filter] at hx ⊢
  exact hx

end Degrees

/- ## 3. Real inequalities -/

/-- `e² ≤ 8`. -/
theorem app_exp_two_le : Real.exp 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h0 := Real.exp_pos 1
  rw [e]
  nlinarith

/-- `y / C₁ ≤ y·α/10¹²` if `C₁·α ≥ 10¹²`. -/
theorem app_div_le {α C₁ y : ℝ} (hα : 0 < α) (hC : 1000000000000 ≤ C₁ * α) (hy : 0 ≤ y) :
    y / C₁ ≤ y * α / 1000000000000 := by
  have hC₁ : 0 < C₁ := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  rw [div_le_iff₀ hC₁]
  have := mul_le_mul_of_nonneg_left hC hy
  nlinarith

/-- (Q1), `j = 2`, in real numbers.  `x = D₀`, `l = ℓ`, `L = log N`, `q = N³/W`. -/
theorem app_real_deg2 {α C₁ Nr W n Φ x L l logl d : ℝ} (hα : 0 < α)
    (hC : 1000000000000 ≤ C₁ * α) (hW : 0 < W) (hN : 0 ≤ Nr) (hn0 : 0 ≤ n) (hn : n ≤ 2 * Nr)
    (hΦ0 : 0 ≤ Φ) (hΦ : Φ ≤ 41 / 10 * Nr ^ 2) (hη : Nr ^ 3 / W ≤ 51 / 50 * L / C₁) (hL : 1 ≤ L)
    (hx0 : 0 < x) (hx : 100000000000 ≤ α * x) (hl : x / 5 ≤ l) (hlog : L / 120 ≤ logl)
    (hd : d ≤ Real.exp 2 * (4 * n * Φ) * (x / W) + 40 * L) : d ≤ α * l * logl := by
  have hL0 : 0 < L := by linarith
  have h1 : n * Φ ≤ 2 * Nr * (41 / 10 * Nr ^ 2) := mul_le_mul hn hΦ hΦ0 (by positivity)
  have h2 : Real.exp 2 * (4 * n * Φ) ≤ 8 * (4 * (2 * Nr * (41 / 10 * Nr ^ 2))) :=
    mul_le_mul app_exp_two_le (by linarith) (by positivity) (by norm_num)
  have h3 : Real.exp 2 * (4 * n * Φ) * (x / W) ≤
      8 * (4 * (2 * Nr * (41 / 10 * Nr ^ 2))) * (x / W) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have h4 : 8 * (4 * (2 * Nr * (41 / 10 * Nr ^ 2))) * (x / W) = 1312 / 5 * (x * (Nr ^ 3 / W)) := by
    ring
  have h5 : x * (Nr ^ 3 / W) ≤ x * (51 / 50 * L / C₁) := mul_le_mul_of_nonneg_left hη hx0.le
  have h6 : x * (51 / 50 * L / C₁) = 51 / 50 * (x * L / C₁) := by ring
  have h7 : x * L / C₁ ≤ x * L * α / 1000000000000 := app_div_le hα hC (by positivity)
  have h8 : α * (x / 5) * (L / 120) ≤ α * l * logl :=
    mul_le_mul (mul_le_mul_of_nonneg_left hl hα.le) hlog (by positivity)
      (mul_nonneg hα.le (le_trans (by positivity) hl))
  have h9 : 100000000000 * L ≤ α * x * L := mul_le_mul_of_nonneg_right hx hL0.le
  have hv : 0 ≤ x * L * α := by positivity
  have e1 : α * (x / 5) * (L / 120) = x * L * α / 600 := by ring
  have e2 : α * x * L = x * L * α := by ring
  rw [h4] at h3
  rw [h6] at h5
  rw [e1] at h8
  rw [e2] at h9
  linarith

/-- (Q1), `j = 3`, in real numbers: a constant is at most `α·ℓ²·log ℓ`. -/
theorem app_real_deg3 {α x L l logl : ℝ} (hα : 0 < α) (hL : 1 ≤ L)
    (hx : 100000000000 ≤ α * x) (hl : x / 5 ≤ l) (hl1 : 1 ≤ l) (hlog : L / 120 ≤ logl) :
    (20000 : ℝ) ≤ α * l ^ 2 * logl := by
  have h0 : α * (x / 5) ≤ α * l := mul_le_mul_of_nonneg_left hl hα.le
  have h1 : 20000000000 ≤ α * l := by linarith
  have h2 : α * l ≤ α * l ^ 2 := by
    have := mul_nonneg (mul_nonneg hα.le (by linarith : (0 : ℝ) ≤ l)) (by linarith : 0 ≤ l - 1)
    nlinarith
  have h3 : (1 / 120 : ℝ) ≤ logl := by linarith
  calc (20000 : ℝ) ≤ 20000000000 * (1 / 120) := by norm_num
    _ ≤ α * l ^ 2 * logl := mul_le_mul (by linarith) h3 (by norm_num) (by linarith)

/-- (Q1), `j = 4`, in real numbers. -/
theorem app_real_deg4 {α C₁ Nr W n x L l logl d : ℝ} (hα : 0 < α)
    (hC : 1000000000000 ≤ C₁ * α) (hW : 0 < W) (hn0 : 0 ≤ n) (hn : n ≤ 2 * Nr)
    (hη : Nr ^ 3 / W ≤ 51 / 50 * L / C₁) (hL : 1 ≤ L)
    (hx1 : 1 ≤ x) (hx : 100000000000 ≤ α * x) (hl : x / 5 ≤ l) (hlog : L / 120 ≤ logl)
    (hd : d ≤ 60000 * (Real.exp 2 * 8 * n ^ 3 * x ^ 3 / W + 40 * L)) : d ≤ α * l ^ 3 * logl := by
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have h1 : n ^ 3 ≤ (2 * Nr) ^ 3 := pow_le_pow_left₀ hn0 hn 3
  have h2 : Real.exp 2 * 8 * n ^ 3 ≤ 8 * 8 * (2 * Nr) ^ 3 :=
    mul_le_mul (by linarith [app_exp_two_le]) h1 (by positivity) (by norm_num)
  have h3 : Real.exp 2 * 8 * n ^ 3 * (x ^ 3 / W) ≤ 8 * 8 * (2 * Nr) ^ 3 * (x ^ 3 / W) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have e3 : Real.exp 2 * 8 * n ^ 3 * x ^ 3 / W = Real.exp 2 * 8 * n ^ 3 * (x ^ 3 / W) := by ring
  have h4 : 8 * 8 * (2 * Nr) ^ 3 * (x ^ 3 / W) = 512 * (x ^ 3 * (Nr ^ 3 / W)) := by ring
  have h5 : x ^ 3 * (Nr ^ 3 / W) ≤ x ^ 3 * (51 / 50 * L / C₁) :=
    mul_le_mul_of_nonneg_left hη (by positivity)
  have h6 : x ^ 3 * (51 / 50 * L / C₁) = 51 / 50 * (x ^ 3 * L / C₁) := by ring
  have h7 : x ^ 3 * L / C₁ ≤ x ^ 3 * L * α / 1000000000000 := app_div_le hα hC (by positivity)
  have hp : (x / 5) ^ 3 ≤ l ^ 3 := pow_le_pow_left₀ (by positivity) hl 3
  have h8 : α * (x / 5) ^ 3 * (L / 120) ≤ α * l ^ 3 * logl :=
    mul_le_mul (mul_le_mul_of_nonneg_left hp hα.le) hlog (by positivity)
      (mul_nonneg hα.le (le_trans (by positivity) hp))
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
  have h9 : 100000000000 * L ≤ x ^ 3 * L * α := by
    have a1 : 100000000000 * 1 ≤ α * x * x ^ 2 :=
      mul_le_mul hx hx2 (by norm_num) (by positivity)
    have a2 : 100000000000 * 1 * L ≤ α * x * x ^ 2 * L := mul_le_mul_of_nonneg_right a1 hL0.le
    have e : α * x * x ^ 2 * L = x ^ 3 * L * α := by ring
    linarith
  have hv : 0 ≤ x ^ 3 * L * α := by positivity
  have e1 : α * (x / 5) ^ 3 * (L / 120) = x ^ 3 * L * α / 15000 := by ring
  rw [e3] at hd
  rw [h4] at h3
  rw [h6] at h5
  rw [e1] at h8
  linarith

/-- `D₀^60 = N` for `D₀ = N^(1/60)`. -/
theorem app_D0_pow (D : StageData) : D.D0 (1 / 60) ^ 60 = (D.N : ℝ) := by
  unfold StageData.D0
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

/-- `log ℓ ≥ log N / 120` if `ℓ ≥ D₀/5` and `D₀ = N^(1/60) ≥ 25`. -/
theorem app_log_ge (D : StageData) {l : ℝ} (hN : 1 ≤ D.N) (hx : 25 ≤ D.D0 (1 / 60))
    (hl : D.D0 (1 / 60) / 5 ≤ l) : Real.log D.N / 120 ≤ Real.log l := by
  have hNpos : (0 : ℝ) < (D.N : ℝ) := by exact_mod_cast hN
  have hlx : Real.log (D.D0 (1 / 60)) = 1 / 60 * Real.log D.N := by
    unfold StageData.D0
    exact Real.log_rpow hNpos _
  have hx5 : (0 : ℝ) < D.D0 (1 / 60) / 5 := by linarith
  have h1 : Real.log (D.D0 (1 / 60) / 5) ≤ Real.log l := Real.log_le_log hx5 hl
  have h2 : Real.log (D.D0 (1 / 60)) ≤ Real.log ((D.D0 (1 / 60) / 5) ^ 2) :=
    Real.log_le_log (by linarith) (by nlinarith)
  rw [Real.log_pow] at h2
  push_cast at h2
  linarith

/-- `M ≤ x` from `M^60 ≤ x^60`, `x ≥ 0`. -/
theorem app_le_of_pow {M x : ℝ} (hx0 : 0 ≤ x) (h : M ^ 60 ≤ x ^ 60) : M ≤ x := by
  by_contra hlt
  rw [not_le] at hlt
  exact absurd h (not_le.2 (pow_lt_pow_left₀ hlt hx0 (by norm_num)))

/-- (Q0) in real numbers: `2N ≤ ℓ^61` if `x^60 = N`, `x ≥ 2·5^61`, `ℓ ≥ x/5`. -/
theorem app_pow61 {x l Nr : ℝ} (h60 : x ^ 60 = Nr) (hNr : 0 ≤ Nr)
    (hx : 2 * 5 ^ 61 ≤ x) (hl : x / 5 ≤ l) : 2 * Nr ≤ l ^ 61 := by
  have hp : (x / 5) ^ 61 ≤ l ^ 61 := pow_le_pow_left₀ (by positivity) hl 61
  have e : (x / 5) ^ 61 = Nr / 5 ^ 60 * (x / 5) := by
    rw [pow_succ, div_pow, h60]
  have h2 : (2 : ℝ) * 5 ^ 60 ≤ x / 5 := by
    rw [le_div_iff₀ (by norm_num)]
    calc (2 : ℝ) * 5 ^ 60 * 5 = 2 * 5 ^ 61 := by norm_num
      _ ≤ x := hx
  have h3 : Nr / 5 ^ 60 * (2 * 5 ^ 60) ≤ Nr / 5 ^ 60 * (x / 5) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e2 : Nr / 5 ^ 60 * (2 * 5 ^ 60) = 2 * Nr := by field_simp
  rw [e] at hp
  rw [e2] at h3
  exact le_trans h3 hp

/- ## 4. Lemma APP -/

/-- Lemma APP (STT_PROOF §10.4; no trimming).  The constants: `C₁ = 10¹²/α`;
`N* = max(N₁, ⌈M^60⌉)` with `M = 2·5^61 + 5ℓ₀ + 10¹¹/α` and `N₁` the threshold of
`stageNumerics` for `C₁`.  The star system is `appSystem D Ω'`, the list size `⌊D₀/4⌋`. -/
theorem application : Application paperThin (6 / 5) paperK paperA := by
  intro α ℓ₀ hα
  have hCpos : (0 : ℝ) < 1000000000000 / α := by positivity
  obtain ⟨N₁, hN₁⟩ := stageNumerics (1000000000000 / α) (6 / 5) (1 / 60) hCpos
    (by norm_num) (by norm_num)
  refine ⟨1000000000000 / α, hCpos,
    max N₁ ⌈(2 * 5 ^ 61 + 5 * (ℓ₀ : ℝ) + 100000000000 / α) ^ 60⌉₊, fun D hD _ Ω' hsub hG => ?_⟩
  obtain ⟨hN3, hL1, hW99, hη, hΦ, hn, -, -⟩ := hN₁ D (hD.mono (le_max_left _ _))
  have hθ : paperThin.θ = 1 / 60 := rfl
  -- the threshold: `M ≤ D₀`
  have hq0 : (0 : ℝ) < 100000000000 / α := by positivity
  have hℓ₀0 : (0 : ℝ) ≤ (ℓ₀ : ℝ) := Nat.cast_nonneg _
  have hx0 : 0 ≤ D.D0 (1 / 60) := by
    unfold StageData.D0
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hxM : 2 * 5 ^ 61 + 5 * (ℓ₀ : ℝ) + 100000000000 / α ≤ D.D0 (1 / 60) := by
    have h2 : (⌈(2 * 5 ^ 61 + 5 * (ℓ₀ : ℝ) + 100000000000 / α) ^ 60⌉₊ : ℝ) ≤ (D.N : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hD.hN
    refine app_le_of_pow hx0 ?_
    rw [app_D0_pow]
    exact le_trans (Nat.le_ceil _) h2
  have h561 : (25 : ℝ) ≤ 2 * 5 ^ 61 := by norm_num
  have hx25 : 25 ≤ D.D0 (1 / 60) := by linarith
  have hxα : 100000000000 ≤ α * D.D0 (1 / 60) := by
    have h1 : 100000000000 / α ≤ D.D0 (1 / 60) := by linarith
    rw [div_le_iff₀ hα] at h1
    linarith
  -- the list size
  have hfl : (⌊D.D0 (1 / 60) / 4⌋₊ : ℝ) ≤ D.D0 (1 / 60) / 4 := Nat.floor_le (by positivity)
  have hfu : D.D0 (1 / 60) / 5 ≤ (⌊D.D0 (1 / 60) / 4⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (D.D0 (1 / 60) / 4)
    linarith
  have hl1 : (1 : ℝ) ≤ (⌊D.D0 (1 / 60) / 4⌋₊ : ℝ) := by linarith
  have hlog := app_log_ge D (by omega) hx25 hfu
  -- the numerical facts of the stage
  have hNr : (0 : ℝ) ≤ (D.N : ℝ) := Nat.cast_nonneg _
  have hN3r : (3 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast hN3
  have hnr : (D.n : ℝ) ≤ 2 * (D.N : ℝ) := by exact_mod_cast hn
  have hΦ' : (D.Phi0.card : ℝ) ≤ 41 / 10 * (D.N : ℝ) ^ 2 :=
    le_trans hΦ (le_of_eq (by norm_num))
  have hCα : (1000000000000 : ℝ) ≤ 1000000000000 / α * α := by
    rw [div_mul_cancel₀ _ hα.ne']
  have hWpos : (0 : ℝ) < (D.W : ℝ) := by
    have h4 := asym_stage_P_ge D hN3 hD.hPlo
    have hP0 : (0 : ℝ) < (D.P : ℝ) := lt_of_lt_of_le (by positivity) h4
    have h99' : 99 / 100 * (D.P : ℝ) ≤ (D.W : ℝ) := le_trans (le_of_eq (by norm_num)) hW99
    linarith
  have hη' : (D.N : ℝ) ^ 3 / (D.W : ℝ) ≤ 51 / 50 * Real.log D.N / (1000000000000 / α) :=
    le_trans hη (le_of_eq (by norm_num))
  -- the star system
  refine ⟨appSystem D Ω', ⌊D.D0 (1 / 60) / 4⌋₊, rfl, subset_rfl, rfl,
    fun R hR hRs => app_mem_H'.2 ⟨hR, hRs⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `ℓ₀ ≤ ℓ`
    have h : (ℓ₀ : ℝ) ≤ (⌊D.D0 (1 / 60) / 4⌋₊ : ℝ) := by linarith
    exact Nat.cast_le.1 h
  · -- (Q0)
    have hcl : (appSystem D Ω').classes.card ≤ 2 * D.N := hn
    refine le_trans hcl ?_
    have h3 : 2 * (D.N : ℝ) ≤ (⌊D.D0 (1 / 60) / 4⌋₊ : ℝ) ^ 61 :=
      app_pow61 (app_D0_pow D) hNr (by linarith) hfu
    have h4 : ((2 * D.N : ℕ) : ℝ) ≤ ((⌊D.D0 (1 / 60) / 4⌋₊ ^ paperA : ℕ) : ℝ) := by
      have hA : paperA = 61 := rfl
      rw [hA]
      push_cast
      linarith
    exact Nat.cast_le.1 h4
  · -- (Q1), lists
    intro d hd
    have h := (hG.sizes d hd).1
    rw [hθ] at h
    have h' : (⌊D.D0 (1 / 60) / 4⌋₊ : ℝ) ≤ ((Ω'.filter (fun c => c.1 = d)).card : ℝ) := by
      linarith
    refine le_trans (Nat.cast_le.1 h') (card_le_card ?_)
    intro c hc
    unfold StarSystem.list
    rw [mem_filter] at hc ⊢
    exact hc
  · -- (Q1), degrees
    intro c hc j hj2 hj4
    have hcC : c ∈ D.Cand := hsub hc
    have hj : j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hj with rfl | rfl | rfl
    · have h := app_deg2_le hG.partners hcC
      rw [hθ] at h
      have key := app_real_deg2 hα hCα hWpos hNr (Nat.cast_nonneg _) hnr (Nat.cast_nonneg _) hΦ'
        hη' hL1 (by linarith) hxα hfu hlog h
      have e : (2 - 1 : ℕ) = 1 := rfl
      rw [e, pow_one]
      exact key
    · have h := app_deg3_le hG.triples1 hcC
      have h' : ((appSystem D Ω').deg 3 c : ℝ) ≤ 20000 := by
        have hk : paperThin.k₂ = 20000 := rfl
        rw [hk] at h
        exact_mod_cast h
      have e : (3 - 1 : ℕ) = 2 := rfl
      rw [e]
      exact le_trans h' (app_real_deg3 hα hL1 hxα hfu hl1 hlog)
    · have h := app_deg4_le hG.quads1 hcC
      have hk : paperThin.cg = 60000 := rfl
      rw [hθ, hk] at h
      have key := app_real_deg4 hα hCα hWpos (Nat.cast_nonneg _) hnr hη' hL1 (by linarith)
        hxα hfu hlog h
      have e : (4 - 1 : ℕ) = 3 := rfl
      rw [e]
      exact key
  · -- (Q2)
    intro X hX hX2
    refine le_trans (app_codeg_le hsub hG.triples2 hG.quads2 hX hX2) ?_
    show 1 + 100 + 20000 ≤ 70000000
    norm_num
  · -- (Q3)
    intro c hc f
    refine le_trans (app_classDeg_le hsub hG.partnersInClass hG.triples1 hG.quadsClass hc f) ?_
    show 100 + 20000 + 6000000 ≤ 70000000
    norm_num
  · -- (Q4)
    intro c₁ h1 c₂ h2 hne
    exact app_commonDeg_le hG.commonDeg h1 h2 hne

end Erdos1194Log
