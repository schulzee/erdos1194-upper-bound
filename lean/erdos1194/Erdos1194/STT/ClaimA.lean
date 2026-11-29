import Erdos1194.Bernstein
import Erdos1194.LemmaT
import Erdos1194.STT.Round
import Erdos1194.STT.Common

/-!
# Erdős 1194, upper side: Claim A of the round (module R1, STT_PROOF §6.1)

For a class `d ∈ U` the number of killed candidates of `L(d)` is at most `λ·(κ + γ·ε)`, except
with probability `3·(1 + |E|)²·e^{-s}`.

Plan of the file (all helpers have the prefix `claimA_`):

* (§1 and §2 are in `STT/Common.lean` since merge round 3.)
* §1 basic facts of a state: (3.1), `|P(c)| ≤ d₂(c)`, the cut of `coordP` is inactive;
* §2 the encoding of sets of `sel`-coordinates (`claimA_lift`) and of weighted sums
  (`claimA_wt`, `claimA_wsum`, `claimA_mean`);
* §3 the family `(c, R)`, `c ∈ L(d)`, `R ∈ 𝓡_j(c)`, with the sets `res R ∖ {c}`, and Lemma T for it;
* §4 the deterministic inequality `#killed ≤ Y₁ + Y₂`;
* §5 the numerical steps (n4), (n5), (n6);
* §6 the proof of `ClaimA`.
-/

namespace Erdos1194Log

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

namespace STT

variable {V K : Type} [DecidableEq V] [DecidableEq K]

/- ## 3. The family of Claim A and Lemma T -/

section Family

variable (S : StarSystem V K) (ℓ : ℕ) (X : State V K)

/-- The index set of the family: the pairs `(c, R)` with `c ∈ L(d)` and `R ∈ 𝓡_j(c)`. -/
def claimA_Fam (d : K) (j : ℕ) : Finset (V × Finset V) :=
  (X.L d).biUnion (fun c => (X.Rj S j c).image (fun R => (c, R)))

/-- The set of the member `(c, R)`: the `sel`-coordinates of `res R ∖ {c}`. -/
def claimA_F (q : V × Finset V) : Finset X.Coord := claimA_lift X (X.others S q.1 q.2)

theorem claimA_mem_Fam {d : K} {j : ℕ} {q : V × Finset V} :
    q ∈ claimA_Fam S X d j ↔ q.1 ∈ X.L d ∧ q.2 ∈ X.Rj S j q.1 := by
  unfold claimA_Fam
  rw [mem_biUnion]
  constructor
  · rintro ⟨c, hc, hq⟩
    obtain ⟨R, hR, rfl⟩ := mem_image.mp hq
    exact ⟨hc, hR⟩
  · rintro ⟨h1, h2⟩
    exact ⟨q.1, h1, mem_image.mpr ⟨q.2, h2, rfl⟩⟩

theorem claimA_Fam_card_le (d : K) (j : ℕ) :
    (claimA_Fam S X d j).card ≤ ∑ c ∈ X.L d, X.d S j c :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

/-- Every member of the family is a `(j-1)`-set. -/
theorem claimA_F_card {d : K} {j : ℕ} {q : V × Finset V} (hq : q ∈ claimA_Fam S X d j) :
    (claimA_F S X q).card = j - 1 := by
  obtain ⟨-, hR⟩ := (claimA_mem_Fam S X).mp hq
  rw [State.Rj, mem_filter] at hR
  obtain ⟨hlive, hc, hcard⟩ := hR
  have hsub : X.others S q.1 q.2 ⊆ X.listed :=
    fun x hx => ((X.mem_live S).mp hlive).2 (mem_sdiff.mp hx).1
  unfold claimA_F
  rw [claimA_lift_card X hsub, State.others, sdiff_singleton_eq_erase, card_erase_of_mem hc,
    hcard]

/-- (K3) for the family: at most `k` members contain a given non-empty set of coordinates.
(The conflict `R` goes through a fixed candidate `s` and has the member `c ≠ s` in the class `d`;
`R` determines `c`.) -/
theorem claimA_count_le {k : ℕ} (hX : X.Struct S) {d : K} (hd : d ∈ X.U) (j : ℕ)
    (hK3 : ∀ s ∈ X.listed, ∀ f : K,
      ((X.live S).filter (fun R => s ∈ R ∧ ∃ c' ∈ R, c' ≠ s ∧ S.cl c' = f)).card ≤ k)
    (T : Finset X.Coord) (hT : T.Nonempty) :
    ((claimA_Fam S X d j).filter (fun q => T ⊆ claimA_F S X q)).card ≤ k := by
  obtain ⟨e, he⟩ := hT
  refine le_trans ?_ (hK3 e.1.1 e.1.2 d)
  apply card_le_card_of_injOn (fun q => q.2)
  · intro q hq
    rw [mem_coe, mem_filter] at hq
    obtain ⟨hqF, hTq⟩ := hq
    obtain ⟨hL, hR⟩ := (claimA_mem_Fam S X).mp hqF
    rw [State.Rj, mem_filter] at hR
    obtain ⟨hlive, hc, -⟩ := hR
    have hs := ((claimA_mem_lift X _ e).mp (hTq he)).2
    rw [State.others, mem_sdiff, mem_singleton] at hs
    rw [mem_coe, mem_filter]
    exact ⟨hlive, X.res_subset S _ hs.1, q.1, X.res_subset S _ hc, fun h => hs.2 h.symm,
      claimA_cl_eq S X hX hd hL⟩
  · intro q hq q' hq' hqq
    have hqq' : q.2 = q'.2 := hqq
    rw [mem_coe, mem_filter] at hq hq'
    obtain ⟨hL, hR⟩ := (claimA_mem_Fam S X).mp hq.1
    obtain ⟨hL', hR'⟩ := (claimA_mem_Fam S X).mp hq'.1
    rw [State.Rj, mem_filter] at hR hR'
    have hconf := ((X.mem_live S).mp hR.1).1
    have h1 : q.1 ∈ q.2 := X.res_subset S _ hR.2.1
    have h2 : q'.1 ∈ q.2 := by rw [hqq']; exact X.res_subset S _ hR'.2.1
    have h := S.conf_inj q.2 hconf (mem_coe.mpr h1) (mem_coe.mpr h2)
      ((claimA_cl_eq S X hX hd hL).trans (claimA_cl_eq S X hX hd hL').symm)
    exact Prod.ext h hqq'

/-- Lemma T for the family of the residues of size `j = i + 1` through the candidates of `L(d)`:
`m = k`, `μ₀ = pⁱ·D` (with `D ≥` the number of members), `μ_l = p^(i-l)·k` for `l ≥ 1`. -/
theorem claimA_family {k : ℕ} (hX : X.Struct S) {d : K} (hd : d ∈ X.U) (j i : ℕ)
    (hj : j = i + 1) (hi : 1 ≤ i)
    (hK3 : ∀ s ∈ X.listed, ∀ f : K,
      ((X.live S).filter (fun R => s ∈ R ∧ ∃ c' ∈ R, c' ≠ s ∧ S.cl c' = f)).card ≤ k)
    (hp0 : 0 ≤ X.pSel ℓ) (hp1 : X.pSel ℓ ≤ 1) (D : ℝ)
    (hD : ((claimA_Fam S X d j).card : ℝ) ≤ D) (s : ℝ) (hs : 1 ≤ s) :
    (((X.law S ℓ).probability (fun o =>
        (k : ℝ) * i.factorial * ∏ l ∈ Finset.range i,
            max (Real.exp 2 * (if l = 0 then X.pSel ℓ ^ i * D else X.pSel ℓ ^ (i - l) * k)) s <
          (((claimA_Fam S X d j).filter
            (fun q => claimA_F S X q ⊆ selectedByBits o)).card : ℝ)) : ℝ≥0) : ℝ) ≤
      (1 + (X.nE : ℝ)) ^ (i - 1) * Real.exp (-s) := by
  subst hj
  have hcard : ∀ q ∈ claimA_Fam S X d (i + 1), (claimA_F S X q).card = i := by
    intro q hq
    rw [claimA_F_card S X hq]
    omega
  unfold State.law State.nE
  refine lemmaT X.Coord (V × Finset V) (X.coordP S ℓ) (fun _ => min_le_left _ _)
    (claimA_Fam S X d (i + 1)) (claimA_F S X) i k
    (fun l => if l = 0 then X.pSel ℓ ^ i * D else X.pSel ℓ ^ (i - l) * k) s hi hcard ?_ ?_ hs
  · intro Y
    by_cases hY : Y.Nonempty
    · refine le_trans (card_le_card ?_) (claimA_count_le S X hX hd (i + 1) hK3 Y hY)
      intro q hq
      rw [mem_filter] at hq ⊢
      exact ⟨hq.1, hq.2.ge⟩
    · rw [not_nonempty_iff_eq_empty] at hY
      subst hY
      have hemp : (claimA_Fam S X d (i + 1)).filter (fun q => claimA_F S X q = ∅) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro q hq hq0
        have h := hcard q hq
        rw [hq0, card_empty] at h
        omega
      rw [hemp, card_empty]
      exact Nat.zero_le k
  · intro T hT
    have hprod : ∀ q ∈ (claimA_Fam S X d (i + 1)).filter (fun q => T ⊆ claimA_F S X q),
        ∏ e ∈ claimA_F S X q \ T, ((X.coordP S ℓ e : ℝ≥0) : ℝ) = X.pSel ℓ ^ (i - T.card) := by
      intro q hq
      rw [mem_filter] at hq
      have hc : ∀ e ∈ claimA_F S X q \ T, ((X.coordP S ℓ e : ℝ≥0) : ℝ) = X.pSel ℓ := by
        intro e he
        have h2 := ((claimA_mem_lift X _ e).mp (mem_sdiff.mp he).1).1
        obtain ⟨x, b⟩ := e
        have hb : b = true := h2
        subst hb
        exact claimA_coordP_sel S ℓ X hp0 hp1 x
      rw [prod_congr rfl hc, prod_const, card_sdiff_of_subset hq.2, hcard q hq.1]
    rw [sum_congr rfl hprod, sum_const, nsmul_eq_mul]
    have hpow : 0 ≤ X.pSel ℓ ^ (i - T.card) := pow_nonneg hp0 _
    by_cases hT0 : T.card = 0
    · rw [if_pos hT0, hT0, Nat.sub_zero, mul_comm]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hD) (pow_nonneg hp0 _)
      exact_mod_cast card_le_card (filter_subset _ _)
    · rw [if_neg hT0, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hpow
      exact_mod_cast claimA_count_le S X hX hd (i + 1) hK3 T
        (card_pos.mp (Nat.pos_of_ne_zero hT0))

end Family

/- ## 4. The deterministic inequality `#killed ≤ Y₁ + Y₂` -/

section Deterministic

variable (S : StarSystem V K) (ℓ : ℕ) (X : State V K)

/-- `a_s = #{c ∈ L(d) : s ∈ P(c)}`. -/
def claimA_A (d : K) (s : V) : ℕ := ((X.L d).filter (fun c => s ∈ X.P S c)).card

/-- The weight of the coin of `c`: `1` if `c ∈ L(d)`. -/
def claimA_B (d : K) (c : V) : ℕ := if c ∈ X.L d then 1 else 0

/-- The weights of `Y₁`. -/
noncomputable def claimA_w1 (d : K) : X.Coord → ℝ :=
  claimA_wt X (fun s => (claimA_A S X d s : ℝ)) (fun c => (claimA_B X d c : ℝ))

/-- `Σ_s a_s = Σ_{c ∈ L(d)} |P(c)|`. -/
theorem claimA_sum_A (d : K) :
    ∑ s ∈ X.listed, claimA_A S X d s = ∑ c ∈ X.L d, (X.P S c).card := by
  unfold claimA_A
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun c _ => ?_)
  rw [← card_filter]
  congr 1
  ext s
  rw [mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    have h' := h
    rw [State.P, mem_filter] at h'
    exact ⟨h'.1, h⟩

/-- `E Y₁ = κ·λ` exactly. -/
theorem claimA_mean_eq (hX : X.Struct S) {d : K} (hd : d ∈ X.U)
    (hsel : ∀ x, ((X.coordP S ℓ (x, true) : ℝ≥0) : ℝ) = X.pSel ℓ)
    (hcoin : ∀ x : {c // c ∈ X.listed},
      ((X.coordP S ℓ (x, false) : ℝ≥0) : ℝ) = X.rho S ℓ x.1) :
    ∑ e, claimA_w1 S X d e * ((X.coordP S ℓ e : ℝ≥0) : ℝ) = X.lam * X.kap ℓ := by
  unfold claimA_w1
  rw [claimA_mean X S ℓ _ _ hsel hcoin, sum_add_distrib, ← sum_mul]
  have h1 : ∑ c ∈ X.listed, (claimA_A S X d c : ℝ) = ∑ c ∈ X.L d, ((X.P S c).card : ℝ) := by
    exact_mod_cast claimA_sum_A S X d
  have hsub : X.L d ⊆ X.listed := fun c hc => claimA_mem_listed X hd hc
  have h2 : ∑ c ∈ X.listed, (claimA_B X d c : ℝ) * X.rho S ℓ c = ∑ c ∈ X.L d, X.rho S ℓ c := by
    have e : ∀ c ∈ X.listed, (claimA_B X d c : ℝ) * X.rho S ℓ c =
        if c ∈ X.L d then X.rho S ℓ c else 0 := by
      intro c _
      unfold claimA_B
      by_cases h : c ∈ X.L d <;> simp [h]
    rw [sum_congr rfl e, sum_ite_mem, inter_eq_right.mpr hsub]
  rw [h1, h2, sum_mul, ← sum_add_distrib]
  have h3 : ∀ c ∈ X.L d, ((X.P S c).card : ℝ) * X.pSel ℓ + X.rho S ℓ c = X.kap ℓ := by
    intro c _
    unfold State.rho
    ring
  rw [sum_congr rfl h3, sum_const, nsmul_eq_mul, (hX.2.2 d hd).2]

/-- The weights of `Y₁` are in `[0, k]` ((K3), second part). -/
theorem claimA_w1_bounds {k : ℕ} (hk : 1 ≤ k) {d : K} (hd : d ∈ X.U)
    (hK3' : ∀ s ∈ X.listed, ∀ f ∈ X.U, ((X.L f).filter (fun c => s ∈ X.P S c)).card ≤ k)
    (e : X.Coord) : 0 ≤ claimA_w1 S X d e ∧ claimA_w1 S X d e ≤ k := by
  obtain ⟨x, b⟩ := e
  cases b
  · show (0 : ℝ) ≤ (claimA_B X d x.1 : ℝ) ∧ (claimA_B X d x.1 : ℝ) ≤ k
    refine ⟨Nat.cast_nonneg _, Nat.cast_le.mpr ?_⟩
    unfold claimA_B
    split_ifs <;> omega
  · show (0 : ℝ) ≤ (claimA_A S X d x.1 : ℝ) ∧ (claimA_A S X d x.1 : ℝ) ≤ k
    exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hK3' x.1 x.2 d hd)⟩

/-- §6.1: `#killed ≤ Y₁ + Y₂`, where `Y₂` is the number of the selected members of the families
of the residues of size 3 and 4. -/
theorem claimA_killed_le (hX : X.IsState S) {d : K} (hd : d ∈ X.U) (o : X.Coord → Bool) :
    (X.killedCount S o d : ℝ) ≤ wsum (claimA_w1 S X d) o +
      (((claimA_Fam S X d 3).filter (fun q => claimA_F S X q ⊆ selectedByBits o)).card : ℝ) +
      (((claimA_Fam S X d 4).filter (fun q => claimA_F S X q ⊆ selectedByBits o)).card : ℝ) := by
  classical
  obtain ⟨-, -, -, hJ1, hJ2, -⟩ := hX
  unfold claimA_w1
  rw [claimA_wsum]
  have hcard : X.killedCount S o d ≤
      ∑ s ∈ X.Sel o, claimA_A S X d s + ∑ c ∈ X.Coin o, claimA_B X d c +
        ((claimA_Fam S X d 3).filter (fun q => claimA_F S X q ⊆ selectedByBits o)).card +
        ((claimA_Fam S X d 4).filter (fun q => claimA_F S X q ⊆ selectedByBits o)).card := by
    unfold State.killedCount
    refine (card_le_card (t := (X.Sel o).biUnion (fun s => (X.L d).filter (fun c => s ∈ X.P S c)) ∪
        (X.Coin o).filter (fun c => c ∈ X.L d) ∪
        ((claimA_Fam S X d 3).filter (fun q => claimA_F S X q ⊆ selectedByBits o)).image Prod.fst ∪
        ((claimA_Fam S X d 4).filter (fun q => claimA_F S X q ⊆ selectedByBits o)).image Prod.fst)
        ?_).trans ?_
    · intro c hc
      rw [mem_filter] at hc
      obtain ⟨hcL, hkill⟩ := hc
      simp only [mem_union]
      rcases hkill with hblk | hcoin
      · obtain ⟨R, hR, hcR, hsel⟩ := hblk
        have hrc := X.res_card S hJ1 hJ2 hR
        have hcases : (X.res S R).card = 2 ∨ (X.res S R).card = 3 ∨ (X.res S R).card = 4 := by
          omega
        rcases hcases with h | h | h
        · have h1 : (X.res S R \ {c}).card = 1 := by
            rw [sdiff_singleton_eq_erase, card_erase_of_mem hcR, h]
          obtain ⟨s, hs⟩ := card_eq_one.mp h1
          have hsm : s ∈ X.res S R \ {c} := by rw [hs]; exact mem_singleton_self s
          have hres : X.res S R = {c, s} := by
            rw [← insert_erase hcR, ← sdiff_singleton_eq_erase, hs]
          have hsc : s ≠ c := by
            have := (mem_sdiff.mp hsm).2
            rwa [mem_singleton] at this
          have hP : s ∈ X.P S c := by
            rw [State.P, mem_filter]
            exact ⟨((X.mem_live S).mp hR).2 (mem_sdiff.mp hsm).1, hsc, R, hR, hres⟩
          exact Or.inl (Or.inl (Or.inl (mem_biUnion.mpr
            ⟨s, hsel hsm, mem_filter.mpr ⟨hcL, hP⟩⟩)))
        · refine Or.inl (Or.inr (mem_image.mpr ⟨(c, R), mem_filter.mpr ⟨?_, ?_⟩, rfl⟩))
          · refine (claimA_mem_Fam S X).mpr ⟨hcL, ?_⟩
            rw [State.Rj, mem_filter]
            exact ⟨hR, hcR, h⟩
          · exact claimA_lift_subset_selected X o hsel
        · refine Or.inr (mem_image.mpr ⟨(c, R), mem_filter.mpr ⟨?_, ?_⟩, rfl⟩)
          · refine (claimA_mem_Fam S X).mpr ⟨hcL, ?_⟩
            rw [State.Rj, mem_filter]
            exact ⟨hR, hcR, h⟩
          · exact claimA_lift_subset_selected X o hsel
      · exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hcoin, hcL⟩)))
    · refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add
        ((card_union_le _ _).trans (add_le_add card_biUnion_le (le_of_eq ?_))) card_image_le))
        card_image_le)
      unfold claimA_B
      rw [card_filter]
  exact_mod_cast hcard

end Deterministic

/- ## 5. The numerical steps -/

section Numbers

theorem claimA_prod2 (f : ℕ → ℝ) : ∏ l ∈ Finset.range 2, f l = f 0 * f 1 := by
  rw [prod_range_succ, prod_range_succ, prod_range_zero, one_mul]

theorem claimA_prod3 (f : ℕ → ℝ) : ∏ l ∈ Finset.range 3, f l = f 0 * f 1 * f 2 := by
  rw [prod_range_succ, prod_range_succ, prod_range_succ, prod_range_zero, one_mul]

variable {k : ℕ} {ε ω lam s : ℝ}

/-- (n4): the exponent of the Bernstein bound for `Y₁` (with `μ⁺ = κ·λ`, `t = γ·ε·λ/2`). -/
theorem claimA_numB (N : NumCond k ε ω lam s) :
    Real.exp (-((gamma * ε * lam / 2) ^ 2) /
      (2 * (k : ℝ) * (lam * (ε * ω) + gamma * ε * lam / 2 / 3))) ≤ Real.exp (-s) := by
  have hε := N.eps_pos
  have hlam : 0 < lam := by linarith [N.lam_ge]
  have hom : 0 < ω := by linarith [N.om_gt]
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast N.k_ge
  have hs : 0 < s := by linarith [N.s_ge]
  have hx : 0 < ε * lam := mul_pos hε hlam
  have hg : gamma = 1 / 100 := rfl
  have hden : 0 < 2 * (k : ℝ) * (lam * (ε * ω) + gamma * ε * lam / 2 / 3) := by
    rw [hg]
    have : 0 < lam * (ε * ω) := mul_pos hlam (mul_pos hε hom)
    positivity
  rw [Real.exp_le_exp, neg_div, neg_le_neg_iff, le_div_iff₀ hden]
  have h4 := mul_le_mul_of_nonneg_right N.n4 hx.le
  have h5 : 0 ≤ (k : ℝ) * s * (ε * lam) := by positivity
  rw [hg] at h4 ⊢
  nlinarith [h4, h5]

/-- (n5): the bound of Lemma T for the residues of size 3 is at most `γ·ε·λ/4`. -/
theorem claimA_num3 (N : NumCond k ε ω lam s) :
    (k : ℝ) * ((Nat.factorial 2 : ℕ) : ℝ) *
      (max (Real.exp 2 * (if (0 : ℕ) = 0 then (ε / lam) ^ 2 * (lam * (ω * lam ^ 2 / 2))
          else (ε / lam) ^ (2 - 0) * k)) s *
        max (Real.exp 2 * (if (1 : ℕ) = 0 then (ε / lam) ^ 2 * (lam * (ω * lam ^ 2 / 2))
          else (ε / lam) ^ (2 - 1) * k)) s) ≤ gamma * ε * lam / 4 := by
  have hε := N.eps_pos
  have hlam : 0 < lam := by linarith [N.lam_ge]
  have hx : 0 ≤ ε * lam := (mul_pos hε hlam).le
  have e1 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  have e2 : (ε / lam) ^ (2 - 1) = ε / lam := by norm_num
  have e3 : (ε / lam) ^ 2 * (lam * (ω * lam ^ 2 / 2)) = ε ^ 2 * ω * lam / 2 := by
    field_simp
  have h2 : max (Real.exp 2 * (ε / lam * k)) s = s :=
    max_eq_right (by linarith [N.n5c])
  rw [if_pos rfl, if_neg one_ne_zero, e1, e2, e3, h2]
  rcases le_total (Real.exp 2 * (ε ^ 2 * ω * lam / 2)) s with h | h
  · rw [max_eq_right h]
    linarith [N.n5b]
  · rw [max_eq_left h]
    have h5 := mul_le_mul_of_nonneg_right N.n5a hx
    nlinarith [h5]

/-- (n6): the bound of Lemma T for the residues of size 4 is at most `γ·ε·λ/4`. -/
theorem claimA_num4 (N : NumCond k ε ω lam s) :
    (k : ℝ) * ((Nat.factorial 3 : ℕ) : ℝ) *
      (max (Real.exp 2 * (if (0 : ℕ) = 0 then (ε / lam) ^ 3 * (lam * (ω * lam ^ 3 / 3))
          else (ε / lam) ^ (3 - 0) * k)) s *
        max (Real.exp 2 * (if (1 : ℕ) = 0 then (ε / lam) ^ 3 * (lam * (ω * lam ^ 3 / 3))
          else (ε / lam) ^ (3 - 1) * k)) s *
        max (Real.exp 2 * (if (2 : ℕ) = 0 then (ε / lam) ^ 3 * (lam * (ω * lam ^ 3 / 3))
          else (ε / lam) ^ (3 - 2) * k)) s) ≤ gamma * ε * lam / 4 := by
  have hε := N.eps_pos
  have hlam : 0 < lam := by linarith [N.lam_ge]
  have hx : 0 ≤ ε * lam := (mul_pos hε hlam).le
  have e1 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  have e2 : (ε / lam) ^ (3 - 1) = (ε / lam) ^ 2 := by norm_num
  have e2' : (ε / lam) ^ (3 - 2) = ε / lam := by norm_num
  have e3 : (ε / lam) ^ 3 * (lam * (ω * lam ^ 3 / 3)) = ε ^ 3 * ω * lam / 3 := by
    field_simp
  have h2 : max (Real.exp 2 * ((ε / lam) ^ 2 * k)) s = s :=
    max_eq_right (by linarith [N.n6c])
  have h2' : max (Real.exp 2 * (ε / lam * k)) s = s :=
    max_eq_right (by linarith [N.n5c])
  rw [if_pos rfl, if_neg one_ne_zero, if_neg (by norm_num), e1, e2, e2', e3, h2, h2']
  rcases le_total (Real.exp 2 * (ε ^ 3 * ω * lam / 3)) s with h | h
  · rw [max_eq_right h]
    linarith [N.n6b]
  · rw [max_eq_left h]
    have h5 := mul_le_mul_of_nonneg_right N.n6a hx
    nlinarith [h5]

end Numbers

/- ## 6. Claim A -/

/-- Claim A for one class, with the threshold `ℓ₀ = 0`: (RC) is sufficient. -/
theorem claimA_core (hLB : LocalBounds) (hNum : Numerics) {k a : ℕ} (S : StarSystem V K)
    (ℓ : ℕ) (X : State V K) (ctx : RoundCtx k a S ℓ X) {d : K} (hd : d ∈ X.U) :
    (((X.law S ℓ).probability (fun o => ¬ X.ClaimAEvent S ℓ o d) : ℝ≥0) : ℝ) ≤
      3 * (1 + (X.nE : ℝ)) ^ 2 * Real.exp (-sPar a ℓ) := by
  have N := hNum k a ℓ X.lam X.om ctx.hk ctx.ha ctx.rc
  obtain ⟨-, hK3, hK3', -⟩ := hLB k a V K S ℓ ctx.trimmed X ctx.isState
  have hState := ctx.isState
  obtain ⟨hStruct, hlam1, hom, hJ1, hJ2, hJ3⟩ := ctx.isState
  have hε := N.eps_pos
  have hlam : (0 : ℝ) < X.lam := by exact_mod_cast hlam1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast ctx.hk
  have hs1 : 1 ≤ sPar a ℓ := by linarith [N.s_ge]
  obtain ⟨hp0, hp1, hκ0, hκ1, hrho⟩ := claimA_prob_bounds S ℓ X N hJ3
  have hsel := claimA_coordP_sel S ℓ X hp0 hp1
  have hcoin : ∀ x : {c // c ∈ X.listed},
      ((X.coordP S ℓ (x, false) : ℝ≥0) : ℝ) = X.rho S ℓ x.1 := fun x =>
    claimA_coordP_coin S ℓ X x (hrho x.1 x.2).1 ((hrho x.1 x.2).2.trans hκ1)
  have hmean := claimA_mean_eq S ℓ X hStruct hd hsel hcoin
  -- Y₁: the Bernstein bound
  have ht : 0 < gamma * eps ℓ * X.lam / 2 := by
    have hg : (0 : ℝ) < gamma := by unfold gamma; norm_num
    positivity
  have hB := bernsteinUpper X.Coord (X.coordP S ℓ) (fun _ => min_le_left _ _)
    (claimA_w1 S X d) (k : ℝ) (X.lam * X.kap ℓ) (gamma * eps ℓ * X.lam / 2) hk0
    (claimA_w1_bounds S X ctx.hk hd hK3') (le_of_eq hmean) ht
  rw [hmean] at hB
  have hB' : (((X.law S ℓ).probability (fun o =>
      X.lam * X.kap ℓ + gamma * eps ℓ * X.lam / 2 ≤ wsum (claimA_w1 S X d) o) : ℝ≥0) : ℝ) ≤
      Real.exp (-sPar a ℓ) := hB.trans (claimA_numB N)
  -- the sizes of the two families
  have hLsub : ∀ c ∈ X.L d, c ∈ X.listed := fun c hc => claimA_mem_listed X hd hc
  have hLcard : (X.L d).card = X.lam := (hStruct.2.2 d hd).2
  have hD3 : ((claimA_Fam S X d 3).card : ℝ) ≤ X.lam * (X.om * (X.lam : ℝ) ^ 2 / 2) := by
    have h1 : ((claimA_Fam S X d 3).card : ℝ) ≤ ∑ c ∈ X.L d, (X.d S 3 c : ℝ) := by
      exact_mod_cast claimA_Fam_card_le S X d 3
    refine h1.trans ((sum_le_sum (fun c hc =>
      (claimA_d_le S X hlam1 hJ3 (hLsub c hc)).2.1)).trans ?_)
    rw [sum_const, nsmul_eq_mul, hLcard]
  have hD4 : ((claimA_Fam S X d 4).card : ℝ) ≤ X.lam * (X.om * (X.lam : ℝ) ^ 3 / 3) := by
    have h1 : ((claimA_Fam S X d 4).card : ℝ) ≤ ∑ c ∈ X.L d, (X.d S 4 c : ℝ) := by
      exact_mod_cast claimA_Fam_card_le S X d 4
    refine h1.trans ((sum_le_sum (fun c hc =>
      (claimA_d_le S X hlam1 hJ3 (hLsub c hc)).2.2)).trans ?_)
    rw [sum_const, nsmul_eq_mul, hLcard]
  -- Y₂: Lemma T for the residues of size 3 and 4
  have h3 := claimA_family S ℓ X hStruct hd 3 2 rfl (by norm_num) hK3 hp0 hp1 _ hD3
    (sPar a ℓ) hs1
  have h4 := claimA_family S ℓ X hStruct hd 4 3 rfl (by norm_num) hK3 hp0 hp1 _ hD4
    (sPar a ℓ) hs1
  have hb3 : (k : ℝ) * ((Nat.factorial 2 : ℕ) : ℝ) * ∏ l ∈ Finset.range 2,
      max (Real.exp 2 * (if l = 0 then X.pSel ℓ ^ 2 * (X.lam * (X.om * (X.lam : ℝ) ^ 2 / 2))
        else X.pSel ℓ ^ (2 - l) * k)) (sPar a ℓ) ≤ gamma * eps ℓ * X.lam / 4 := by
    rw [claimA_prod2]
    exact claimA_num3 N
  have hb4 : (k : ℝ) * ((Nat.factorial 3 : ℕ) : ℝ) * ∏ l ∈ Finset.range 3,
      max (Real.exp 2 * (if l = 0 then X.pSel ℓ ^ 3 * (X.lam * (X.om * (X.lam : ℝ) ^ 3 / 3))
        else X.pSel ℓ ^ (3 - l) * k)) (sPar a ℓ) ≤ gamma * eps ℓ * X.lam / 4 := by
    rw [claimA_prod3]
    exact claimA_num4 N
  -- the union bound
  have hmono := (X.law S ℓ).probability_mono (P := fun o => ¬ X.ClaimAEvent S ℓ o d)
    (Q := fun o => (X.lam * X.kap ℓ + gamma * eps ℓ * X.lam / 2 ≤ wsum (claimA_w1 S X d) o ∨
      (k : ℝ) * ((Nat.factorial 2 : ℕ) : ℝ) * ∏ l ∈ Finset.range 2,
        max (Real.exp 2 * (if l = 0 then X.pSel ℓ ^ 2 * (X.lam * (X.om * (X.lam : ℝ) ^ 2 / 2))
          else X.pSel ℓ ^ (2 - l) * k)) (sPar a ℓ) <
        (((claimA_Fam S X d 3).filter
          (fun q => claimA_F S X q ⊆ selectedByBits o)).card : ℝ)) ∨
      (k : ℝ) * ((Nat.factorial 3 : ℕ) : ℝ) * ∏ l ∈ Finset.range 3,
        max (Real.exp 2 * (if l = 0 then X.pSel ℓ ^ 3 * (X.lam * (X.om * (X.lam : ℝ) ^ 3 / 3))
          else X.pSel ℓ ^ (3 - l) * k)) (sPar a ℓ) <
        (((claimA_Fam S X d 4).filter
          (fun q => claimA_F S X q ⊆ selectedByBits o)).card : ℝ)) (by
    intro o hnot
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨hc1, hc3⟩, hc4⟩ := hcon
    apply hnot
    have hkl := claimA_killed_le S X hState hd o
    unfold State.ClaimAEvent State.theta
    linarith)
  have hor := prob_or_le_real (X.law S ℓ) _ _ (prob_or_le_real (X.law S ℓ) _ _ hB' h3) h4
  have hfin : (((X.law S ℓ).probability (fun o => ¬ X.ClaimAEvent S ℓ o d) : ℝ≥0) : ℝ) ≤
      Real.exp (-sPar a ℓ) + (1 + (X.nE : ℝ)) ^ (2 - 1) * Real.exp (-sPar a ℓ) +
        (1 + (X.nE : ℝ)) ^ (3 - 1) * Real.exp (-sPar a ℓ) :=
    le_trans (by exact_mod_cast hmono) hor
  have hE : (0 : ℝ) ≤ (X.nE : ℝ) := Nat.cast_nonneg _
  have hexp : 0 < Real.exp (-sPar a ℓ) := Real.exp_pos _
  have e1 : (1 + (X.nE : ℝ)) ^ (2 - 1) = 1 + (X.nE : ℝ) := by norm_num
  have e2 : (1 + (X.nE : ℝ)) ^ (3 - 1) = (1 + (X.nE : ℝ)) ^ 2 := by norm_num
  rw [e1, e2] at hfin
  have h1 : 1 ≤ (1 + (X.nE : ℝ)) ^ 2 := by nlinarith
  have h2 : 1 + (X.nE : ℝ) ≤ (1 + (X.nE : ℝ)) ^ 2 := by nlinarith
  have h1E := mul_le_mul_of_nonneg_right h1 hexp.le
  have h2E := mul_le_mul_of_nonneg_right h2 hexp.le
  rw [one_mul] at h1E
  linarith

end STT

/-- Module R1: Claim A, from the local bounds (Lemma D3) and the numerical conditions. -/
theorem claimA_of : STT.LocalBounds → STT.Numerics → STT.ClaimA := by
  intro hLB hNum k a
  refine ⟨0, ?_⟩
  intro V K _ _ S ℓ X _ ctx d hd
  exact STT.claimA_core hLB hNum S ℓ X ctx hd

end Erdos1194Log
