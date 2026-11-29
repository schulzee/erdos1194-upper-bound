import Erdos1194.ToolStatements

/-!
# Erdős 1194, upper side: Lemma T (tool (P4) of STT_PROOF §2; Lemma T of PAPER_G §4)

Main theorem: `lemmaT : LemmaT`.

Parts (all helpers have the prefix `lemT_`):

* `lemT_bound i m tau d`: the bound `m·Π_{i-d ≤ l < i} (i-l)·tau l` for the sets `T` with
  `|T| = i - d`, written as a recursion on the codimension `d`; `lemT_bound_eq`, `lemT_bound_top`.
* `lemT_cover`: the deterministic covering argument for ONE outcome (a fixed set `Ω'` of selected
  coordinates): if for no `T` with `|T| < i` there are `⌈tau |T|⌉` members through `T` whose rests
  `F j ∖ T` are pairwise disjoint and selected, then for every `T` the number of members through
  `T` with a selected rest is at most `lemT_bound i m tau (i - |T|)`.
* `lemT_tail`: `x^t/t! ≤ e^{-s}` if `e²·x ≤ t` and `s ≤ t`.
* `lemT_card_le`: there are at most `(1 + |I|)^k` subsets of `I` with at most `k` elements.
* `lemT_prob_bad`: the probability of the bad event of one set `T`.
* `lemmaT_all`: the strong form of the lemma (the bound for all sets `T` at the same time, as in
  PAPER_G); `lemmaT` is the case `T = ∅`.

The family stays indexed (`F : J → Finset I` on `S : Finset J`); a set can occur several times.
-/

namespace Erdos1194Log

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

/- ## 1. The bound -/

/-- The bound of Lemma T for the sets `T` with `|T| = i - d`:
`lemT_bound i m tau d = m·Π_{i-d ≤ l < i} (i-l)·tau l`. -/
def lemT_bound (i m : ℕ) (tau : ℕ → ℝ) : ℕ → ℝ
  | 0 => (m : ℝ)
  | d + 1 => ((d : ℝ) + 1) * tau (i - (d + 1)) * lemT_bound i m tau d

theorem lemT_bound_nonneg (i m : ℕ) (tau : ℕ → ℝ) (htau : ∀ l, 0 ≤ tau l) :
    ∀ d, 0 ≤ lemT_bound i m tau d
  | 0 => by simp [lemT_bound]
  | d + 1 => by
    have h := lemT_bound_nonneg i m tau htau d
    have h2 := htau (i - (d + 1))
    simp only [lemT_bound]
    positivity

/-- Closed form of `lemT_bound`. -/
theorem lemT_bound_eq (i m : ℕ) (tau : ℕ → ℝ) :
    ∀ d, d ≤ i → lemT_bound i m tau d =
      (m : ℝ) * d.factorial * ∏ l ∈ Finset.Ico (i - d) i, tau l
  | 0, _ => by simp [lemT_bound]
  | d + 1, hd => by
    have ih := lemT_bound_eq i m tau d (by omega)
    have hlt : i - (d + 1) < i := by omega
    have e : i - (d + 1) + 1 = i - d := by omega
    rw [Finset.prod_eq_prod_Ico_succ_bot hlt, e]
    simp only [lemT_bound]
    rw [ih, Nat.factorial_succ]
    push_cast
    ring

/-- The bound for `T = ∅` is the bound of the statement `LemmaT`. -/
theorem lemT_bound_top (i m : ℕ) (tau : ℕ → ℝ) :
    lemT_bound i m tau i = (m : ℝ) * i.factorial * ∏ l ∈ Finset.range i, tau l := by
  rw [lemT_bound_eq i m tau i le_rfl, Nat.sub_self, Finset.range_eq_Ico]

/- ## 2. The deterministic covering argument (one outcome) -/

section Cover

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

/-- The bad event of the set `T` for the selected set `Ω'`: there are `t` members through `T`
whose rests `F j ∖ T` are pairwise disjoint and inside `Ω'`. -/
def lemT_Bad (S : Finset J) (F : J → Finset I) (Ω' T : Finset I) (t : ℕ) : Prop :=
  ∃ U ∈ (S.filter (fun j => T ⊆ F j)).powersetCard t,
    (U : Set J).PairwiseDisjoint (fun j => F j \ T) ∧ ∀ j ∈ U, F j \ T ⊆ Ω'

/-- Deterministic part of Lemma T.  `Ω'` is the set of selected coordinates of one outcome.  If no
bad event occurs, then the number of the members through `T` with a selected rest is at most
`lemT_bound i m tau d`, where `d = i - |T|`. -/
theorem lemT_cover (S : Finset J) (F : J → Finset I) (Ω' : Finset I) (i m : ℕ) (tau : ℕ → ℝ)
    (htau : ∀ l, 0 ≤ tau l) (hcard : ∀ j ∈ S, (F j).card = i)
    (hmult : ∀ X : Finset I, (S.filter (fun j => F j = X)).card ≤ m)
    (hno : ∀ T : Finset I, T.card < i → ¬ lemT_Bad S F Ω' T ⌈tau T.card⌉₊) :
    ∀ (d : ℕ) (T : Finset I), T.card + d = i →
      ((S.filter (fun j => T ⊆ F j ∧ F j \ T ⊆ Ω')).card : ℝ) ≤ lemT_bound i m tau d := by
  classical
  intro d
  induction d with
  | zero =>
    intro T hT
    simp only [lemT_bound]
    have hsub : S.filter (fun j => T ⊆ F j ∧ F j \ T ⊆ Ω') ⊆ S.filter (fun j => F j = T) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, ?_⟩
      have hc := hcard j hj.1
      exact (Finset.eq_of_subset_of_card_le hj.2.1 (by omega)).symm
    exact_mod_cast (Finset.card_le_card hsub).trans (hmult T)
  | succ d ih =>
    intro T hT
    set G : J → Finset I := fun j => F j \ T with hG
    set A : Finset J := S.filter (fun j => T ⊆ F j ∧ F j \ T ⊆ Ω') with hA
    -- every rest has `d + 1` elements
    have hGcard : ∀ a ∈ A, (G a).card = d + 1 := by
      intro a ha
      rw [hA, Finset.mem_filter] at ha
      have hc := hcard a ha.1
      have h2 := Finset.card_sdiff_add_card_eq_card ha.2.1
      simp only [hG]
      omega
    -- a pairwise disjoint subfamily of maximal size
    set PD : Finset (Finset J) :=
      A.powerset.filter (fun U => (U : Set J).PairwiseDisjoint G) with hPD
    have hne : PD.Nonempty := ⟨∅, by simp [hPD]⟩
    obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image PD Finset.card hne
    rw [hPD, Finset.mem_filter, Finset.mem_powerset] at hM
    obtain ⟨hMA, hMd⟩ := hM
    -- it has fewer than `⌈tau |T|⌉` members
    have hMlt : M.card < ⌈tau T.card⌉₊ := by
      by_contra hcon
      push Not at hcon
      obtain ⟨U, hUM, hUc⟩ := Finset.exists_subset_card_eq hcon
      apply hno T (by omega)
      refine ⟨U, ?_, hMd.subset (by exact_mod_cast hUM), ?_⟩
      · rw [Finset.mem_powersetCard]
        refine ⟨?_, hUc⟩
        intro j hj
        have hjA := hMA (hUM hj)
        rw [hA, Finset.mem_filter] at hjA
        exact Finset.mem_filter.mpr ⟨hjA.1, hjA.2.1⟩
      · intro j hj
        have hjA := hMA (hUM hj)
        rw [hA, Finset.mem_filter] at hjA
        exact hjA.2.2
    have hMreal : (M.card : ℝ) ≤ tau T.card := (Nat.lt_ceil.mp hMlt).le
    -- every member meets a member of `M`
    have hmeet : ∀ a ∈ A, ∃ b ∈ M, ¬ Disjoint (G a) (G b) := by
      intro a ha
      by_cases haM : a ∈ M
      · refine ⟨a, haM, ?_⟩
        intro hdis
        have h0 : G a = ∅ := by simpa using hdis
        have h1 := hGcard a ha
        rw [h0] at h1
        simp at h1
      · by_contra hcon
        push Not at hcon
        have hins : insert a M ∈ PD := by
          rw [hPD, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.insert_subset ha hMA, ?_⟩
          rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
          exact ⟨hMd, fun b hb _ => hcon b (by exact_mod_cast hb)⟩
        have h1 := hmax (insert a M) hins
        rw [Finset.card_insert_of_notMem haM] at h1
        omega
    -- the covering
    set C : Finset I := M.biUnion G with hC
    have hCcard : C.card ≤ M.card * (d + 1) :=
      Finset.card_biUnion_le_card_mul M G (d + 1) (fun b hb => (hGcard b (hMA hb)).le)
    have hcover : A ⊆ C.biUnion
        (fun c => S.filter (fun j => insert c T ⊆ F j ∧ F j \ insert c T ⊆ Ω')) := by
      intro a ha
      obtain ⟨b, hb, hab⟩ := hmeet a ha
      obtain ⟨c, hca, hcb⟩ := Finset.not_disjoint_iff.mp hab
      rw [Finset.mem_biUnion]
      refine ⟨c, Finset.mem_biUnion.mpr ⟨b, hb, hcb⟩, ?_⟩
      have ha' := ha
      rw [hA, Finset.mem_filter] at ha'
      simp only [hG, Finset.mem_sdiff] at hca
      rw [Finset.mem_filter]
      refine ⟨ha'.1, Finset.insert_subset hca.1 ha'.2.1, ?_⟩
      exact (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.subset_insert c T)).trans
        ha'.2.2
    have hterm : ∀ c ∈ C,
        ((S.filter (fun j => insert c T ⊆ F j ∧ F j \ insert c T ⊆ Ω')).card : ℝ) ≤
          lemT_bound i m tau d := by
      intro c hc
      obtain ⟨b, _, hcb⟩ := Finset.mem_biUnion.mp hc
      simp only [hG, Finset.mem_sdiff] at hcb
      apply ih (insert c T)
      rw [Finset.card_insert_of_notMem hcb.2]
      omega
    have hb0 := lemT_bound_nonneg i m tau htau d
    have hTc : i - (d + 1) = T.card := by omega
    calc (A.card : ℝ)
        ≤ ((C.biUnion
            (fun c => S.filter (fun j => insert c T ⊆ F j ∧ F j \ insert c T ⊆ Ω'))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hcover
      _ ≤ ∑ c ∈ C,
            ((S.filter (fun j => insert c T ⊆ F j ∧ F j \ insert c T ⊆ Ω')).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ C, lemT_bound i m tau d := Finset.sum_le_sum hterm
      _ = (C.card : ℝ) * lemT_bound i m tau d := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((M.card : ℝ) * ((d : ℝ) + 1)) * lemT_bound i m tau d := by
          apply mul_le_mul_of_nonneg_right _ hb0
          exact_mod_cast hCcard
      _ ≤ (tau T.card * ((d : ℝ) + 1)) * lemT_bound i m tau d := by
          apply mul_le_mul_of_nonneg_right _ hb0
          exact mul_le_mul_of_nonneg_right hMreal (by positivity)
      _ = lemT_bound i m tau (d + 1) := by
          simp only [lemT_bound]
          rw [hTc]
          ring

end Cover

/- ## 3. Numerical and counting lemmas -/

/-- `x^t/t! ≤ e^{-s}` if `e²·x ≤ t` and `s ≤ t`. -/
theorem lemT_tail (x s : ℝ) (t : ℕ) (hx : 0 ≤ x) (hxt : Real.exp 2 * x ≤ t) (hst : s ≤ t) :
    x ^ t / (t.factorial : ℝ) ≤ Real.exp (-s) := by
  have hfact : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hx2 : x ≤ (t : ℝ) * Real.exp (-2) := by
    have h1 : x = Real.exp (-2) * (Real.exp 2 * x) := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    rw [h1, mul_comm]
    exact mul_le_mul_of_nonneg_right hxt (Real.exp_pos _).le
  have hpow : x ^ t ≤ ((t : ℝ) * Real.exp (-2)) ^ t := pow_le_pow_left₀ hx hx2 t
  have e1 : ((t : ℝ) * Real.exp (-2)) ^ t = (t : ℝ) ^ t * Real.exp (-(2 * t)) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have h3 : (t : ℝ) ^ t / (t.factorial : ℝ) ≤ Real.exp t := Real.pow_div_factorial_le_exp (t : ℝ) ht0 t
  calc x ^ t / (t.factorial : ℝ)
      ≤ ((t : ℝ) ^ t * Real.exp (-(2 * t))) / (t.factorial : ℝ) := by
        rw [← e1]
        exact div_le_div_of_nonneg_right hpow hfact.le
    _ = ((t : ℝ) ^ t / (t.factorial : ℝ)) * Real.exp (-(2 * t)) := by ring
    _ ≤ Real.exp t * Real.exp (-(2 * t)) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = Real.exp (-(t : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)

/-- There are at most `(1 + |I|)^k` subsets with at most `k` elements. -/
theorem lemT_card_le (I : Type*) [Fintype I] [DecidableEq I] (k : ℕ) :
    (Finset.univ.filter (fun T : Finset I => T.card ≤ k)).card ≤ (1 + Fintype.card I) ^ k := by
  induction k with
  | zero =>
    have h : Finset.univ.filter (fun T : Finset I => T.card ≤ 0) ⊆ {∅} := by
      intro T hT
      rw [Finset.mem_filter] at hT
      simpa using hT.2
    simpa using Finset.card_le_card h
  | succ k ih =>
    set A : Finset (Finset I) := Finset.univ.filter (fun T : Finset I => T.card ≤ k) with hA
    let f : Option I × Finset I → Finset I := fun x =>
      match x.1 with
      | none => x.2
      | some e => insert e x.2
    have hsub : Finset.univ.filter (fun T : Finset I => T.card ≤ k + 1) ⊆
        ((Finset.univ : Finset (Option I)) ×ˢ A).image f := by
      intro T hT
      rw [Finset.mem_filter] at hT
      rw [Finset.mem_image]
      rcases T.eq_empty_or_nonempty with h0 | ⟨e, he⟩
      · refine ⟨(none, ∅), ?_, by simp [f, h0]⟩
        simp [hA]
      · refine ⟨(some e, T.erase e), ?_, by simp [f, Finset.insert_erase he]⟩
        rw [Finset.mem_product]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hA, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.card_erase_of_mem he]
        omega
    calc (Finset.univ.filter (fun T : Finset I => T.card ≤ k + 1)).card
        ≤ (((Finset.univ : Finset (Option I)) ×ˢ A).image f).card := Finset.card_le_card hsub
      _ ≤ ((Finset.univ : Finset (Option I)) ×ˢ A).card := Finset.card_image_le
      _ = (Fintype.card I + 1) * A.card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_option]
      _ ≤ (Fintype.card I + 1) * (1 + Fintype.card I) ^ k := Nat.mul_le_mul_left _ ih
      _ = (1 + Fintype.card I) ^ (k + 1) := by ring

/- ## 4. The probability of one bad event -/

section Prob

variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]

/-- The bad event of one set `T` has probability at most `e^{-s}`, if `mu` bounds the conditional
mean of `T`, `s ≥ 1`, and the threshold is `⌈max(e²·mu, s)⌉`. -/
theorem lemT_prob_bad (p : I → ℝ≥0) (hp : ∀ e, p e ≤ 1) (S : Finset J) (F : J → Finset I)
    (T : Finset I) (mu s : ℝ)
    (hmu : ∑ j ∈ S.filter (fun j => T ⊆ F j), ∏ e ∈ F j \ T, (p e : ℝ) ≤ mu) :
    ((independentBits p hp).probability (fun ω =>
        lemT_Bad S F (selectedByBits ω) T ⌈max (Real.exp 2 * mu) s⌉₊) : ℝ) ≤ Real.exp (-s) := by
  set t : ℕ := ⌈max (Real.exp 2 * mu) s⌉₊ with ht
  set x : ℝ := ∑ j ∈ S.filter (fun j => T ⊆ F j), ∏ e ∈ F j \ T, (p e : ℝ) with hx
  have hx0 : 0 ≤ x :=
    Finset.sum_nonneg fun j _ => Finset.prod_nonneg fun e _ => (p e).coe_nonneg
  have h1 := prob_disjoint_family_le p hp (S.filter (fun j => T ⊆ F j)) (fun j => F j \ T) t
  have hceil : max (Real.exp 2 * mu) s ≤ (t : ℝ) := Nat.le_ceil _
  have hxt : Real.exp 2 * x ≤ t :=
    (mul_le_mul_of_nonneg_left hmu (Real.exp_pos 2).le).trans ((le_max_left _ _).trans hceil)
  have hst : s ≤ t := (le_max_right _ _).trans hceil
  exact h1.trans (lemT_tail x s t hx0 hxt hst)

/-- Lemma T, strong form (as in PAPER_G): except with probability `(1 + |I|)^(i-1)·e^{-s}`, for
every set `T` with at most `i` elements the number of the members through `T` with a selected
rest is at most `m·Π_{|T| ≤ l < i} (i-l)·max(e²·mu l, s)`. -/
theorem lemmaT_all (p : I → ℝ≥0) (hp : ∀ e, p e ≤ 1) (S : Finset J) (F : J → Finset I)
    (i m : ℕ) (mu : ℕ → ℝ) (s : ℝ) (hi : 1 ≤ i) (hcard : ∀ j ∈ S, (F j).card = i)
    (hmult : ∀ X : Finset I, (S.filter (fun j => F j = X)).card ≤ m)
    (hmu : ∀ T : Finset I, T.card < i →
      ∑ j ∈ S.filter (fun j => T ⊆ F j), ∏ e ∈ F j \ T, (p e : ℝ) ≤ mu T.card)
    (hs : 1 ≤ s) :
    ((independentBits p hp).probability (fun ω => ¬ ∀ (d : ℕ) (T : Finset I), T.card + d = i →
        ((S.filter (fun j => T ⊆ F j ∧ F j \ T ⊆ selectedByBits ω)).card : ℝ) ≤
          lemT_bound i m (fun l => max (Real.exp 2 * mu l) s) d) : ℝ) ≤
      (1 + (Fintype.card I : ℝ)) ^ (i - 1) * Real.exp (-s) := by
  classical
  set tau : ℕ → ℝ := fun l => max (Real.exp 2 * mu l) s with htau
  have htau0 : ∀ l, 0 ≤ tau l := fun l => le_trans (by linarith) (le_max_right _ _)
  set TT : Finset (Finset I) := Finset.univ.filter (fun T : Finset I => T.card ≤ i - 1) with hTT
  have hmono : (independentBits p hp).probability (fun ω =>
        ¬ ∀ (d : ℕ) (T : Finset I), T.card + d = i →
          ((S.filter (fun j => T ⊆ F j ∧ F j \ T ⊆ selectedByBits ω)).card : ℝ) ≤
            lemT_bound i m tau d) ≤
      (independentBits p hp).probability (fun ω => ∃ T ∈ TT,
        lemT_Bad S F (selectedByBits ω) T ⌈tau T.card⌉₊) := by
    apply (independentBits p hp).probability_mono
    intro ω hω
    by_contra hcon
    apply hω
    apply lemT_cover S F (selectedByBits ω) i m tau htau0 hcard hmult
    intro T hT hbad
    apply hcon
    refine ⟨T, ?_, hbad⟩
    rw [hTT, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by omega⟩
  have hunion := (independentBits p hp).probability_exists_le TT
    (fun T ω => lemT_Bad S F (selectedByBits ω) T ⌈tau T.card⌉₊)
  have hterm : ∀ T ∈ TT, (((independentBits p hp).probability
      (fun ω => lemT_Bad S F (selectedByBits ω) T ⌈tau T.card⌉₊) : ℝ≥0) : ℝ) ≤ Real.exp (-s) := by
    intro T hT
    rw [hTT, Finset.mem_filter] at hT
    exact lemT_prob_bad p hp S F T (mu T.card) s (hmu T (by omega))
  have hcount : (TT.card : ℝ) ≤ (1 + (Fintype.card I : ℝ)) ^ (i - 1) := by
    exact_mod_cast lemT_card_le I (i - 1)
  have h2 : (((independentBits p hp).probability (fun ω => ∃ T ∈ TT,
        lemT_Bad S F (selectedByBits ω) T ⌈tau T.card⌉₊) : ℝ≥0) : ℝ) ≤
      ∑ T ∈ TT, (((independentBits p hp).probability
        (fun ω => lemT_Bad S F (selectedByBits ω) T ⌈tau T.card⌉₊) : ℝ≥0) : ℝ) := by
    rw [← NNReal.coe_sum]
    exact_mod_cast hunion
  calc (((independentBits p hp).probability (fun ω =>
        ¬ ∀ (d : ℕ) (T : Finset I), T.card + d = i →
          ((S.filter (fun j => T ⊆ F j ∧ F j \ T ⊆ selectedByBits ω)).card : ℝ) ≤
            lemT_bound i m tau d) : ℝ≥0) : ℝ)
      ≤ (((independentBits p hp).probability (fun ω => ∃ T ∈ TT,
          lemT_Bad S F (selectedByBits ω) T ⌈tau T.card⌉₊) : ℝ≥0) : ℝ) := by
        exact_mod_cast hmono
    _ ≤ ∑ T ∈ TT, (((independentBits p hp).probability
          (fun ω => lemT_Bad S F (selectedByBits ω) T ⌈tau T.card⌉₊) : ℝ≥0) : ℝ) := h2
    _ ≤ ∑ _T ∈ TT, Real.exp (-s) := Finset.sum_le_sum hterm
    _ = (TT.card : ℝ) * Real.exp (-s) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 + (Fintype.card I : ℝ)) ^ (i - 1) * Real.exp (-s) :=
        mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le

end Prob

/- ## 5. The frozen statement -/

/-- Lemma T, tool (P4): the frozen statement `LemmaT`. -/
theorem lemmaT : LemmaT := by
  intro I J _ _ _ p hp S F i m mu s hi hcard hmult hmu hs
  refine le_trans ?_ (lemmaT_all p hp S F i m mu s hi hcard hmult hmu hs)
  have hmono : (independentBits p hp).probability (fun ω =>
        (m : ℝ) * i.factorial * ∏ l ∈ Finset.range i, max (Real.exp 2 * mu l) s <
          ((S.filter (fun j => F j ⊆ selectedByBits ω)).card : ℝ)) ≤
      (independentBits p hp).probability (fun ω =>
        ¬ ∀ (d : ℕ) (T : Finset I), T.card + d = i →
          ((S.filter (fun j => T ⊆ F j ∧ F j \ T ⊆ selectedByBits ω)).card : ℝ) ≤
            lemT_bound i m (fun l => max (Real.exp 2 * mu l) s) d) := by
    apply (independentBits p hp).probability_mono
    intro ω hω hall
    have h := hall i ∅ (by simp)
    rw [lemT_bound_top] at h
    have e : S.filter (fun j => (∅ : Finset I) ⊆ F j ∧ F j \ ∅ ⊆ selectedByBits ω) =
        S.filter (fun j => F j ⊆ selectedByBits ω) := by
      apply Finset.filter_congr
      intro j _
      simp
    rw [e] at h
    exact absurd hω (not_lt.mpr h)
  exact_mod_cast hmono

end Erdos1194Log
