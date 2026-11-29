import Erdos1194.T5.CaseOne
import Erdos1194.LemmaT

/-!
# Erdős 1194, upper side: Lemma 5 (module T5) — the case `i = 4`: counting (no `sorry`)

Tools for `T5.caseItem_40` (paper §6, "i = 4").  All helpers have the prefix `c7c_`.

* A decorated solution of the case `(4, 0)` has four new slots.  It is written as a function
  `f : Fin 4 → (ℤ × ℤ) × Bool` (`c7c_ofDec`); `c7c_fam Ω L u` is the family of these functions
  over the candidates `Ω` with four different candidates and the equation.
* `c7c_count`: for a set `T` of `t ≤ 3` candidates, at most `4096·|I|·|Ω|^(3-t)` members of the
  family contain `T` (choose the places of the candidates of `T`, a place `k` outside `T`, the
  slots of the other places, and the class and the point index of the place `k`; the equation
  gives the base point of the place `k`: fact (E1) of the paper).
* `c7c_mult`: at most `8⁴` members have the same set of candidates.
* `c7c_lemT`: Lemma T for the family, with the means `c7c_mu`.
* `c7c_caseCount_le`: the number of kept decorated solutions of the case is at most the number of
  selected members of the family.
-/

namespace Erdos1194Log

namespace T5

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

/- ## 1. The family -/

/-- A new slot: a candidate with a point index. -/
abbrev c7c_Y := (ℤ × ℤ) × Bool

/-- The coordinate of a new slot (the same as `slotVal L (Sum.inr y)`). -/
def c7c_val (L : ℤ) (y : c7c_Y) : ℤ := L + y.1.2 + if y.2 then y.1.1 else 0

theorem c7c_val_eq (L : ℤ) (y : c7c_Y) : c7c_val L y = slotVal L (Sum.inr y) := rfl

/-- The set of the candidates of four new slots. -/
def c7c_cands (f : Fin 4 → c7c_Y) : Finset (ℤ × ℤ) := Finset.univ.image (fun k => (f k).1)

/-- The equation `x₁ - x₂ - x₃ + x₄ = u`. -/
def c7c_Eq (L u : ℤ) (f : Fin 4 → c7c_Y) : Prop :=
  c7c_val L (f 0) - c7c_val L (f 1) - c7c_val L (f 2) + c7c_val L (f 3) = u

instance (L u : ℤ) : DecidablePred (c7c_Eq L u) := fun f => by
  unfold c7c_Eq; infer_instance

/-- The family: four new slots over `Ω` with four different candidates and the equation. -/
def c7c_fam (Ω : Finset (ℤ × ℤ)) (L u : ℤ) : Finset (Fin 4 → c7c_Y) :=
  (Fintype.piFinset (fun _ : Fin 4 => Ω ×ˢ (Finset.univ : Finset Bool))).filter
    (fun f => (c7c_cands f).card = 4 ∧ c7c_Eq L u f)

theorem c7c_mem_fam {Ω : Finset (ℤ × ℤ)} {L u : ℤ} {f : Fin 4 → c7c_Y} :
    f ∈ c7c_fam Ω L u ↔ (∀ k, (f k).1 ∈ Ω) ∧ (c7c_cands f).card = 4 ∧ c7c_Eq L u f := by
  unfold c7c_fam
  rw [mem_filter, Fintype.mem_piFinset]
  simp only [mem_product, mem_univ, and_true]

theorem c7c_cands_eq (f : Fin 4 → c7c_Y) :
    c7c_cands f = {(f 0).1, (f 1).1, (f 2).1, (f 3).1} := by
  unfold c7c_cands
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from by decide]
  simp only [image_insert, image_singleton]

/-- Fact (E1): the other three slots, the class and the point index of the place `k` determine
the slot of the place `k`. -/
theorem c7c_eq_inj {L u : ℤ} {f f' : Fin 4 → c7c_Y} (k : Fin 4) (h : ∀ j, j ≠ k → f j = f' j)
    (h1 : (f k).1.1 = (f' k).1.1) (h2 : (f k).2 = (f' k).2) (e : c7c_Eq L u f)
    (e' : c7c_Eq L u f') : f k = f' k := by
  have key : ∀ j, j ≠ k → c7c_val L (f j) = c7c_val L (f' j) := fun j hj => by rw [h j hj]
  have hk : c7c_val L (f k) - (f k).1.2 = c7c_val L (f' k) - (f' k).1.2 := by
    unfold c7c_val
    rw [h1, h2]
    ring
  have hz : (f k).1.2 = (f' k).1.2 := by
    unfold c7c_Eq at e e'
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have a1 := key 1 (by decide)
      have a2 := key 2 (by decide)
      have a3 := key 3 (by decide)
      omega
    · have a1 := key 0 (by decide)
      have a2 := key 2 (by decide)
      have a3 := key 3 (by decide)
      omega
    · have a1 := key 0 (by decide)
      have a2 := key 1 (by decide)
      have a3 := key 3 (by decide)
      omega
    · have a1 := key 0 (by decide)
      have a2 := key 1 (by decide)
      have a3 := key 2 (by decide)
      omega
  exact Prod.ext (Prod.ext h1 hz) h2

/- ## 2. The number of members through a set of candidates -/

/-- The members whose place `g c` holds the candidate `c ∈ T`, with no candidate of `T` in the
place `k`. -/
def c7c_block (Ω : Finset (ℤ × ℤ)) (L u : ℤ) (T : Finset (ℤ × ℤ)) (g : {c // c ∈ T} → Fin 4)
    (k : Fin 4) : Finset (Fin 4 → c7c_Y) :=
  (c7c_fam Ω L u).filter (fun f => (∀ c, (f (g c)).1 = c.1) ∧ ∀ c, g c ≠ k)

/-- The code of a member of a block: the point indices of the candidates of `T`, the class and
the point index of the place `k`, and the slots of the other places. -/
def c7c_enc (T : Finset (ℤ × ℤ)) (g : {c // c ∈ T} → Fin 4) (k : Fin 4) (f : Fin 4 → c7c_Y) :
    ({c // c ∈ T} → Bool) × (ℤ × Bool) × (Fin 4 → c7c_Y) :=
  (fun c => (f (g c)).2, ((f k).1.1, (f k).2),
    fun j => if j = k ∨ ∃ c, g c = j then default else f j)

/-- The set of the codes. -/
def c7c_tgt (Ω : Finset (ℤ × ℤ)) (I : Finset ℤ) (T : Finset (ℤ × ℤ)) (g : {c // c ∈ T} → Fin 4)
    (k : Fin 4) : Finset (({c // c ∈ T} → Bool) × (ℤ × Bool) × (Fin 4 → c7c_Y)) :=
  (Finset.univ : Finset ({c // c ∈ T} → Bool)) ×ˢ (I ×ˢ (Finset.univ : Finset Bool)) ×ˢ
    Fintype.piFinset (fun j : Fin 4 =>
      if j = k ∨ ∃ c, g c = j then ({default} : Finset c7c_Y)
      else Ω ×ˢ (Finset.univ : Finset Bool))

theorem c7c_card_block (Ω : Finset (ℤ × ℤ)) (I : Finset ℤ) (hΩ : ∀ c ∈ Ω, c.1 ∈ I) (L u : ℤ)
    (T : Finset (ℤ × ℤ)) (g : {c // c ∈ T} → Fin 4) (k : Fin 4) :
    (c7c_block Ω L u T g k).card ≤ 2 ^ T.card * (I.card * 2) * (2 * Ω.card) ^ (3 - T.card) := by
  rcases (c7c_block Ω L u T g k).eq_empty_or_nonempty with h0 | ⟨f0, hf0⟩
  · rw [h0, card_empty]
    exact Nat.zero_le _
  obtain ⟨hf0fam, hf0g, hgk⟩ := mem_filter.mp hf0
  have hginj : Function.Injective g := by
    intro c c' hcc
    apply Subtype.ext
    rw [← hf0g c, ← hf0g c', hcc]
  have hΩpos : 1 ≤ 2 * Ω.card := by
    have h1 : (f0 0).1 ∈ Ω := (c7c_mem_fam.mp hf0fam).1 0
    have h2 := card_pos.mpr ⟨_, h1⟩
    omega
  have hPcard : (Finset.univ.filter (fun j : Fin 4 => ¬ (j = k ∨ ∃ c, g c = j))).card ≤
      3 - T.card := by
    have h1 := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
      (fun j : Fin 4 => j = k ∨ ∃ c, g c = j)
    have h2 : (insert k (Finset.univ.image g)).card ≤
        (Finset.univ.filter (fun j : Fin 4 => j = k ∨ ∃ c, g c = j)).card := by
      apply card_le_card
      intro j hj
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rcases mem_insert.mp hj with hj | hj
      · exact Or.inl hj
      · obtain ⟨c, -, hc⟩ := mem_image.mp hj
        exact Or.inr ⟨c, hc⟩
    have h3 : (insert k (Finset.univ.image g)).card = T.card + 1 := by
      rw [card_insert_of_notMem, card_image_of_injective _ hginj, card_univ, Fintype.card_coe]
      intro hk
      obtain ⟨c, -, hc⟩ := mem_image.mp hk
      exact hgk c hc
    rw [card_univ, Fintype.card_fin] at h1
    omega
  have hprod : (Fintype.piFinset (fun j : Fin 4 =>
      if j = k ∨ ∃ c, g c = j then ({default} : Finset c7c_Y)
      else Ω ×ˢ (Finset.univ : Finset Bool))).card ≤ (2 * Ω.card) ^ (3 - T.card) := by
    rw [Fintype.card_piFinset]
    have e : ∀ j : Fin 4, (if j = k ∨ ∃ c, g c = j then ({default} : Finset c7c_Y)
        else Ω ×ˢ (Finset.univ : Finset Bool)).card =
        if j = k ∨ ∃ c, g c = j then 1 else 2 * Ω.card := by
      intro j
      split_ifs
      · exact card_singleton _
      · rw [card_product, card_univ, Fintype.card_bool, mul_comm]
    rw [Finset.prod_congr rfl (fun j _ => e j), Finset.prod_ite, Finset.prod_const_one, one_mul,
      Finset.prod_const]
    exact Nat.pow_le_pow_right hΩpos hPcard
  have hmaps : ∀ f ∈ c7c_block Ω L u T g k, c7c_enc T g k f ∈ c7c_tgt Ω I T g k := by
    intro f hf
    obtain ⟨hfam, -, -⟩ := mem_filter.mp hf
    have hm := (c7c_mem_fam.mp hfam).1
    refine mem_product.mpr ⟨mem_univ _, mem_product.mpr
      ⟨mem_product.mpr ⟨hΩ _ (hm k), mem_univ _⟩, ?_⟩⟩
    rw [Fintype.mem_piFinset]
    intro j
    show (if j = k ∨ ∃ c, g c = j then default else f j) ∈
      (if j = k ∨ ∃ c, g c = j then ({default} : Finset c7c_Y)
        else Ω ×ˢ (Finset.univ : Finset Bool))
    split_ifs
    · exact mem_singleton_self _
    · exact mem_product.mpr ⟨hm j, mem_univ _⟩
  have hinj : Set.InjOn (c7c_enc T g k) (c7c_block Ω L u T g k : Set (Fin 4 → c7c_Y)) := by
    intro f hf f' hf' he
    obtain ⟨hfam, hg, -⟩ := mem_filter.mp (mem_coe.mp hf)
    obtain ⟨hfam', hg', -⟩ := mem_filter.mp (mem_coe.mp hf')
    unfold c7c_enc at he
    rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at he
    obtain ⟨ha, ⟨hb1, hb2⟩, hc⟩ := he
    have hoff : ∀ j, j ≠ k → f j = f' j := by
      intro j hjk
      by_cases hj : ∃ c, g c = j
      · obtain ⟨c, rfl⟩ := hj
        exact Prod.ext ((hg c).trans (hg' c).symm) (congrFun ha c)
      · have hP : ¬ (j = k ∨ ∃ c, g c = j) := by
          rintro (h | h)
          · exact hjk h
          · exact hj h
        have h : (if j = k ∨ ∃ c, g c = j then default else f j) =
            (if j = k ∨ ∃ c, g c = j then default else f' j) := congrFun hc j
        rwa [if_neg hP, if_neg hP] at h
    funext j
    by_cases hjk : j = k
    · subst hjk
      exact c7c_eq_inj j hoff hb1 hb2 (c7c_mem_fam.mp hfam).2.2 (c7c_mem_fam.mp hfam').2.2
    · exact hoff j hjk
  calc (c7c_block Ω L u T g k).card ≤ (c7c_tgt Ω I T g k).card :=
        card_le_card_of_injOn (c7c_enc T g k) hmaps hinj
    _ = 2 ^ T.card * (I.card * 2) * (Fintype.piFinset (fun j : Fin 4 =>
          if j = k ∨ ∃ c, g c = j then ({default} : Finset c7c_Y)
          else Ω ×ˢ (Finset.univ : Finset Bool))).card := by
        unfold c7c_tgt
        rw [card_product, card_product, card_product, card_univ, card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_coe]
        ring
    _ ≤ 2 ^ T.card * (I.card * 2) * (2 * Ω.card) ^ (3 - T.card) := Nat.mul_le_mul_left _ hprod

theorem c7c_arith (t x y : ℕ) (ht : t < 4) :
    4 ^ t * 4 * (2 ^ t * (x * 2) * (2 * y) ^ (3 - t)) ≤ 4096 * x * y ^ (3 - t) := by
  have h3 := Nat.zero_le (x * y ^ 3)
  have h2 := Nat.zero_le (x * y ^ 2)
  have h1 := Nat.zero_le (x * y)
  interval_cases t
  · show 4 ^ 0 * 4 * (2 ^ 0 * (x * 2) * (2 * y) ^ 3) ≤ 4096 * x * y ^ 3
    nlinarith
  · show 4 ^ 1 * 4 * (2 ^ 1 * (x * 2) * (2 * y) ^ 2) ≤ 4096 * x * y ^ 2
    nlinarith
  · show 4 ^ 2 * 4 * (2 ^ 2 * (x * 2) * (2 * y) ^ 1) ≤ 4096 * x * y ^ 1
    nlinarith
  · show 4 ^ 3 * 4 * (2 ^ 3 * (x * 2) * (2 * y) ^ 0) ≤ 4096 * x * y ^ 0
    nlinarith

/-- **Counting for Lemma T** (paper §6, "i = 4": the bounds for `µ₀, …, µ₃`).  At most
`4096·|I|·|Ω|^(3-t)` members of the family contain a given set `T` of `t ≤ 3` candidates. -/
theorem c7c_count (Ω : Finset (ℤ × ℤ)) (I : Finset ℤ) (hΩ : ∀ c ∈ Ω, c.1 ∈ I) (L u : ℤ)
    (T : Finset (ℤ × ℤ)) (hT : T.card < 4) :
    ((c7c_fam Ω L u).filter (fun f => T ⊆ c7c_cands f)).card ≤
      4096 * I.card * Ω.card ^ (3 - T.card) := by
  have hsub : (c7c_fam Ω L u).filter (fun f => T ⊆ c7c_cands f) ⊆
      (Finset.univ : Finset (({c // c ∈ T} → Fin 4) × Fin 4)).biUnion
        (fun gk => c7c_block Ω L u T gk.1 gk.2) := by
    intro f hf
    obtain ⟨hfam, hTf⟩ := mem_filter.mp hf
    have hex : ∀ c : {c // c ∈ T}, ∃ j : Fin 4, (f j).1 = c.1 := by
      intro c
      have hc : c.1 ∈ Finset.univ.image (fun k => (f k).1) := hTf c.2
      obtain ⟨j, -, hj⟩ := mem_image.mp hc
      exact ⟨j, hj⟩
    choose g hg using hex
    have hk : ∃ k : Fin 4, ∀ c, g c ≠ k := by
      by_contra hno
      have hsurj : Function.Surjective g := by
        intro k
        by_contra hk
        exact hno ⟨k, fun c hc => hk ⟨c, hc⟩⟩
      have h := Fintype.card_le_of_surjective g hsurj
      rw [Fintype.card_fin, Fintype.card_coe] at h
      omega
    obtain ⟨k, hk⟩ := hk
    exact mem_biUnion.mpr ⟨(g, k), mem_univ _, mem_filter.mpr ⟨hfam, hg, hk⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _
    (fun gk _ => c7c_card_block Ω I hΩ L u T gk.1 gk.2)).trans ?_
  rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    smul_eq_mul]
  exact c7c_arith T.card I.card Ω.card hT

/- ## 3. The family of a stage and Lemma T -/

/-- The set of the candidates of a member, as a set of coordinates of the sample space. -/
def c7c_F (D : StageData) (f : Fin 4 → c7c_Y) : Finset {c // c ∈ D.Cand} :=
  (c7c_cands f).subtype (fun c => c ∈ D.Cand)

theorem c7c_F_card {D : StageData} {u : ℤ} {f : Fin 4 → c7c_Y}
    (hf : f ∈ c7c_fam D.Cand D.L u) : (c7c_F D f).card = 4 := by
  obtain ⟨hm, hc, -⟩ := c7c_mem_fam.mp hf
  unfold c7c_F
  rw [card_subtype, filter_true_of_mem, hc]
  intro c hc'
  have hc'' : c ∈ Finset.univ.image (fun k => (f k).1) := hc'
  obtain ⟨j, -, rfl⟩ := mem_image.mp hc''
  exact hm j

theorem c7c_sub_F {D : StageData} {T : Finset {c // c ∈ D.Cand}} {f : Fin 4 → c7c_Y} :
    T ⊆ c7c_F D f ↔ T.map (Function.Embedding.subtype _) ⊆ c7c_cands f := by
  unfold c7c_F
  constructor
  · intro h c hc
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hc
    exact mem_subtype.mp (h ha)
  · intro h a ha
    exact mem_subtype.mpr (h (mem_map.mpr ⟨a, ha, rfl⟩))

/-- At most `8⁴` members have the same set of candidates. -/
theorem c7c_mult (D : StageData) (u : ℤ) (X : Finset {c // c ∈ D.Cand}) :
    ((c7c_fam D.Cand D.L u).filter (fun f => c7c_F D f = X)).card ≤ 4096 := by
  rcases ((c7c_fam D.Cand D.L u).filter (fun f => c7c_F D f = X)).eq_empty_or_nonempty with
    h0 | ⟨f0, hf0⟩
  · rw [h0, card_empty]
    exact Nat.zero_le _
  obtain ⟨hf0fam, hf0X⟩ := mem_filter.mp hf0
  have hX : X.card = 4 := by
    rw [← hf0X]
    exact c7c_F_card hf0fam
  have hsub : (c7c_fam D.Cand D.L u).filter (fun f => c7c_F D f = X) ⊆
      Fintype.piFinset (fun _ : Fin 4 =>
        (X.map (Function.Embedding.subtype _)) ×ˢ (Finset.univ : Finset Bool)) := by
    intro f hf
    obtain ⟨hfam, hfX⟩ := mem_filter.mp hf
    rw [Fintype.mem_piFinset]
    intro j
    refine mem_product.mpr ⟨?_, mem_univ _⟩
    have hm := (c7c_mem_fam.mp hfam).1 j
    refine mem_map.mpr ⟨⟨(f j).1, hm⟩, ?_, rfl⟩
    rw [← hfX]
    have hj : (f j).1 ∈ c7c_cands f := mem_image.mpr ⟨j, mem_univ _, rfl⟩
    exact mem_subtype.mpr hj
  refine (card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, card_product, card_map, hX,
    card_univ, Fintype.card_bool]
  norm_num

/-- The bound for the conditional mean of a set `T` with `l` elements. -/
noncomputable def c7c_mu (D : StageData) (θ : ℝ) (l : ℕ) : ℝ :=
  4096 * (D.n : ℝ) * ((D.n * D.Wn : ℕ) : ℝ) ^ (3 - l) * ((D.keepProb θ : ℝ≥0) : ℝ) ^ (4 - l)

theorem c7c_mean (D : StageData) (θ : ℝ) (u : ℤ) (T : Finset {c // c ∈ D.Cand})
    (hT : T.card < 4) :
    ∑ f ∈ (c7c_fam D.Cand D.L u).filter (fun f => T ⊆ c7c_F D f),
      ∏ _e ∈ c7c_F D f \ T, ((D.keepProb θ : ℝ≥0) : ℝ) ≤ c7c_mu D θ T.card := by
  have hterm : ∀ f ∈ (c7c_fam D.Cand D.L u).filter (fun f => T ⊆ c7c_F D f),
      ∏ _e ∈ c7c_F D f \ T, ((D.keepProb θ : ℝ≥0) : ℝ) =
        ((D.keepProb θ : ℝ≥0) : ℝ) ^ (4 - T.card) := by
    intro f hf
    obtain ⟨hfam, hTf⟩ := mem_filter.mp hf
    rw [prod_const, card_sdiff_of_subset hTf, c7c_F_card hfam]
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
  have hcount : ((c7c_fam D.Cand D.L u).filter (fun f => T ⊆ c7c_F D f)).card ≤
      4096 * D.n * (D.n * D.Wn) ^ (3 - T.card) := by
    have h := c7c_count D.Cand D.I (fun c hc => by
      unfold StageData.Cand at hc
      exact (mem_product.mp hc).1) D.L u (T.map (Function.Embedding.subtype _))
      (by rw [card_map]; exact hT)
    rw [card_map, thin_card_cand] at h
    have e : (c7c_fam D.Cand D.L u).filter (fun f => T ⊆ c7c_F D f) =
        (c7c_fam D.Cand D.L u).filter
          (fun f => T.map (Function.Embedding.subtype _) ⊆ c7c_cands f) :=
      filter_congr (fun f _ => c7c_sub_F)
    rw [e]
    exact h
  unfold c7c_mu
  have hp0 : 0 ≤ ((D.keepProb θ : ℝ≥0) : ℝ) ^ (4 - T.card) := by positivity
  have hc' : (((c7c_fam D.Cand D.L u).filter (fun f => T ⊆ c7c_F D f)).card : ℝ) ≤
      4096 * (D.n : ℝ) * ((D.n * D.Wn : ℕ) : ℝ) ^ (3 - T.card) := by
    exact_mod_cast hcount
  exact mul_le_mul_of_nonneg_right hc' hp0

/-- The selected members of the family for an outcome. -/
def c7c_sel (D : StageData) (u : ℤ) (ω : {c // c ∈ D.Cand} → Bool) : Finset (Fin 4 → c7c_Y) :=
  (c7c_fam D.Cand D.L u).filter (fun f => c7c_F D f ⊆ selectedByBits ω)

/-- **Lemma T for the family of the case `i = 4`.** -/
theorem c7c_lemT (D : StageData) (θ : ℝ) (u : ℤ) (s : ℝ) (hs : 1 ≤ s) :
    (((D.thinLaw θ).probability (fun ω =>
        ((4096 : ℕ) : ℝ) * ((4 : ℕ).factorial : ℝ) *
            ∏ l ∈ Finset.range 4, max (Real.exp 2 * c7c_mu D θ l) s <
          ((c7c_sel D u ω).card : ℝ)) : ℝ≥0) : ℝ) ≤
      (1 + (Fintype.card {c // c ∈ D.Cand} : ℝ)) ^ (4 - 1) * Real.exp (-s) :=
  lemmaT {c // c ∈ D.Cand} (Fin 4 → c7c_Y) (fun _ => D.keepProb θ) (fun _ => min_le_left _ _)
    (c7c_fam D.Cand D.L u) (c7c_F D) 4 4096 (c7c_mu D θ) s (by norm_num)
    (fun _ hf => c7c_F_card hf) (c7c_mult D u) (fun T hT => c7c_mean D θ u T hT) hs

/- ## 4. The kept decorated solutions are selected members -/

/-- The new part of a slot. -/
def c7c_toY : Slot → c7c_Y
  | Sum.inl _ => default
  | Sum.inr x => x

/-- A quadruple of slots as a function on the four places. -/
def c7c_ofDec (s : Dec) : Fin 4 → c7c_Y := fun k =>
  if k = 0 then c7c_toY s.1 else if k = 1 then c7c_toY s.2.1
  else if k = 2 then c7c_toY s.2.2.1 else c7c_toY s.2.2.2

theorem c7c_ofDec_0 (s : Dec) : c7c_ofDec s 0 = c7c_toY s.1 := rfl
theorem c7c_ofDec_1 (s : Dec) : c7c_ofDec s 1 = c7c_toY s.2.1 := rfl
theorem c7c_ofDec_2 (s : Dec) : c7c_ofDec s 2 = c7c_toY s.2.2.1 := rfl
theorem c7c_ofDec_3 (s : Dec) : c7c_ofDec s 3 = c7c_toY s.2.2.2 := rfl

/-- Without an old coordinate all four slots are new. -/
theorem c7c_shape {s : Dec} (h : s.nOld = 0) :
    ∃ y1 y2 y3 y4 : c7c_Y, s = (Sum.inr y1, Sum.inr y2, Sum.inr y3, Sum.inr y4) := by
  obtain ⟨s1, s2, s3, s4⟩ := s
  have key : ∀ t : Slot, slotOld t = 0 → ∃ y : c7c_Y, t = Sum.inr y := by
    intro t ht
    cases t with
    | inl a => simp at ht
    | inr y => exact ⟨y, rfl⟩
  have h' : slotOld s1 + slotOld s2 + slotOld s3 + slotOld s4 = 0 := h
  obtain ⟨y1, rfl⟩ := key s1 (by omega)
  obtain ⟨y2, rfl⟩ := key s2 (by omega)
  obtain ⟨y3, rfl⟩ := key s3 (by omega)
  obtain ⟨y4, rfl⟩ := key s4 (by omega)
  exact ⟨y1, y2, y3, y4, rfl⟩

theorem c7c_cands_ofDec (y1 y2 y3 y4 : c7c_Y) :
    c7c_cands (c7c_ofDec (Sum.inr y1, Sum.inr y2, Sum.inr y3, Sum.inr y4)) =
      Dec.cands (Sum.inr y1, Sum.inr y2, Sum.inr y3, Sum.inr y4) := by
  rw [c7c_cands_eq, c7c_ofDec_0, c7c_ofDec_1, c7c_ofDec_2, c7c_ofDec_3]
  ext c
  simp [Dec.cands, c7c_toY]

/-- The number of kept decorated solutions of the case `(4, 0)` is at most the number of selected
members of the family. -/
theorem c7c_caseCount_le (D : StageData) (ω : {c // c ∈ D.Cand} → Bool) (u : ℤ) :
    caseCount D (D.kept ω) u 4 0 ≤ (c7c_sel D u ω).card := by
  unfold caseCount
  have hmaps : ∀ s ∈ (decSols D.A D.L (D.kept ω) u).filter
      (fun s => s.cands.card = 4 ∧ s.nOld = 0), c7c_ofDec s ∈ c7c_sel D u ω := by
    intro s hs
    obtain ⟨hdec, hcard, hold⟩ := mem_filter.mp hs
    obtain ⟨y1, y2, y3, y4, rfl⟩ := c7c_shape hold
    have hsol := (mem_decSols.mp hdec).2.2.2.2
    have hcands := c7c_cands_ofDec y1 y2 y3 y4
    have hsubk := cands_subset hdec
    refine mem_filter.mpr ⟨c7c_mem_fam.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · intro k
      have hk : (c7c_ofDec (Sum.inr y1, Sum.inr y2, Sum.inr y3, Sum.inr y4) k).1 ∈
          c7c_cands (c7c_ofDec (Sum.inr y1, Sum.inr y2, Sum.inr y3, Sum.inr y4)) :=
        mem_image.mpr ⟨k, mem_univ _, rfl⟩
      rw [hcands] at hk
      exact D.kept_subset ω (hsubk hk)
    · rw [hcands]
      exact hcard
    · unfold c7c_Eq
      rw [c7c_ofDec_0, c7c_ofDec_1, c7c_ofDec_2, c7c_ofDec_3]
      exact hsol.2.2.2
    · intro a ha
      have ha' : a.1 ∈ c7c_cands (c7c_ofDec (Sum.inr y1, Sum.inr y2, Sum.inr y3, Sum.inr y4)) :=
        mem_subtype.mp ha
      rw [hcands] at ha'
      obtain ⟨_, hω⟩ := thin_mem_kept.mp (hsubk ha')
      exact mem_selectedByBits_iff.mpr hω
  have hinj : Set.InjOn c7c_ofDec (((decSols D.A D.L (D.kept ω) u).filter
      (fun s => s.cands.card = 4 ∧ s.nOld = 0) : Finset Dec) : Set Dec) := by
    intro s hs s' hs' he
    obtain ⟨-, -, hold⟩ := mem_filter.mp (mem_coe.mp hs)
    obtain ⟨-, -, hold'⟩ := mem_filter.mp (mem_coe.mp hs')
    obtain ⟨y1, y2, y3, y4, rfl⟩ := c7c_shape hold
    obtain ⟨z1, z2, z3, z4, rfl⟩ := c7c_shape hold'
    have e0 : y1 = z1 := congrFun he 0
    have e1 : y2 = z2 := congrFun he 1
    have e2 : y3 = z3 := congrFun he 2
    have e3 : y4 = z4 := congrFun he 3
    rw [e0, e1, e2, e3]
  exact card_le_card_of_injOn c7c_ofDec hmaps hinj

end T5

end Erdos1194Log
