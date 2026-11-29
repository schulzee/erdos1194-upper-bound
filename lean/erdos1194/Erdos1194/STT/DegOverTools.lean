import Erdos1194.Bernstein
import Erdos1194.LemmaT

/-!
# Erdős 1194, upper side: pairs of causes in an abstract setting (tools for STT_PROOF §6.7)

The setting: a finite set `A` of indices (the conflicts), for each index `R` a finite set `C R` of
"causes", and a map `var` from the causes to the coordinates of a product measure.  A cause is
*true* for an outcome `ω` if its coordinate has the value `1`.

* `degOverDeg`: the number of pairs (R, 2-set of true causes with ONE variable);
* `degOverOver`: the number of pairs (R, 2-set of true causes with TWO variables).

Proved here (no `sorry`):

* `degOver_deg_le`: `degOverDeg ≤ Σ_v a_v·ξ_v` with `a_v = Σ_R C(n(R, v), 2)`, where `n(R, v)` is
  the number of causes of `R` with the variable `v`;
* `degOver_sum_choose_le`: `Σ_v C(n(R, v), 2)` is at most the number of 2-sets of causes of `R`
  with one variable;
* `degOver_deg_tail`: the tail bound for `degOverDeg` from (P1′);
* `degOver_over_tail`: the tail bound for `degOverOver` from Lemma T with `i = 2`; the family is
  indexed by the pairs (R, proper pair of causes), its sets are the two variables.
-/

namespace Erdos1194Log
namespace STT

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

/- ## 1. Sums of non-negative terms over unions and images -/

section Sums

variable {α β : Type*} [DecidableEq α]

theorem degOver_sum_union_le (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (s t : Finset α) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg (fun x _ => hf x))

theorem degOver_sum_biUnion_le [DecidableEq β] (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (s : Finset β)
    (t : β → Finset α) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h := degOver_sum_union_le f hf (t a) (s.biUnion t)
    linarith

theorem degOver_sum_image_le [DecidableEq β] (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (s : Finset β)
    (g : β → α) : ∑ x ∈ s.image g, f x ≤ ∑ i ∈ s, f (g i) := by
  have h : s.image g = s.biUnion (fun i => {g i}) := by
    ext x
    simp [eq_comm]
  rw [h]
  refine (degOver_sum_biUnion_le f hf s _).trans (le_of_eq ?_)
  exact sum_congr rfl (fun i _ => sum_singleton _ _)

end Sums

/- ## 2. The abstract setting -/

section Abstract

variable {I E ι : Type} [Fintype I] [DecidableEq I] [DecidableEq E]
variable (var : E → I) (A : Finset ι) (C : ι → Finset E)

/-- `n(R, v)`: the number of causes of `R` with the variable `v`. -/
def degOverN (R : ι) (v : I) : ℕ := ((C R).filter (fun e => var e = v)).card

/-- The true causes of `R` for the outcome `ω`. -/
def degOverTrue (ω : I → Bool) (R : ι) : Finset E := (C R).filter (fun e => ω (var e) = true)

/-- The number of pairs (R, 2-set of true causes with one variable). -/
def degOverDeg (ω : I → Bool) : ℕ :=
  ∑ R ∈ A, (((degOverTrue var C ω R).powersetCard 2).filter
    (fun Q => ∃ v ∈ Q.image var, ∀ e ∈ Q, var e = v)).card

/-- The number of pairs (R, 2-set of true causes with two variables). -/
def degOverOver (ω : I → Bool) : ℕ :=
  ∑ R ∈ A, (((degOverTrue var C ω R).powersetCard 2).filter
    (fun Q => ¬ ∃ v ∈ Q.image var, ∀ e ∈ Q, var e = v)).card

/-- The index set of the family for Lemma T: the pairs (R, proper pair of causes of R). -/
def degOverFam : Finset ((_ : ι) × Finset E) :=
  A.sigma (fun R => ((C R).powersetCard 2).filter
    (fun Q => ¬ ∃ v ∈ Q.image var, ∀ e ∈ Q, var e = v))

omit [Fintype I] [DecidableEq I] in
theorem degOver_pair (D : Finset E) {Q : Finset E} (hQ : Q ∈ D.powersetCard 2) :
    ∃ e e', e ∈ D ∧ e' ∈ D ∧ e ≠ e' ∧ Q = {e, e'} := by
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hQ
  obtain ⟨e, e', hne, rfl⟩ := card_eq_two.mp hcard
  exact ⟨e, e', hsub (mem_insert_self _ _),
    hsub (mem_insert_of_mem (mem_singleton_self _)), hne, rfl⟩

omit [Fintype I] in
theorem degOver_mono_pair (e e' : E) :
    (∃ v ∈ ({e, e'} : Finset E).image var, ∀ x ∈ ({e, e'} : Finset E), var x = v) ↔
      var e = var e' := by
  constructor
  · rintro ⟨v, -, h⟩
    rw [h e (mem_insert_self _ _), h e' (mem_insert_of_mem (mem_singleton_self _))]
  · intro h
    refine ⟨var e, mem_image_of_mem _ (mem_insert_self _ _), fun x hx => ?_⟩
    rcases mem_insert.mp hx with rfl | hx
    · rfl
    · rw [mem_singleton.mp hx, h]

omit [Fintype I] in
/-- A proper pair of causes: two causes with different variables. -/
theorem degOver_proper {D : Finset E} {Q : Finset E}
    (hQ : Q ∈ (D.powersetCard 2).filter (fun Q => ¬ ∃ v ∈ Q.image var, ∀ e ∈ Q, var e = v)) :
    ∃ e e', e ∈ D ∧ e' ∈ D ∧ var e ≠ var e' ∧ Q = {e, e'} := by
  obtain ⟨hQ2, hnm⟩ := mem_filter.mp hQ
  obtain ⟨e, e', he, he', -, rfl⟩ := degOver_pair D hQ2
  exact ⟨e, e', he, he', fun h => hnm ((degOver_mono_pair var e e').mpr h), rfl⟩

/- ## 3. `Deg` -/

/-- `Deg ≤ Σ_v a_v·ξ_v` with `a_v = Σ_R C(n(R, v), 2)`. -/
theorem degOver_deg_le (ω : I → Bool) :
    (degOverDeg var A C ω : ℝ) ≤
      wsum (fun v => ∑ R ∈ A, ((degOverN var C R v).choose 2 : ℝ)) ω := by
  have hR : ∀ R ∈ A, (((degOverTrue var C ω R).powersetCard 2).filter
      (fun Q => ∃ v ∈ Q.image var, ∀ e ∈ Q, var e = v)).card ≤
      ∑ v ∈ univ.filter (fun v => ω v = true), (degOverN var C R v).choose 2 := by
    intro R _
    have hsub : ((degOverTrue var C ω R).powersetCard 2).filter
        (fun Q => ∃ v ∈ Q.image var, ∀ e ∈ Q, var e = v) ⊆
        (univ.filter (fun v => ω v = true)).biUnion
          (fun v => ((C R).filter (fun e => var e = v)).powersetCard 2) := by
      intro Q hQ
      obtain ⟨hQ2, v, hv, hall⟩ := mem_filter.mp hQ
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hQ2
      obtain ⟨e0, he0, rfl⟩ := mem_image.mp hv
      refine mem_biUnion.mpr ⟨var e0,
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (hsub he0)).2⟩, ?_⟩
      exact mem_powersetCard.mpr
        ⟨fun e he => mem_filter.mpr ⟨(mem_filter.mp (hsub he)).1, hall e he⟩, hcard⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans (le_of_eq ?_))
    exact sum_congr rfl (fun v _ => by rw [card_powersetCard, degOverN])
  have h1 : degOverDeg var A C ω ≤
      ∑ v ∈ univ.filter (fun v => ω v = true), ∑ R ∈ A, (degOverN var C R v).choose 2 := by
    rw [degOverDeg, sum_comm]
    exact sum_le_sum hR
  have h2 : wsum (fun v => ∑ R ∈ A, ((degOverN var C R v).choose 2 : ℝ)) ω =
      ((∑ v ∈ univ.filter (fun v => ω v = true), ∑ R ∈ A, (degOverN var C R v).choose 2 : ℕ) :
        ℝ) := by
    rw [wsum, sum_filter]
    push_cast
    exact sum_congr rfl (fun v _ => by split_ifs <;> simp)
  rw [h2]
  exact_mod_cast h1

/-- `Σ_v C(n(R, v), 2)` is at most the number of 2-sets of causes of `R` with one variable. -/
theorem degOver_sum_choose_le (R : ι) :
    ∑ v, (degOverN var C R v).choose 2 ≤
      (((C R).powersetCard 2).filter
        (fun Q => ∃ v ∈ Q.image var, ∀ e ∈ Q, var e = v)).card := by
  have hdisj : ∀ v ∈ (univ : Finset I), ∀ v' ∈ (univ : Finset I), v ≠ v' →
      Disjoint (((C R).filter (fun e => var e = v)).powersetCard 2)
        (((C R).filter (fun e => var e = v')).powersetCard 2) := by
    intro v _ v' _ hne
    rw [disjoint_left]
    intro Q hQ hQ'
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hQ
    obtain ⟨hs', -⟩ := mem_powersetCard.mp hQ'
    obtain ⟨e, he⟩ : Q.Nonempty := card_pos.mp (by omega)
    exact hne ((mem_filter.mp (hs he)).2.symm.trans (mem_filter.mp (hs' he)).2)
  have hcard := card_biUnion hdisj
  simp only [card_powersetCard] at hcard
  have hle : ∑ v, (degOverN var C R v).choose 2 =
      ∑ v, (((C R).filter (fun e => var e = v)).card).choose 2 := rfl
  rw [hle, ← hcard]
  refine card_le_card ?_
  intro Q hQ
  obtain ⟨v, -, hQv⟩ := mem_biUnion.mp hQ
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hQv
  obtain ⟨e, he⟩ : Q.Nonempty := card_pos.mp (by omega)
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun x hx => (mem_filter.mp (hs hx)).1, hc⟩, v,
    mem_image.mpr ⟨e, he, (mem_filter.mp (hs he)).2⟩, fun x hx => (mem_filter.mp (hs hx)).2⟩

/-- The tail of `Deg` from (P1′). -/
theorem degOver_deg_tail (p : I → ℝ≥0) (hp : ∀ i, p i ≤ 1) (b μ t : ℝ) (hb : 0 < b)
    (ha : ∀ v, (∑ R ∈ A, ((degOverN var C R v).choose 2 : ℝ)) ≤ b)
    (hμ : ∑ v, (∑ R ∈ A, ((degOverN var C R v).choose 2 : ℝ)) * (p v : ℝ) ≤ μ)
    (ht : 0 < t) (hμt : μ ≤ t) :
    (((independentBits p hp).probability
      (fun ω => μ + t ≤ (degOverDeg var A C ω : ℝ)) : ℝ≥0) : ℝ) ≤
      Real.exp (-(3 * t) / (8 * b)) := by
  have h := bernsteinUpperSimple I p hp
    (fun v => ∑ R ∈ A, ((degOverN var C R v).choose 2 : ℝ)) b μ t hb
    (fun v => ⟨sum_nonneg (fun R _ => Nat.cast_nonneg _), ha v⟩) hμ ht hμt
  refine le_trans ?_ h
  have hmono : (independentBits p hp).probability
      (fun ω => μ + t ≤ (degOverDeg var A C ω : ℝ)) ≤
      (independentBits p hp).probability (fun ω => μ + t ≤
        wsum (fun v => ∑ R ∈ A, ((degOverN var C R v).choose 2 : ℝ)) ω) :=
    (independentBits p hp).probability_mono
      (fun ω (hω : μ + t ≤ (degOverDeg var A C ω : ℝ)) =>
        le_trans hω (degOver_deg_le var A C ω))
  exact_mod_cast hmono

/- ## 4. `Over` -/

omit [DecidableEq E] in
/-- The number of selected members of the family is `Over`. -/
theorem degOver_over_eq (ω : I → Bool) :
    ((degOverFam var A C).filter (fun x => x.2.image var ⊆ selectedByBits ω)).card =
      degOverOver var A C ω := by
  rw [card_filter, degOverFam, sum_sigma, degOverOver]
  refine sum_congr rfl (fun R _ => ?_)
  rw [← card_filter]
  congr 1
  ext Q
  simp only [mem_filter, mem_powersetCard, degOverTrue]
  constructor
  · rintro ⟨⟨⟨hs, hc⟩, hnm⟩, hsel⟩
    refine ⟨⟨fun e he => mem_filter.mpr ⟨hs he, ?_⟩, hc⟩, hnm⟩
    exact mem_selectedByBits_iff.mp (hsel (mem_image_of_mem _ he))
  · rintro ⟨⟨hs, hc⟩, hnm⟩
    refine ⟨⟨⟨fun e he => (mem_filter.mp (hs he)).1, hc⟩, hnm⟩, fun i hi => ?_⟩
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    exact mem_selectedByBits_iff.mpr (mem_filter.mp (hs he)).2

omit [Fintype I] in
/-- The multiplicity of a set of the family. -/
theorem degOver_mult (n₁ N : ℕ) (hn : ∀ R ∈ A, ∀ v, degOverN var C R v ≤ n₁)
    (hN : ∀ v, ∑ R ∈ A, degOverN var C R v ≤ N) (Xs : Finset I) :
    ((degOverFam var A C).filter (fun x => x.2.image var = Xs)).card ≤ N * n₁ := by
  rcases ((degOverFam var A C).filter (fun x => x.2.image var = Xs)).eq_empty_or_nonempty with
    h | ⟨x0, hx0⟩
  · rw [h]
    exact Nat.zero_le _
  obtain ⟨hx0m, hx0e⟩ := mem_filter.mp hx0
  obtain ⟨e0, e0', -, -, -, hQ0⟩ := degOver_proper var (mem_sigma.mp hx0m).2
  have hXs : Xs = {var e0, var e0'} := by
    rw [← hx0e, hQ0, image_insert, image_singleton]
  have hR : ∀ R ∈ A, ((((C R).powersetCard 2).filter
      (fun Q => ¬ ∃ v ∈ Q.image var, ∀ e ∈ Q, var e = v)).filter
      (fun Q => Q.image var = Xs)).card ≤ degOverN var C R (var e0) * n₁ := by
    intro R hRA
    have hsub : (((C R).powersetCard 2).filter
        (fun Q => ¬ ∃ v ∈ Q.image var, ∀ e ∈ Q, var e = v)).filter
        (fun Q => Q.image var = Xs) ⊆
        (((C R).filter (fun e => var e = var e0)) ×ˢ
          ((C R).filter (fun e => var e = var e0'))).image
          (fun ee => ({ee.1, ee.2} : Finset E)) := by
      intro Q hQ
      obtain ⟨hQp, hQe⟩ := mem_filter.mp hQ
      obtain ⟨e, e', he, he', hne, rfl⟩ := degOver_proper var hQp
      rw [image_insert, image_singleton, hXs] at hQe
      have h1 : var e ∈ ({var e0, var e0'} : Finset I) := by
        rw [← hQe]
        exact mem_insert_self _ _
      have h2 : var e' ∈ ({var e0, var e0'} : Finset I) := by
        rw [← hQe]
        exact mem_insert_of_mem (mem_singleton_self _)
      rw [mem_insert, mem_singleton] at h1 h2
      refine mem_image.mpr ?_
      rcases h1 with h1 | h1
      · have h2' : var e' = var e0' := by
          rcases h2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hne
          · exact h2
        exact ⟨(e, e'), mem_product.mpr
          ⟨mem_filter.mpr ⟨he, h1⟩, mem_filter.mpr ⟨he', h2'⟩⟩, rfl⟩
      · have h2' : var e' = var e0 := by
          rcases h2 with h2 | h2
          · exact h2
          · exact absurd (h1.trans h2.symm) hne
        exact ⟨(e', e), mem_product.mpr
          ⟨mem_filter.mpr ⟨he', h2'⟩, mem_filter.mpr ⟨he, h1⟩⟩, pair_comm _ _⟩
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_product]
    exact Nat.mul_le_mul_left _ (hn R hRA _)
  rw [card_filter, degOverFam, sum_sigma]
  calc ∑ R ∈ A, ∑ Q ∈ ((C R).powersetCard 2).filter
          (fun Q => ¬ ∃ v ∈ Q.image var, ∀ e ∈ Q, var e = v),
          (if Q.image var = Xs then 1 else 0)
      = ∑ R ∈ A, ((((C R).powersetCard 2).filter
          (fun Q => ¬ ∃ v ∈ Q.image var, ∀ e ∈ Q, var e = v)).filter
          (fun Q => Q.image var = Xs)).card :=
        sum_congr rfl (fun R _ => (card_filter _ _).symm)
    _ ≤ ∑ R ∈ A, degOverN var C R (var e0) * n₁ := sum_le_sum hR
    _ = (∑ R ∈ A, degOverN var C R (var e0)) * n₁ := (sum_mul _ _ _).symm
    _ ≤ N * n₁ := Nat.mul_le_mul_right _ (hN _)

omit [Fintype I] in
/-- `μ(∅) ≤ Σ_R σ_R²/2`. -/
theorem degOver_mu0 (p : I → ℝ≥0) :
    ∑ x ∈ degOverFam var A C, ∏ i ∈ x.2.image var, (p i : ℝ) ≤
      ∑ R ∈ A, (∑ e ∈ C R, (p (var e) : ℝ)) ^ 2 / 2 := by
  rw [degOverFam, sum_sigma]
  refine sum_le_sum (fun R _ => ?_)
  have h1 : ∑ Q ∈ ((C R).powersetCard 2).filter
        (fun Q => ¬ ∃ v ∈ Q.image var, ∀ e ∈ Q, var e = v), ∏ i ∈ Q.image var, (p i : ℝ) ≤
      ∑ Q ∈ (C R).powersetCard 2, ∏ e ∈ Q, (p (var e) : ℝ) := by
    calc ∑ Q ∈ ((C R).powersetCard 2).filter
          (fun Q => ¬ ∃ v ∈ Q.image var, ∀ e ∈ Q, var e = v), ∏ i ∈ Q.image var, (p i : ℝ)
        = ∑ Q ∈ ((C R).powersetCard 2).filter
          (fun Q => ¬ ∃ v ∈ Q.image var, ∀ e ∈ Q, var e = v), ∏ e ∈ Q, (p (var e) : ℝ) :=
          sum_congr rfl (fun Q hQ => by
            obtain ⟨e, e', -, -, hne, rfl⟩ := degOver_proper var hQ
            rw [image_insert, image_singleton, prod_pair hne,
              prod_pair (fun h => hne (congrArg var h))])
      _ ≤ ∑ Q ∈ (C R).powersetCard 2, ∏ e ∈ Q, (p (var e) : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun Q _ _ => prod_nonneg (fun e _ => NNReal.coe_nonneg _))
  have h2 := esymmW_le (fun e => (p (var e) : ℝ)) (fun e => NNReal.coe_nonneg _) (C R) 2
  rw [esymmW] at h2
  have h3 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [h3] at h2
  linarith

omit [Fintype I] in
/-- `μ({v}) ≤ N·σ`. -/
theorem degOver_mu1 (p : I → ℝ≥0) (v : I) (N : ℕ) (σ : ℝ)
    (hN : ∑ R ∈ A, degOverN var C R v ≤ N)
    (hσ : ∀ R ∈ A, ∑ e ∈ C R, (p (var e) : ℝ) ≤ σ) (hσ0 : 0 ≤ σ) :
    ∑ x ∈ (degOverFam var A C).filter (fun x => v ∈ x.2.image var),
      ∏ i ∈ x.2.image var \ {v}, (p i : ℝ) ≤ N * σ := by
  rw [sum_filter, degOverFam, sum_sigma]
  have hR : ∀ R ∈ A, ∑ Q ∈ ((C R).powersetCard 2).filter
        (fun Q => ¬ ∃ v ∈ Q.image var, ∀ e ∈ Q, var e = v),
        (if v ∈ Q.image var then ∏ i ∈ Q.image var \ {v}, (p i : ℝ) else 0) ≤
      (degOverN var C R v : ℝ) * σ := by
    intro R hRA
    rw [← sum_filter]
    have hg : ∀ Q : Finset E, 0 ≤ ∏ i ∈ Q.image var \ {v}, (p i : ℝ) :=
      fun Q => prod_nonneg (fun i _ => NNReal.coe_nonneg _)
    have hsub : (((C R).powersetCard 2).filter
        (fun Q => ¬ ∃ v ∈ Q.image var, ∀ e ∈ Q, var e = v)).filter
        (fun Q => v ∈ Q.image var) ⊆
        (((C R).filter (fun e => var e = v)) ×ˢ ((C R).filter (fun e => var e ≠ v))).image
          (fun ee => ({ee.1, ee.2} : Finset E)) := by
      intro Q hQ
      obtain ⟨hQp, hQv⟩ := mem_filter.mp hQ
      obtain ⟨e, e', he, he', hne, rfl⟩ := degOver_proper var hQp
      rw [image_insert, image_singleton, mem_insert, mem_singleton] at hQv
      refine mem_image.mpr ?_
      rcases hQv with h | h
      · exact ⟨(e, e'), mem_product.mpr ⟨mem_filter.mpr ⟨he, h.symm⟩,
          mem_filter.mpr ⟨he', fun h' => hne (h.symm.trans h'.symm)⟩⟩, rfl⟩
      · exact ⟨(e', e), mem_product.mpr ⟨mem_filter.mpr ⟨he', h.symm⟩,
          mem_filter.mpr ⟨he, fun h' => hne (h'.trans h)⟩⟩, pair_comm _ _⟩
    calc ∑ Q ∈ (((C R).powersetCard 2).filter
          (fun Q => ¬ ∃ v ∈ Q.image var, ∀ e ∈ Q, var e = v)).filter
          (fun Q => v ∈ Q.image var), ∏ i ∈ Q.image var \ {v}, (p i : ℝ)
        ≤ ∑ Q ∈ (((C R).filter (fun e => var e = v)) ×ˢ
            ((C R).filter (fun e => var e ≠ v))).image (fun ee => ({ee.1, ee.2} : Finset E)),
            ∏ i ∈ Q.image var \ {v}, (p i : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun Q _ _ => hg Q)
      _ ≤ ∑ ee ∈ ((C R).filter (fun e => var e = v)) ×ˢ ((C R).filter (fun e => var e ≠ v)),
            ∏ i ∈ ({ee.1, ee.2} : Finset E).image var \ {v}, (p i : ℝ) :=
          degOver_sum_image_le (fun Q : Finset E => ∏ i ∈ Q.image var \ {v}, (p i : ℝ)) hg _ _
      _ = ∑ ee ∈ ((C R).filter (fun e => var e = v)) ×ˢ ((C R).filter (fun e => var e ≠ v)),
            (p (var ee.2) : ℝ) :=
          sum_congr rfl (fun ee hee => by
            obtain ⟨h1, h2⟩ := mem_product.mp hee
            have h1' := (mem_filter.mp h1).2
            have h2' := (mem_filter.mp h2).2
            have hset : ({ee.1, ee.2} : Finset E).image var \ {v} = {var ee.2} := by
              rw [image_insert, image_singleton, h1']
              ext i
              simp only [mem_sdiff, mem_insert, mem_singleton]
              constructor
              · rintro ⟨h | h, hn⟩
                · exact absurd h hn
                · exact h
              · rintro rfl
                exact ⟨Or.inr rfl, h2'⟩
            rw [hset, prod_singleton])
      _ = ∑ e ∈ (C R).filter (fun e => var e = v),
            ∑ e' ∈ (C R).filter (fun e => var e ≠ v), (p (var e') : ℝ) := sum_product _ _ _
      _ ≤ ∑ _e ∈ (C R).filter (fun e => var e = v), σ :=
          sum_le_sum (fun e _ => (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => NNReal.coe_nonneg _)).trans (hσ R hRA))
      _ = (degOverN var C R v : ℝ) * σ := by rw [sum_const, nsmul_eq_mul, degOverN]
  calc ∑ R ∈ A, ∑ Q ∈ ((C R).powersetCard 2).filter
          (fun Q => ¬ ∃ v ∈ Q.image var, ∀ e ∈ Q, var e = v),
          (if v ∈ Q.image var then ∏ i ∈ Q.image var \ {v}, (p i : ℝ) else 0)
      ≤ ∑ R ∈ A, (degOverN var C R v : ℝ) * σ := sum_le_sum hR
    _ = ((∑ R ∈ A, degOverN var C R v : ℕ) : ℝ) * σ := by
        rw [← sum_mul]
        push_cast
        rfl
    _ ≤ N * σ := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hσ0

/-- The tail of `Over` from Lemma T (`i = 2`): `n₁` bounds the number of causes of one conflict
with one variable, `N` the number of pairs (conflict, cause) with one variable, `σ` the sum of
the probabilities of the causes of one conflict, `μ0` the sum of `σ_R²/2`. -/
theorem degOver_over_tail [DecidableEq ι] (p : I → ℝ≥0) (hp : ∀ i, p i ≤ 1) (n₁ N : ℕ) (σ μ0 s : ℝ)
    (hn : ∀ R ∈ A, ∀ v, degOverN var C R v ≤ n₁)
    (hN : ∀ v, ∑ R ∈ A, degOverN var C R v ≤ N)
    (hσ : ∀ R ∈ A, ∑ e ∈ C R, (p (var e) : ℝ) ≤ σ) (hσ0 : 0 ≤ σ)
    (hμ0 : ∑ R ∈ A, (∑ e ∈ C R, (p (var e) : ℝ)) ^ 2 / 2 ≤ μ0) (hs : 1 ≤ s) :
    (((independentBits p hp).probability (fun ω =>
      ((N * n₁ : ℕ) : ℝ) * 2 * (max (Real.exp 2 * μ0) s * max (Real.exp 2 * (N * σ)) s) <
        (degOverOver var A C ω : ℝ)) : ℝ≥0) : ℝ) ≤
      (1 + (Fintype.card I : ℝ)) * Real.exp (-s) := by
  have hcard : ∀ x ∈ degOverFam var A C, (x.2.image var).card = 2 := by
    intro x hx
    obtain ⟨e, e', -, -, hne, hQ⟩ := degOver_proper var (mem_sigma.mp hx).2
    rw [hQ, image_insert, image_singleton, card_pair hne]
  have hmu : ∀ T : Finset I, T.card < 2 →
      ∑ x ∈ (degOverFam var A C).filter (fun x => T ⊆ x.2.image var),
        ∏ i ∈ x.2.image var \ T, (p i : ℝ) ≤ (if T.card = 0 then μ0 else N * σ) := by
    intro T hT
    have hT' : T.card = 0 ∨ T.card = 1 := by omega
    rcases hT' with h0 | h1
    · have hT0 : T = ∅ := card_eq_zero.mp h0
      subst hT0
      rw [if_pos card_empty, filter_true_of_mem (fun x _ => empty_subset _)]
      simp only [sdiff_empty]
      exact (degOver_mu0 var A C p).trans hμ0
    · obtain ⟨v, rfl⟩ := card_eq_one.mp h1
      rw [if_neg (by simp)]
      simp only [singleton_subset_iff]
      exact degOver_mu1 var A C p v N σ (hN v) hσ hσ0
  have h := lemmaT I ((_ : ι) × Finset E) p hp (degOverFam var A C) (fun x => x.2.image var) 2
    (N * n₁) (fun l => if l = 0 then μ0 else N * σ) s (by norm_num) hcard
    (degOver_mult var A C n₁ N hn hN) hmu hs
  have hprod : ∏ l ∈ range 2, max (Real.exp 2 * (if l = 0 then μ0 else (N : ℝ) * σ)) s =
      max (Real.exp 2 * μ0) s * max (Real.exp 2 * (N * σ)) s := by
    rw [prod_range_succ, prod_range_one]
    simp
  have h3 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  refine le_trans (NNReal.coe_le_coe.mpr ((independentBits p hp).probability_mono
    (fun ω hω => ?_))) (h.trans (le_of_eq ?_))
  · rw [degOver_over_eq var A C ω, hprod, h3]
    exact hω
  · rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]

end Abstract

end STT
end Erdos1194Log
