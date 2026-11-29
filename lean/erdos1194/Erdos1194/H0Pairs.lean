import Erdos1194.H0Structure

/-!
# Erdős 1194, upper side: module C1, second part: Lemma 3(b) (complete proof, no `sorry`)

A pair of candidates of distinct classes is a member of `H₀` if and only if (g1) fails for it.
A candidate has at most `4·|Φ₀|` partners in one class, and lies in at most `4·n·|Φ₀|` pairs of `H₀`.

Reusable lemmas: `neg_mem_Phi0`, `mem_Phi0_of_le`, `four_point_sidon`, `mem_pts_pair`,
`good_of_card_le_one`, `isSidon_pts_pair`, `pair_mem_H0_iff`, `fst_ne_of_pair_mem_H0`,
`partner_base`, `partners_card_le`, `pairs_through_card_le`.
-/

namespace Erdos1194Log

open Finset

/-- The core of Lemma 3(b), for integers.  The points `z, z + d` and `y, y + e` with `d ≠ e`,
`1 ≤ d, e ≤ M` satisfy the Sidon relation only trivially, if the four cross differences are outside
`[-M, M]`. -/
theorem four_point_sidon {M d e z y : ℤ} (hd1 : 1 ≤ d) (hd2 : d ≤ M) (he1 : 1 ≤ e) (he2 : e ≤ M)
    (hde : d ≠ e)
    (h1 : z - y < -M ∨ M < z - y) (h2 : z - (y + e) < -M ∨ M < z - (y + e))
    (h3 : z + d - y < -M ∨ M < z + d - y) (h4 : z + d - (y + e) < -M ∨ M < z + d - (y + e))
    (a b c f : ℤ)
    (ha : a = z ∨ a = z + d ∨ a = y ∨ a = y + e) (hb : b = z ∨ b = z + d ∨ b = y ∨ b = y + e)
    (hc : c = z ∨ c = z + d ∨ c = y ∨ c = y + e) (hf : f = z ∨ f = z + d ∨ f = y ∨ f = y + e)
    (h : a + f = b + c) : (a = b ∧ c = f) ∨ (a = c ∧ b = f) := by
  -- the four cross differences have the same sign
  have hs : z + d - y < -M ∨ M < z - (y + e) := by omega
  rcases hs with hs | hs
  · rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
      rcases hc with hc | hc | hc | hc <;> rcases hf with hf | hf | hf | hf <;> omega
  · rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
      rcases hc with hc | hc | hc | hc <;> rcases hf with hf | hf | hf | hf <;> omega

/-- The points of a pair of candidates. -/
theorem mem_pts_pair {c c' : ℤ × ℤ} {x : ℤ} (h : x ∈ pts {c, c'}) :
    x = c.2 ∨ x = c.2 + c.1 ∨ x = c'.2 ∨ x = c'.2 + c'.1 := by
  obtain ⟨a, ha, hx⟩ := mem_pts.mp h
  rw [mem_insert, mem_singleton] at ha
  rw [mem_pt] at hx
  rcases ha with ha | ha
  · rw [ha] at hx
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
  · rw [ha] at hx
    rcases hx with hx | hx
    · exact Or.inr (Or.inr (Or.inl hx))
    · exact Or.inr (Or.inr (Or.inr hx))

/-- A set with at most one candidate is good. -/
theorem good_of_card_le_one (Φ : Finset ℤ) {S : Finset (ℤ × ℤ)} (h : S.card ≤ 1) : Good Φ S := by
  rw [Finset.card_le_one] at h
  constructor
  · intro c hc c' hc' hne
    exact absurd (h c hc c' hc') hne
  · intro a ha b hb e he f hf hrel
    obtain ⟨ca, hca, ha'⟩ := mem_pts.mp ha
    obtain ⟨cb, hcb, hb'⟩ := mem_pts.mp hb
    obtain ⟨ce, hce, he'⟩ := mem_pts.mp he
    obtain ⟨cf, hcf, hf'⟩ := mem_pts.mp hf
    rw [h cb hcb ca hca] at hb'
    rw [h ce hce ca hca] at he'
    rw [h cf hcf ca hca] at hf'
    rw [mem_pt] at ha' hb' he' hf'
    omega

/-- Lemma 3(b), core: a pair of distinct classes in `[1, 2N]` with (g1) satisfies (g2). -/
theorem isSidon_pts_pair (D : StageData) (hI : D.ClassRange) {c c' : ℤ × ℤ} (hc : c.1 ∈ D.I)
    (hc' : c'.1 ∈ D.I) (hne : c.1 ≠ c'.1) (hg : G1 D.Phi0 {c, c'}) : IsSidon (pts {c, c'}) := by
  have hcc : c ≠ c' := fun h => hne (by rw [h])
  have key : ∀ x ∈ pt c, ∀ x' ∈ pt c',
      x - x' < -(2 * (D.N : ℤ)) ∨ 2 * (D.N : ℤ) < x - x' := by
    intro x hx x' hx'
    by_contra hcon
    exact hg c (by simp) c' (by simp) hcc x hx x' hx'
      (mem_Phi0_of_le D (by omega) (by omega))
  have h1 := key c.2 (mem_pt.mpr (Or.inl rfl)) c'.2 (mem_pt.mpr (Or.inl rfl))
  have h2 := key c.2 (mem_pt.mpr (Or.inl rfl)) (c'.2 + c'.1) (mem_pt.mpr (Or.inr rfl))
  have h3 := key (c.2 + c.1) (mem_pt.mpr (Or.inr rfl)) c'.2 (mem_pt.mpr (Or.inl rfl))
  have h4 := key (c.2 + c.1) (mem_pt.mpr (Or.inr rfl)) (c'.2 + c'.1) (mem_pt.mpr (Or.inr rfl))
  intro a ha b hb e he f hf hrel
  exact four_point_sidon (hI c.1 hc).1 (hI c.1 hc).2 (hI c'.1 hc').1 (hI c'.1 hc').2 hne
    h1 h2 h3 h4 a b e f (mem_pts_pair ha) (mem_pts_pair hb) (mem_pts_pair he) (mem_pts_pair hf)
    hrel

/-- The class of a candidate is a member of `I`. -/
theorem fst_mem_of_mem_Cand (D : StageData) {c : ℤ × ℤ} (hc : c ∈ D.Cand) : c.1 ∈ D.I := by
  unfold StageData.Cand at hc
  exact (mem_product.mp hc).1

/-- Lemma 3(b), first statement. -/
theorem pair_mem_H0_iff (D : StageData) (hI : D.ClassRange) {c c' : ℤ × ℤ} (hc : c ∈ D.Cand)
    (hc' : c' ∈ D.Cand) (hne : c.1 ≠ c'.1) :
    ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0 ↔ ¬ G1 D.Phi0 {c, c'} := by
  unfold StageData.H0
  rw [mem_filter, mem_powerset]
  constructor
  · rintro ⟨-, ⟨-, hng⟩, -⟩ hg
    exact hng ⟨hg, isSidon_pts_pair D hI (fst_mem_of_mem_Cand D hc) (fst_mem_of_mem_Cand D hc')
      hne hg⟩
  · intro hng
    refine ⟨?_, ⟨?_, fun hg => hng hg.1⟩, ?_⟩
    · intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx <;> rw [hx] <;> assumption
    · intro a ha b hb hab
      rw [mem_insert, mem_singleton] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · rw [ha, hb]
      · rw [ha, hb] at hab
        exact absurd hab hne
      · rw [ha, hb] at hab
        exact absurd hab.symm hne
      · rw [ha, hb]
    · intro T hT
      refine good_of_card_le_one _ ?_
      have h1 := card_lt_card (mem_ssubsets.mp hT)
      have h2 := Finset.card_le_two (a := c) (b := c')
      omega

/-- A pair that is a member of `H₀` has two distinct classes. -/
theorem fst_ne_of_pair_mem_H0 (D : StageData) {c c' : ℤ × ℤ}
    (h : ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0) : c.1 ≠ c'.1 := by
  intro heq
  obtain ⟨h2, -, hDC⟩ := h0Structure D _ h
  have hcc : c = c' := hDC c (by simp) c' (by simp) heq
  rw [hcc, Finset.pair_eq_singleton, card_singleton] at h2
  omega

/-- The base point of a partner `c'` of `c`: `c'.2 = φ + c.2 + j - j'` with `φ ∈ Φ₀`,
`j ∈ {0, d(c)}`, `j' ∈ {0, d(c')}`. -/
theorem partner_base (D : StageData) (hI : D.ClassRange) {c c' : ℤ × ℤ} (hc : c ∈ D.Cand)
    (hc' : c' ∈ D.Cand) (h : ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0) :
    ∃ φ ∈ D.Phi0, ∃ j ∈ ({0, c.1} : Finset ℤ), ∃ j' ∈ ({0, c'.1} : Finset ℤ),
      c'.2 = φ + c.2 + j - j' := by
  have hne := fst_ne_of_pair_mem_H0 D h
  have hng := (pair_mem_H0_iff D hI hc hc' hne).mp h
  have key : ∃ x ∈ pt c, ∃ x' ∈ pt c', x' - x ∈ D.Phi0 := by
    by_contra hcon
    apply hng
    intro a ha b hb hab x hx x' hx' hφ
    rw [mem_insert, mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hab (ha.trans hb.symm)
    · rw [ha] at hx
      rw [hb] at hx'
      have h5 := neg_mem_Phi0 D hφ
      rw [neg_sub] at h5
      exact hcon ⟨x, hx, x', hx', h5⟩
    · rw [ha] at hx
      rw [hb] at hx'
      exact hcon ⟨x', hx', x, hx, hφ⟩
    · exact hab (ha.trans hb.symm)
  obtain ⟨x, hx, x', hx', hφ⟩ := key
  rw [mem_pt] at hx hx'
  refine ⟨x' - x, hφ, ?_⟩
  rcases hx with hx | hx <;> rcases hx' with hx' | hx'
  · exact ⟨0, by simp, 0, by simp, by omega⟩
  · exact ⟨0, by simp, c'.1, by simp, by omega⟩
  · exact ⟨c.1, by simp, 0, by simp, by omega⟩
  · exact ⟨c.1, by simp, c'.1, by simp, by omega⟩

/-- Lemma 3(b), second statement: at most `4·|Φ₀|` partners in one class. -/
theorem partners_card_le (D : StageData) (hI : D.ClassRange) {c : ℤ × ℤ} (hc : c ∈ D.Cand)
    (f : ℤ) :
    (D.Cand.filter (fun c' => c'.1 = f ∧ ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0)).card ≤
      4 * D.Phi0.card := by
  have hsub : D.Cand.filter (fun c' => c'.1 = f ∧ ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0) ⊆
      (D.Phi0 ×ˢ (({0, c.1} : Finset ℤ) ×ˢ ({0, f} : Finset ℤ))).image
        (fun q => (f, q.1 + c.2 + q.2.1 - q.2.2)) := by
    intro c' h
    rw [mem_filter] at h
    obtain ⟨hc', hf, hH⟩ := h
    obtain ⟨φ, hφ, j, hj, j', hj', e⟩ := partner_base D hI hc hc' hH
    rw [hf] at hj'
    rw [mem_image]
    refine ⟨(φ, j, j'), ?_, ?_⟩
    · rw [mem_product, mem_product]
      exact ⟨hφ, hj, hj'⟩
    · exact Prod.ext hf.symm e.symm
  calc (D.Cand.filter (fun c' => c'.1 = f ∧ ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0)).card
      ≤ ((D.Phi0 ×ˢ (({0, c.1} : Finset ℤ) ×ˢ ({0, f} : Finset ℤ))).image
        (fun q => (f, q.1 + c.2 + q.2.1 - q.2.2))).card := card_le_card hsub
    _ ≤ (D.Phi0 ×ˢ (({0, c.1} : Finset ℤ) ×ˢ ({0, f} : Finset ℤ))).card := card_image_le
    _ = D.Phi0.card * (({0, c.1} : Finset ℤ).card * ({0, f} : Finset ℤ).card) := by
        rw [card_product, card_product]
    _ ≤ D.Phi0.card * (2 * 2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul Finset.card_le_two Finset.card_le_two)
    _ = 4 * D.Phi0.card := by ring

/-- Lemma 3(b), third statement: at most `4·n·|Φ₀|` pairs of `H₀` through a candidate. -/
theorem pairs_through_card_le (D : StageData) (hI : D.ClassRange) {c : ℤ × ℤ}
    (hc : c ∈ D.Cand) :
    (D.H0.filter (fun R => c ∈ R ∧ R.card = 2)).card ≤ 4 * D.n * D.Phi0.card := by
  have h1 : D.H0.filter (fun R => c ∈ R ∧ R.card = 2) ⊆
      (D.Cand.filter (fun c' => ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0)).image
        (fun c' => ({c, c'} : Finset (ℤ × ℤ))) := by
    intro R hR
    rw [mem_filter] at hR
    obtain ⟨hRH, hcR, hcard⟩ := hR
    obtain ⟨x, y, -, rfl⟩ := Finset.card_eq_two.mp hcard
    have hsub : ({x, y} : Finset (ℤ × ℤ)) ⊆ D.Cand := by
      have h := hRH
      unfold StageData.H0 at h
      exact mem_powerset.mp (mem_filter.mp h).1
    rw [mem_insert, mem_singleton] at hcR
    rw [mem_image]
    rcases hcR with h | h
    · refine ⟨y, mem_filter.mpr ⟨hsub (by simp), ?_⟩, ?_⟩
      · rw [h]
        exact hRH
      · show ({c, y} : Finset (ℤ × ℤ)) = {x, y}
        rw [h]
    · refine ⟨x, mem_filter.mpr ⟨hsub (by simp), ?_⟩, ?_⟩
      · rw [h, Finset.pair_comm]
        exact hRH
      · show ({c, x} : Finset (ℤ × ℤ)) = {x, y}
        rw [h, Finset.pair_comm]
  have h2 : D.Cand.filter (fun c' => ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0) ⊆
      D.I.biUnion (fun f => D.Cand.filter
        (fun c' => c'.1 = f ∧ ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0)) := by
    intro c' h
    rw [mem_filter] at h
    rw [mem_biUnion]
    exact ⟨c'.1, fst_mem_of_mem_Cand D h.1, mem_filter.mpr ⟨h.1, rfl, h.2⟩⟩
  calc (D.H0.filter (fun R => c ∈ R ∧ R.card = 2)).card
      ≤ ((D.Cand.filter (fun c' => ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0)).image
        (fun c' => ({c, c'} : Finset (ℤ × ℤ)))).card := card_le_card h1
    _ ≤ (D.Cand.filter (fun c' => ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0)).card := card_image_le
    _ ≤ (D.I.biUnion (fun f => D.Cand.filter
        (fun c' => c'.1 = f ∧ ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0))).card := card_le_card h2
    _ ≤ ∑ f ∈ D.I, (D.Cand.filter
        (fun c' => c'.1 = f ∧ ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0)).card := card_biUnion_le
    _ ≤ D.I.card • (4 * D.Phi0.card) :=
        Finset.sum_le_card_nsmul _ _ _ (fun f _ => partners_card_le D hI hc f)
    _ = 4 * D.n * D.Phi0.card := by
        unfold StageData.n
        rw [smul_eq_mul]
        ring

/-- Module C1, Lemma 3(b). -/
theorem h0Pairs : H0Pairs := by
  intro D hI
  exact ⟨fun c hc c' hc' hne => pair_mem_H0_iff D hI hc hc' hne,
    fun c hc f => partners_card_le D hI hc f, fun c hc => pairs_through_card_le D hI hc⟩

end Erdos1194Log
