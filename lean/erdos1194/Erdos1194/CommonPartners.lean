import Erdos1194.Transversal

/-!
# Erdős 1194, upper side: modules L2 and C4 (complete proofs, no `sorry`)

* `repBasics : RepBasics` — translation invariance of `rep`, `diffs`, `IsSidon`; symmetry of
  `diffs`; `|𝒟(X) ∩ (𝒟(X) + u)| ≤ r_X(u)`; `|𝒟(X)| = |X|(|X| - 1)` for Sidon sets.
* `phi0Codegree : Phi0Codegree` — `|Φ₀ ∩ (Φ₀ + u)| ≤ r_A(u) + 8N + 2`.
* `h0CommonPartners_of : H0Pairs → H0CommonPartners` — Lemma 3(f): two candidates without a common
  point have at most `16·n·K₀ + 4·|Φ₀|` common partners.

Reusable lemmas: the six parts of `RepBasics` under their own names, `neg_mem_Phi0`,
`good_singleton`, `class_ne_of_pair_mem_H0`, `exists_Phi0_of_pair_mem_H0`, `card_pt_le_two`.

Encoding of a point of a candidate: `off f b` is the offset of the point with index `b : Bool` in a
candidate of class `f` (`false`: the base point, `true`: the base point plus the class).
-/

namespace Erdos1194Log

open Finset

/- ## 1. `RepBasics` (module L2) -/

/-- `r` is invariant under translation of the set. -/
theorem rep_image_add (X : Finset ℤ) (t u : ℤ) :
    rep (X.image (fun x => x + t)) u = rep X u := by
  unfold rep
  symm
  refine Finset.card_bij' (fun q _ => ((q.1.1 + t, q.1.2 + t), (q.2.1 + t, q.2.2 + t)))
    (fun q _ => ((q.1.1 - t, q.1.2 - t), (q.2.1 - t, q.2.2 - t))) ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [mem_filter, mem_product, mem_offDiag, mem_image] at h ⊢
    obtain ⟨⟨⟨ha, hb, hab⟩, ⟨hc, hd, hcd⟩⟩, e⟩ := h
    exact ⟨⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, by omega⟩, ⟨⟨c, hc, rfl⟩, ⟨d, hd, rfl⟩, by omega⟩⟩,
      by omega⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [mem_filter, mem_product, mem_offDiag, mem_image] at h ⊢
    obtain ⟨⟨⟨⟨a', ha, rfl⟩, ⟨b', hb, rfl⟩, hab⟩, ⟨⟨c', hc, rfl⟩, ⟨d', hd, rfl⟩, hcd⟩⟩, e⟩ := h
    have e1 : a' + t - t = a' := by omega
    have e2 : b' + t - t = b' := by omega
    have e3 : c' + t - t = c' := by omega
    have e4 : d' + t - t = d' := by omega
    rw [e1, e2, e3, e4]
    exact ⟨⟨⟨ha, hb, by omega⟩, ⟨hc, hd, by omega⟩⟩, by omega⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> dsimp only <;> omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> dsimp only <;> omega

/-- `𝒟` is invariant under translation of the set. -/
theorem diffs_image_add (X : Finset ℤ) (t : ℤ) : diffs (X.image (fun x => x + t)) = diffs X := by
  ext x
  rw [mem_diffs, mem_diffs]
  constructor
  · rintro ⟨a, ha, b, hb, hab, e⟩
    obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
    exact ⟨a', ha', b', hb', by omega, by omega⟩
  · rintro ⟨a, ha, b, hb, hab, e⟩
    exact ⟨a + t, mem_image.mpr ⟨a, ha, rfl⟩, b + t, mem_image.mpr ⟨b, hb, rfl⟩, by omega,
      by omega⟩

/-- A translate of a Sidon set is a Sidon set. -/
theorem IsSidon.image_add {X : Finset ℤ} (h : IsSidon X) (t : ℤ) :
    IsSidon (X.image (fun x => x + t)) := by
  intro a ha b hb c hc d hd e
  obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
  obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
  obtain ⟨c', hc', rfl⟩ := mem_image.mp hc
  obtain ⟨d', hd', rfl⟩ := mem_image.mp hd
  have h1 := h a' ha' b' hb' c' hc' d' hd' (by omega)
  omega

/-- `|𝒟(X) ∩ (𝒟(X) + u)| ≤ r_X(u)` (no Sidon hypothesis). -/
theorem card_diffs_inter_le_rep (X : Finset ℤ) (u : ℤ) :
    (diffs X ∩ (diffs X).image (fun x => x + u)).card ≤ rep X u := by
  unfold rep
  refine (card_le_card ?_).trans
    (card_image_le (f := fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1.1 - q.1.2))
  intro x hx
  rw [mem_inter, mem_image] at hx
  obtain ⟨h1, y, hy, rfl⟩ := hx
  obtain ⟨a, ha, b, hb, hab, e1⟩ := mem_diffs.mp h1
  obtain ⟨c, hc, d, hd, hcd, e2⟩ := mem_diffs.mp hy
  rw [mem_image]
  refine ⟨((a, b), (c, d)), ?_, e1⟩
  rw [mem_filter, mem_product, mem_offDiag, mem_offDiag]
  exact ⟨⟨⟨ha, hb, hab⟩, ⟨hc, hd, hcd⟩⟩, show (a - b) - (c - d) = u by omega⟩

/-- A Sidon set with `k` elements has `k (k - 1)` differences. -/
theorem card_diffs_of_isSidon {X : Finset ℤ} (h : IsSidon X) :
    (diffs X).card = X.card * (X.card - 1) := by
  have hinj : Set.InjOn (fun p : ℤ × ℤ => p.1 - p.2) (X.offDiag : Set (ℤ × ℤ)) := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd e
    rw [mem_coe, mem_offDiag] at hab hcd
    have e' : a - b = c - d := e
    rcases h a hab.1 b hab.2.1 c hcd.1 d hcd.2.1 (by omega) with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact absurd h1 hab.2.2
    · rw [h1, h2]
  unfold diffs
  rw [card_image_of_injOn hinj, offDiag_card, Nat.mul_sub_one]

/-- Module L2. -/
theorem repBasics : RepBasics :=
  ⟨rep_image_add, diffs_image_add, fun _ t h => h.image_add t, fun _ _ h => neg_mem_diffs h,
    card_diffs_inter_le_rep, fun _ h => card_diffs_of_isSidon h⟩

/- ## 2. `Phi0Codegree` (module C4, second part) -/

/-- Module C4: `|Φ₀ ∩ (Φ₀ + u)| ≤ r_A(u) + 8N + 2`.  (The hypothesis `u ≠ 0` is not used.) -/
theorem phi0Codegree : Phi0Codegree := by
  intro D u _
  have hJ : (Finset.Icc (-(2 * (D.N : ℤ))) (2 * D.N)).card = 4 * D.N + 1 := by
    rw [Int.card_Icc]
    omega
  have hsub : D.Phi0 ∩ D.Phi0.image (fun x => x + u) ⊆
      (diffs D.A ∩ (diffs D.A).image (fun x => x + u)) ∪
        (Finset.Icc (-(2 * (D.N : ℤ))) (2 * D.N) ∪
          (Finset.Icc (-(2 * (D.N : ℤ))) (2 * D.N)).image (fun x => x + u)) := by
    intro x hx
    unfold StageData.Phi0 at hx
    rw [mem_inter, mem_image] at hx
    obtain ⟨h1, y, h2, rfl⟩ := hx
    rw [mem_union] at h1 h2
    rw [mem_union, mem_union, mem_inter]
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact Or.inl ⟨h1, mem_image.mpr ⟨y, h2, rfl⟩⟩
      · exact Or.inr (Or.inr (mem_image.mpr ⟨y, h2, rfl⟩))
    · exact Or.inr (Or.inl h1)
  have h1 := card_le_card hsub
  have h2 := card_union_le (diffs D.A ∩ (diffs D.A).image (fun x => x + u))
    (Finset.Icc (-(2 * (D.N : ℤ))) (2 * D.N) ∪
      (Finset.Icc (-(2 * (D.N : ℤ))) (2 * D.N)).image (fun x => x + u))
  have h3 := card_union_le (Finset.Icc (-(2 * (D.N : ℤ))) (2 * D.N))
    ((Finset.Icc (-(2 * (D.N : ℤ))) (2 * D.N)).image (fun x => x + u))
  have h4 : ((Finset.Icc (-(2 * (D.N : ℤ))) (2 * D.N)).image (fun x => x + u)).card ≤
      (Finset.Icc (-(2 * (D.N : ℤ))) (2 * D.N)).card := card_image_le
  have h5 := card_diffs_inter_le_rep D.A u
  omega

/- ## 3. `H0CommonPartners` (module C4, first part; Lemma 3(f)) -/

/-- A set with one candidate is good. -/
theorem good_singleton (Φ : Finset ℤ) (c : ℤ × ℤ) : Good Φ {c} := by
  constructor
  · intro a ha b hb hne
    rw [mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hne
  · intro a ha b hb e he f hf h
    have hp : pts {c} = pt c := by
      unfold pts
      exact Finset.singleton_biUnion
    rw [hp, mem_pt] at ha hb he hf
    omega

/-- A candidate has at most two points. -/
theorem card_pt_le_two (c : ℤ × ℤ) : (pt c).card ≤ 2 := by
  unfold pt
  exact Finset.card_le_two

/-- The two members of a pair of `H₀` have different classes. -/
theorem class_ne_of_pair_mem_H0 (D : StageData) {c c' : ℤ × ℤ}
    (h : ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0) : c.1 ≠ c'.1 := by
  intro he
  unfold StageData.H0 at h
  rw [mem_filter] at h
  obtain ⟨-, ⟨hDC, hng⟩, -⟩ := h
  have hcc : c = c' :=
    hDC c (mem_insert_self _ _) c' (mem_insert_of_mem (mem_singleton_self _)) he
  apply hng
  rw [hcc, Finset.pair_eq_singleton]
  exact good_singleton _ _

/-- A pair of `H₀` has a cross difference in `Φ₀` (from the first item of `H0Pairs`). -/
theorem exists_Phi0_of_pair_mem_H0 (hP : H0Pairs) (D : StageData) (hCR : D.ClassRange)
    {c c' : ℤ × ℤ} (hc : c ∈ D.Cand) (hc' : c' ∈ D.Cand)
    (h : ({c, c'} : Finset (ℤ × ℤ)) ∈ D.H0) :
    ∃ x ∈ pt c, ∃ x' ∈ pt c', x' - x ∈ D.Phi0 := by
  have hne := class_ne_of_pair_mem_H0 D h
  have hg := ((hP D hCR).1 c hc c' hc' hne).mp h
  unfold G1 at hg
  push Not at hg
  obtain ⟨e, he, e', he', hee, x, hx, x', hx', hmem⟩ := hg
  rw [mem_insert, mem_singleton] at he he'
  rcases he with he | he <;> rcases he' with he' | he'
  · exact absurd (he.trans he'.symm) hee
  · rw [he] at hx
    rw [he'] at hx'
    refine ⟨x, hx, x', hx', ?_⟩
    have := neg_mem_Phi0 D hmem
    rwa [neg_sub] at this
  · rw [he] at hx
    rw [he'] at hx'
    exact ⟨x', hx', x, hx, hmem⟩
  · exact absurd (he.trans he'.symm) hee

/-- The offset of the point with index `b` in a candidate of class `f`. -/
def off (f : ℤ) (b : Bool) : ℤ := if b then f else 0

theorem off_eq (f : ℤ) (b : Bool) : off f b = 0 ∨ off f b = f := by
  unfold off
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem mem_pt_off {c : ℤ × ℤ} {x : ℤ} (h : x ∈ pt c) : ∃ b : Bool, x = c.2 + off c.1 b := by
  rcases mem_pt.mp h with h | h
  · exact ⟨false, by simp [off, h]⟩
  · exact ⟨true, by simp [off, h]⟩

/-- The shift `u = (x₂ - x₁) - (j₂ - j₁)` of the tuple `(f, x₁, x₂, b₁, b₂)`. -/
def cpShift (q : ℤ × ℤ × ℤ × Bool × Bool) : ℤ :=
  (q.2.2.1 - q.2.1) - (off q.1 q.2.2.2.2 - off q.1 q.2.2.2.1)

/-- Module C4, Lemma 3(f). -/
theorem h0CommonPartners_of (hP : H0Pairs) : H0CommonPartners := by
  intro D hCR K₀ hK c₁ hc₁ c₂ hc₂ hdisj
  obtain ⟨T, hT⟩ : ∃ T : Finset (ℤ × ℤ × ℤ × Bool × Bool), T =
      (D.I ×ˢ pt c₁ ×ˢ pt c₂ ×ˢ (univ : Finset (Bool × Bool))).filter
        (fun q => cpShift q ≠ 0) := ⟨_, rfl⟩
  obtain ⟨U₁, hU₁⟩ : ∃ U₁ : Finset (ℤ × ℤ), U₁ = T.biUnion (fun q =>
      (D.Phi0 ∩ D.Phi0.image (fun x => x + cpShift q)).image
        (fun φ => (q.1, φ - off q.1 q.2.2.2.1 + q.2.1))) := ⟨_, rfl⟩
  obtain ⟨U₂, hU₂⟩ : ∃ U₂ : Finset (ℤ × ℤ), U₂ = (pt c₁ ×ˢ pt c₂).biUnion (fun p =>
      D.Phi0.image (fun φ => (max (p.2 - p.1) (p.1 - p.2), φ + min p.1 p.2))) := ⟨_, rfl⟩
  have hsub : D.Cand.filter (fun c₃ => ({c₁, c₃} : Finset (ℤ × ℤ)) ∈ D.H0 ∧
      ({c₂, c₃} : Finset (ℤ × ℤ)) ∈ D.H0) ⊆ U₁ ∪ U₂ := by
    intro c₃ h3
    rw [mem_filter] at h3
    obtain ⟨hc₃, h13, h23⟩ := h3
    obtain ⟨x₁, hx₁, y₁, hy₁, hm₁⟩ := exists_Phi0_of_pair_mem_H0 hP D hCR hc₁ hc₃ h13
    obtain ⟨x₂, hx₂, y₂, hy₂, hm₂⟩ := exists_Phi0_of_pair_mem_H0 hP D hCR hc₂ hc₃ h23
    obtain ⟨b₁, hb₁⟩ := mem_pt_off hy₁
    obtain ⟨b₂, hb₂⟩ := mem_pt_off hy₂
    have hf : c₃.1 ∈ D.I := by
      unfold StageData.Cand at hc₃
      exact (mem_product.mp hc₃).1
    have hfpos := (hCR _ hf).1
    have hx12 : x₁ ≠ x₂ := by
      intro h
      rw [← h] at hx₂
      exact Finset.disjoint_left.mp hdisj hx₁ hx₂
    have hshift : cpShift (c₃.1, x₁, x₂, b₁, b₂) =
        (x₂ - x₁) - (off c₃.1 b₂ - off c₃.1 b₁) := rfl
    by_cases hu : cpShift (c₃.1, x₁, x₂, b₁, b₂) = 0
    · apply mem_union_right
      rw [hU₂, mem_biUnion]
      refine ⟨(x₁, x₂), mem_product.mpr ⟨hx₁, hx₂⟩, ?_⟩
      rw [mem_image]
      rw [hshift] at hu
      rcases off_eq c₃.1 b₁ with h1 | h1 <;> rcases off_eq c₃.1 b₂ with h2 | h2
      · omega
      · exact ⟨y₁ - x₁, hm₁, Prod.ext (show max (x₂ - x₁) (x₁ - x₂) = c₃.1 by omega)
          (show y₁ - x₁ + min x₁ x₂ = c₃.2 by omega)⟩
      · exact ⟨y₂ - x₂, hm₂, Prod.ext (show max (x₂ - x₁) (x₁ - x₂) = c₃.1 by omega)
          (show y₂ - x₂ + min x₁ x₂ = c₃.2 by omega)⟩
      · omega
    · apply mem_union_left
      rw [hU₁, mem_biUnion]
      refine ⟨(c₃.1, x₁, x₂, b₁, b₂), ?_, ?_⟩
      · rw [hT, mem_filter]
        exact ⟨mem_product.mpr ⟨hf, mem_product.mpr ⟨hx₁, mem_product.mpr ⟨hx₂, mem_univ _⟩⟩⟩,
          hu⟩
      · rw [mem_image]
        refine ⟨y₁ - x₁, mem_inter.mpr ⟨hm₁, mem_image.mpr ⟨y₂ - x₂, hm₂, ?_⟩⟩, ?_⟩
        · show y₂ - x₂ + cpShift (c₃.1, x₁, x₂, b₁, b₂) = y₁ - x₁
          rw [hshift]
          omega
        · exact Prod.ext rfl (show y₁ - x₁ - off c₃.1 b₁ + x₁ = c₃.2 by omega)
  have hTc : T.card ≤ 16 * D.n := by
    rw [hT]
    refine (card_filter_le _ _).trans ?_
    rw [card_product, card_product, card_product]
    have h4 : (univ : Finset (Bool × Bool)).card = 4 := by decide
    rw [h4]
    unfold StageData.n
    calc D.I.card * ((pt c₁).card * ((pt c₂).card * 4))
        ≤ D.I.card * (2 * (2 * 4)) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul (card_pt_le_two c₁) (Nat.mul_le_mul_right _ (card_pt_le_two c₂)))
      _ = 16 * D.I.card := by ring
  have hU₁c : U₁.card ≤ T.card * K₀ := by
    rw [hU₁]
    refine card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ K₀ ?_).trans (le_of_eq (smul_eq_mul _ _))
    intro q hq
    rw [hT, mem_filter] at hq
    exact card_image_le.trans (hK _ hq.2)
  have hU₂c : U₂.card ≤ 4 * D.Phi0.card := by
    rw [hU₂]
    refine card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ D.Phi0.card ?_).trans ?_
    · intro p _
      exact card_image_le
    · rw [smul_eq_mul, card_product]
      exact Nat.mul_le_mul_right _
        (Nat.mul_le_mul (card_pt_le_two c₁) (card_pt_le_two c₂))
  calc (D.Cand.filter (fun c₃ => ({c₁, c₃} : Finset (ℤ × ℤ)) ∈ D.H0 ∧
        ({c₂, c₃} : Finset (ℤ × ℤ)) ∈ D.H0)).card
      ≤ (U₁ ∪ U₂).card := card_le_card hsub
    _ ≤ U₁.card + U₂.card := card_union_le _ _
    _ ≤ T.card * K₀ + 4 * D.Phi0.card := Nat.add_le_add hU₁c hU₂c
    _ ≤ 16 * D.n * K₀ + 4 * D.Phi0.card :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hTc) _

end Erdos1194Log
