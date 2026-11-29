import Erdos1194.STT.Assembly

/-!
# Erdős 1194, upper side: Lemma D3 and Lemma R0 (STT_PROOF §3.3, §5.3)

* `localBounds : STT.LocalBounds` (Lemma D3): the bounds (K2), (K3), (K4) for the live conflicts
  of a state follow from (Q2), (Q3), (Q4) of the trimmed system, because `𝓡 ⊆ conf` and
  `𝓛 ⊆ cand`.  The second part of (K3) is a covering argument: a conflict has at most one
  member in a class.
* `roundDeterministic : STT.RoundDeterministic` (Lemma R0): the structure, (J1), (J2) of a new
  state, `𝓡′ ⊆ 𝓡`, `res′ R = res R ∖ M′`, and the degree inequality (c).

Reusable lemmas (namespace `Erdos1194Log.STT.State`, prefix `det_`):
`det_mem_L_cl`, `det_listed_cl`, `det_listed_subset_cand`, `det_listed_notMem_M`,
`det_Sel_subset`, `det_Mnew_subset_Sel`, `det_Mnew_subset_listed`, `det_Mnew_not_blocked`,
`det_M_next` (`M′ = M ∪ Mnew`), `det_res_next`, `det_listed_next`, `det_struct_next`,
`det_live_next`, `det_J1_next`, `det_J2_next`, `det_degree_next`.
-/

namespace Erdos1194Log
namespace STT

open Finset

variable {V K : Type} [DecidableEq V] [DecidableEq K]

namespace State

variable (S : StarSystem V K) (X : State V K)

/- ## 1. Lists, listed candidates and `M` -/

theorem det_mem_res {R : Finset V} {x : V} : x ∈ X.res S R ↔ x ∈ R ∧ x ∉ X.M S := mem_sdiff

/-- A candidate of the list of an unserved class `f` has the class `f` and is a candidate. -/
theorem det_mem_L_cl (hX : X.Struct S) {c : V} {f : K} (hf : f ∈ X.U) (hc : c ∈ X.L f) :
    S.cl c = f ∧ c ∈ S.cand := by
  have h : c ∈ S.cand ∧ S.cl c = f := mem_filter.mp ((hX.2.2 f hf).1 hc)
  exact ⟨h.2, h.1⟩

/-- A listed candidate is in the list of its own class, and this class is unserved. -/
theorem det_listed_cl (hX : X.Struct S) {c : V} (hc : c ∈ X.listed) :
    S.cl c ∈ X.U ∧ c ∈ X.L (S.cl c) ∧ c ∈ S.cand := by
  obtain ⟨f, hf, hcf⟩ := mem_biUnion.mp hc
  obtain ⟨h1, h2⟩ := X.det_mem_L_cl S hX hf hcf
  rw [h1]
  exact ⟨hf, hcf, h2⟩

theorem det_listed_subset_cand (hX : X.Struct S) : X.listed ⊆ S.cand :=
  fun _ hc => (X.det_listed_cl S hX hc).2.2

/-- `𝓛 ∩ M = ∅`: a listed candidate is not a chosen candidate. -/
theorem det_listed_notMem_M (hX : X.Struct S) {c : V} (hc : c ∈ X.listed) : c ∉ X.M S := by
  intro hM
  obtain ⟨e, he, rfl⟩ := mem_image.mp hM
  have h1 : X.m e ∈ S.cand ∧ S.cl (X.m e) = e := mem_filter.mp (hX.2.1 e he)
  have h2 := (X.det_listed_cl S hX hc).1
  rw [h1.2] at h2
  exact (mem_sdiff.mp he).2 h2

/- ## 2. The outcome of a round -/

variable (ℓ : ℕ) (o : X.Coord → Bool)

omit [DecidableEq K] in
theorem det_Sel_subset : X.Sel o ⊆ X.listed := by
  intro c hc
  obtain ⟨x, -, rfl⟩ := mem_image.mp hc
  exact x.2

theorem det_Mnew_subset_Sel : X.Mnew S o ⊆ X.Sel o := by
  classical
  exact fun _ hc => (mem_filter.mp hc).1

theorem det_Mnew_subset_listed : X.Mnew S o ⊆ X.listed :=
  (X.det_Mnew_subset_Sel S o).trans (X.det_Sel_subset o)

/-- A candidate of `M′` is not blocked. -/
theorem det_Mnew_not_blocked {c : V} (hc : c ∈ X.Mnew S o) : ¬ X.Blocked S o c := by
  classical
  obtain ⟨hsel, f, hclean, hcf⟩ := mem_filter.mp hc
  obtain ⟨-, c0, hc0, hnb⟩ := hclean
  have h : c ∈ X.L f ∩ X.Sel o := mem_inter.mpr ⟨hcf, hsel⟩
  rw [hc0, mem_singleton] at h
  rw [h]
  exact hnb

/-- The chosen candidates of a new state: `M(X′) = M ∪ M′`. -/
theorem det_M_next (hX : X.Struct S) {X' : State V K} (hN : X.IsNext S ℓ o X') :
    X'.M S = X.M S ∪ X.Mnew S o := by
  classical
  obtain ⟨hU, hm, hclean, -, -, -⟩ := hN
  ext c
  rw [mem_union]
  constructor
  · intro hc
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hc
    obtain ⟨hdc, hdU'⟩ := mem_sdiff.mp hd
    by_cases hdU : d ∈ X.U
    · right
      have hcl : X.Clean S o d := by
        by_contra hncl
        refine hdU' ?_
        rw [hU]
        exact mem_filter.mpr ⟨hdU, hncl⟩
      have hmem := mem_inter.mp (hclean d hdU hcl)
      exact mem_filter.mpr ⟨hmem.2, d, hcl, hmem.1⟩
    · left
      have hd' : d ∈ S.classes \ X.U := mem_sdiff.mpr ⟨hdc, hdU⟩
      rw [hm d hd']
      exact mem_image.mpr ⟨d, hd', rfl⟩
  · rintro (hc | hc)
    · obtain ⟨d, hd, rfl⟩ := mem_image.mp hc
      refine mem_image.mpr ⟨d, mem_sdiff.mpr ⟨(mem_sdiff.mp hd).1, ?_⟩, hm d hd⟩
      rw [hU]
      intro h
      exact (mem_sdiff.mp hd).2 (mem_filter.mp h).1
    · obtain ⟨hsel, f, hcl, hcf⟩ := mem_filter.mp hc
      have hfU := hcl.1
      obtain ⟨c0, hc0, -⟩ := hcl.2
      have h1 : c ∈ X.L f ∩ X.Sel o := mem_inter.mpr ⟨hcf, hsel⟩
      have h2 := hclean f hfU hcl
      rw [hc0, mem_singleton] at h1 h2
      refine mem_image.mpr ⟨f, mem_sdiff.mpr ⟨hX.1 hfU, ?_⟩, by rw [h2, h1]⟩
      rw [hU]
      intro h
      exact (mem_filter.mp h).2 hcl

/-- Lemma R0 (b), second part, for every set `R`: `res′ R = res R ∖ M′`. -/
theorem det_res_next (hX : X.Struct S) {X' : State V K} (hN : X.IsNext S ℓ o X')
    (R : Finset V) : X'.res S R = X.res S R \ X.Mnew S o := by
  unfold State.res
  rw [X.det_M_next S ℓ o hX hN, sdiff_sdiff_left]
  rfl

/-- A listed candidate of a new state: it was listed, it is not killed, its class is not clean,
and it is not in `M′`. -/
theorem det_listed_next (hX : X.Struct S) {X' : State V K} (hN : X.IsNext S ℓ o X') {c : V}
    (hc : c ∈ X'.listed) :
    c ∈ X.listed ∧ ¬ X.Killed S o c ∧ ¬ X.Clean S o (S.cl c) ∧ c ∉ X.Mnew S o := by
  classical
  obtain ⟨hU, -, -, hL, -, -⟩ := hN
  obtain ⟨d, hd, hcd⟩ := mem_biUnion.mp hc
  rw [hU] at hd
  have hsurv := mem_filter.mp ((hL d hd).1 hcd)
  obtain ⟨hdU, hncl⟩ := mem_filter.mp hd
  have hcl : S.cl c = d := (X.det_mem_L_cl S hX hdU hsurv.1).1
  refine ⟨mem_biUnion.mpr ⟨d, hdU, hsurv.1⟩, hsurv.2, ?_, fun hM => ?_⟩
  · rw [hcl]
    exact hncl
  · obtain ⟨-, f, hf, hcf⟩ := mem_filter.mp hM
    have hfd : f = d := (X.det_mem_L_cl S hX hf.1 hcf).1.symm.trans hcl
    exact hncl (hfd ▸ hf)

/-- The structure of a new state. -/
theorem det_struct_next (hX : X.Struct S) {X' : State V K} (hN : X.IsNext S ℓ o X') :
    X'.Struct S := by
  classical
  obtain ⟨hU, hm, hclean, hL, hlam', -⟩ := hN
  refine ⟨?_, ?_, ?_⟩
  · rw [hU]
    exact fun d hd => hX.1 (mem_filter.mp hd).1
  · intro d hd
    obtain ⟨hdc, hdU'⟩ := mem_sdiff.mp hd
    by_cases hdU : d ∈ X.U
    · have hcl : X.Clean S o d := by
        by_contra hncl
        refine hdU' ?_
        rw [hU]
        exact mem_filter.mpr ⟨hdU, hncl⟩
      exact (hX.2.2 d hdU).1 (mem_inter.mp (hclean d hdU hcl)).1
    · have hd' : d ∈ S.classes \ X.U := mem_sdiff.mpr ⟨hdc, hdU⟩
      rw [hm d hd']
      exact hX.2.1 d hd'
  · intro d hd
    rw [hU] at hd
    obtain ⟨hsub, hcard⟩ := hL d hd
    refine ⟨fun c hc => ?_, by rw [hcard, hlam']⟩
    exact (hX.2.2 d (mem_filter.mp hd).1).1 (mem_filter.mp (hsub hc)).1

/-- Lemma R0 (b), first part: `𝓡′ ⊆ 𝓡`. -/
theorem det_live_next (hX : X.Struct S) {X' : State V K} (hN : X.IsNext S ℓ o X') :
    X'.live S ⊆ X.live S := by
  intro R hR
  obtain ⟨hRc, hRl⟩ := (X'.mem_live S).mp hR
  refine (X.mem_live S).mpr ⟨hRc, fun x hx => ?_⟩
  by_cases hxM : x ∈ X.Mnew S o
  · exact X.det_Mnew_subset_listed S o hxM
  · refine (X.det_listed_next S ℓ o hX hN (hRl ?_)).1
    rw [X.det_res_next S ℓ o hX hN]
    exact mem_sdiff.mpr ⟨hx, hxM⟩

/-- Lemma R0 (a): (J1) for a new state. -/
theorem det_J1_next (hX : X.Struct S) (h1 : X.J1 S) {X' : State V K}
    (hN : X.IsNext S ℓ o X') : X'.J1 S := by
  intro R hRc hsub
  rw [X.det_M_next S ℓ o hX hN] at hsub
  have hresM : X.res S R ⊆ X.Mnew S o := by
    intro x hx
    obtain ⟨hxR, hxM⟩ := (X.det_mem_res S).mp hx
    rcases mem_union.mp (hsub hxR) with h | h
    · exact absurd h hxM
    · exact h
  have hR : R ∈ X.live S :=
    (X.mem_live S).mpr ⟨hRc, hresM.trans (X.det_Mnew_subset_listed S o)⟩
  have hne : (X.res S R).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    exact h1 R hRc (sdiff_eq_empty_iff_subset.mp hemp)
  obtain ⟨c, hc⟩ := hne
  exact X.det_Mnew_not_blocked S o (hresM hc)
    ⟨R, hR, hc, fun x hx => X.det_Mnew_subset_Sel S o (hresM (mem_sdiff.mp hx).1)⟩

/-- Lemma R0 (a): (J2) for a new state. -/
theorem det_J2_next (hX : X.Struct S) {X' : State V K} (hN : X.IsNext S ℓ o X') :
    X'.J2 S := by
  intro R hRc c hc hcR hsub
  rw [X.det_M_next S ℓ o hX hN] at hsub
  obtain ⟨hcl, hnk, -, -⟩ := X.det_listed_next S ℓ o hX hN hc
  have hcM : c ∉ X.M S := X.det_listed_notMem_M S hX hcl
  have hoth : ∀ x ∈ X.res S R, x ≠ c → x ∈ X.Mnew S o := by
    intro x hx hxc
    obtain ⟨hxR, hxM⟩ := (X.det_mem_res S).mp hx
    rcases mem_union.mp (hsub (mem_sdiff.mpr ⟨hxR, fun h => hxc (mem_singleton.mp h)⟩)) with h | h
    · exact absurd h hxM
    · exact h
  have hR : R ∈ X.live S := by
    refine (X.mem_live S).mpr ⟨hRc, fun x hx => ?_⟩
    by_cases hxc : x = c
    · rw [hxc]
      exact hcl
    · exact X.det_Mnew_subset_listed S o (hoth x hx hxc)
  refine hnk (Or.inl ⟨R, hR, (X.det_mem_res S).mpr ⟨hcR, hcM⟩, fun x hx => ?_⟩)
  obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
  exact X.det_Mnew_subset_Sel S o (hoth x hx1 (fun h => hx2 (mem_singleton.mpr h)))

/-- Lemma R0 (c): `d′_j(c) + X_j(c) ≤ d_j(c) + S¹_{j+1}(c) + S²_{j+2}(c)` for `c ∈ 𝓛′`.
The live conflicts of `𝓡′_j(c)` are in three disjoint groups, by the number `t ∈ {0, 1, 2}` of
members of the old residue in `M′`. -/
theorem det_degree_next (hX : X.Struct S) (h1 : X.J1 S) (h2 : X.J2 S) {X' : State V K}
    (hN : X.IsNext S ℓ o X') {c : V} (hc : c ∈ X'.listed) {j : ℕ} (hj : 2 ≤ j) :
    X'.d S j c + X.Xj S o j c ≤ X.d S j c + X.S1 S o (j + 1) c + X.S2 S o (j + 2) c := by
  classical
  obtain ⟨-, -, -, hcM⟩ := X.det_listed_next S ℓ o hX hN hc
  have hB0 : ((X.Rj S j c).filter (fun R => ¬ ∃ c' ∈ X.others S c R,
      X.Killed S o c' ∨ X.Clean S o (S.cl c'))).card + X.Xj S o j c = X.d S j c := by
    unfold State.Xj State.d
    rw [add_comm]
    convert card_filter_add_card_filter_not (s := X.Rj S j c)
      (fun R => ∃ c' ∈ X.others S c R, X.Killed S o c' ∨ X.Clean S o (S.cl c'))
  have hB1 : ((X.Rj S (j + 1) c).filter
      (fun R => 1 ≤ (X.others S c R ∩ X.Sel o).card)).card ≤ X.S1 S o (j + 1) c := by
    unfold State.S1
    rw [card_filter]
    refine sum_le_sum (fun R _ => ?_)
    split_ifs with h
    · exact h
    · exact Nat.zero_le _
  have hB2 : ((X.Rj S (j + 2) c).filter
      (fun R => 2 ≤ (X.others S c R ∩ X.Sel o).card)).card ≤ X.S2 S o (j + 2) c := by
    unfold State.S2
    rw [card_filter]
    refine sum_le_sum (fun R _ => ?_)
    split_ifs with h
    · rw [card_powersetCard]
      exact Nat.choose_pos h
    · exact Nat.zero_le _
  have hsub : X'.Rj S j c ⊆
      (X.Rj S j c).filter (fun R => ¬ ∃ c' ∈ X.others S c R,
        X.Killed S o c' ∨ X.Clean S o (S.cl c')) ∪
      (X.Rj S (j + 1) c).filter (fun R => 1 ≤ (X.others S c R ∩ X.Sel o).card) ∪
      (X.Rj S (j + 2) c).filter (fun R => 2 ≤ (X.others S c R ∩ X.Sel o).card) := by
    intro R hR
    obtain ⟨hRl', hcres', hcard'⟩ := mem_filter.mp hR
    have hRl := X.det_live_next S ℓ o hX hN hRl'
    have hres := X.det_res_next S ℓ o hX hN R
    rw [hres] at hcres' hcard'
    have hcres : c ∈ X.res S R := (mem_sdiff.mp hcres').1
    have hsplit := card_sdiff_add_card_inter (X.res S R) (X.Mnew S o)
    have h4 := (X.res_card S h1 h2 hRl).2
    have hinter : X.res S R ∩ X.Mnew S o ⊆ X.others S c R ∩ X.Sel o := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
      refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨hx1, ?_⟩, X.det_Mnew_subset_Sel S o hx2⟩
      rw [mem_singleton]
      rintro rfl
      exact hcM hx2
    have hn := card_le_card hinter
    have ht : (X.res S R ∩ X.Mnew S o).card = 0 ∨ (X.res S R ∩ X.Mnew S o).card = 1 ∨
        (X.res S R ∩ X.Mnew S o).card = 2 := by omega
    rcases ht with h0 | h0 | h0
    · refine mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨hRl, hcres, by omega⟩, ?_⟩))
      rintro ⟨c', hc', hbad⟩
      obtain ⟨hc'res, -⟩ := mem_sdiff.mp hc'
      have hc'M : c' ∉ X.Mnew S o := by
        intro hM
        have hmem : c' ∈ X.res S R ∩ X.Mnew S o := mem_inter.mpr ⟨hc'res, hM⟩
        rw [card_eq_zero.mp h0] at hmem
        exact notMem_empty _ hmem
      have hc'l : c' ∈ X'.listed := by
        refine ((X'.mem_live S).mp hRl').2 ?_
        rw [hres]
        exact mem_sdiff.mpr ⟨hc'res, hc'M⟩
      obtain ⟨-, hnk, hncl, -⟩ := X.det_listed_next S ℓ o hX hN hc'l
      rcases hbad with hb | hb
      · exact hnk hb
      · exact hncl hb
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨hRl, hcres, by omega⟩, by omega⟩))
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨hRl, hcres, by omega⟩, by omega⟩)
  have hd : X'.d S j c ≤ _ := card_le_card hsub
  have hu1 := card_union_le
    ((X.Rj S j c).filter (fun R => ¬ ∃ c' ∈ X.others S c R,
        X.Killed S o c' ∨ X.Clean S o (S.cl c')) ∪
      (X.Rj S (j + 1) c).filter (fun R => 1 ≤ (X.others S c R ∩ X.Sel o).card))
    ((X.Rj S (j + 2) c).filter (fun R => 2 ≤ (X.others S c R ∩ X.Sel o).card))
  have hu2 := card_union_le
    ((X.Rj S j c).filter (fun R => ¬ ∃ c' ∈ X.others S c R,
        X.Killed S o c' ∨ X.Clean S o (S.cl c')))
    ((X.Rj S (j + 1) c).filter (fun R => 1 ≤ (X.others S c R ∩ X.Sel o).card))
  omega

end State

/- ## 3. Lemma D3 -/

/-- Lemma D3 for one state. -/
theorem det_localBounds {k a ℓ : ℕ} (S : StarSystem V K) (hT : Trimmed S k a ℓ)
    (X : State V K) (hSt : X.Struct S) :
    (∀ T : Finset V, T ⊆ X.listed → 2 ≤ T.card →
      ((X.live S).filter (fun R => T ⊆ R)).card ≤ k) ∧
    (∀ s ∈ X.listed, ∀ f : K,
      ((X.live S).filter (fun R => s ∈ R ∧ ∃ c' ∈ R, c' ≠ s ∧ S.cl c' = f)).card ≤ k) ∧
    (∀ s ∈ X.listed, ∀ f ∈ X.U, ((X.L f).filter (fun c => s ∈ X.P S c)).card ≤ k) ∧
    (∀ c₁ ∈ X.listed, ∀ c₂ ∈ X.listed, c₁ ≠ c₂ →
      (X.listed.filter (fun x => x ≠ c₁ ∧ x ≠ c₂ ∧ (∃ R ∈ X.live S, c₁ ∈ R ∧ x ∈ R) ∧
        ∃ R ∈ X.live S, c₂ ∈ R ∧ x ∈ R)).card ≤ k) := by
  obtain ⟨-, -, -, hQ2, hQ3, hQ4⟩ := hT
  have hlc : X.listed ⊆ S.cand := X.det_listed_subset_cand S hSt
  have hlive : X.live S ⊆ S.conf := filter_subset _ _
  have hK3 : ∀ s ∈ X.listed, ∀ f : K,
      ((X.live S).filter (fun R => s ∈ R ∧ ∃ c' ∈ R, c' ≠ s ∧ S.cl c' = f)).card ≤ k :=
    fun s hs f => (card_le_card (filter_subset_filter _ hlive)).trans (hQ3 s (hlc hs) f)
  refine ⟨fun T hT hT2 => ?_, hK3, fun s hs f hf => ?_, fun c₁ h1 c₂ h2 hne => ?_⟩
  · exact (card_le_card (filter_subset_filter _ hlive)).trans (hQ2 T (hT.trans hlc) hT2)
  · have hsub : (X.L f).filter (fun c => s ∈ X.P S c) ⊆
        ((X.live S).filter (fun R => s ∈ R ∧ ∃ c' ∈ R, c' ≠ s ∧ S.cl c' = f)).biUnion
          (fun R => R.filter (fun c => S.cl c = f)) := by
      intro c hc
      obtain ⟨hcL, hsP⟩ := mem_filter.mp hc
      obtain ⟨-, hsc, R, hR, hres⟩ := mem_filter.mp hsP
      have hcl := (X.det_mem_L_cl S hSt hf hcL).1
      have hcR : c ∈ R := X.res_subset S R (by rw [hres]; exact mem_insert_self _ _)
      have hsR : s ∈ R :=
        X.res_subset S R (by rw [hres]; exact mem_insert_of_mem (mem_singleton_self _))
      exact mem_biUnion.mpr ⟨R, mem_filter.mpr ⟨hR, hsR, c, hcR, fun h => hsc h.symm, hcl⟩,
        mem_filter.mpr ⟨hcR, hcl⟩⟩
    refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ 1 ?_).trans ?_)
    · intro R hR
      refine card_le_one.mpr (fun x hx y hy => ?_)
      obtain ⟨hxR, hxf⟩ := mem_filter.mp hx
      obtain ⟨hyR, hyf⟩ := mem_filter.mp hy
      exact S.conf_inj R (hlive (mem_filter.mp hR).1) (mem_coe.mpr hxR) (mem_coe.mpr hyR)
        (hxf.trans hyf.symm)
    · rw [mul_one]
      exact hK3 s hs f
  · refine (card_le_card ?_).trans (hQ4 c₁ (hlc h1) c₂ (hlc h2) hne)
    intro x hx
    obtain ⟨hxl, hx1, hx2, ⟨R, hR, hR'⟩, ⟨R2, hR2, hR2'⟩⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hlc hxl, hx1, hx2, ⟨R, hlive hR, hR'⟩, ⟨R2, hlive hR2, hR2'⟩⟩

end STT

open STT

/-- **Lemma D3** (STT_PROOF §3.3): the local bounds (K2), (K3), (K4). -/
theorem localBounds : STT.LocalBounds := by
  intro k a V K _ _ S ℓ hT X hX
  exact STT.det_localBounds S hT X hX.1

/-- **Lemma R0** (STT_PROOF §5.3): the deterministic part of the round. -/
theorem roundDeterministic : STT.RoundDeterministic := by
  intro V K _ _ S ℓ X hX o X' hN
  obtain ⟨hSt, -, -, hJ1, hJ2, -⟩ := hX
  exact ⟨X.det_struct_next S ℓ o hSt hN, X.det_J1_next S ℓ o hSt hJ1 hN,
    X.det_J2_next S ℓ o hSt hN,
    ⟨X.det_live_next S ℓ o hSt hN, fun R _ => X.det_res_next S ℓ o hSt hN R⟩,
    fun c hc j hj _ => X.det_degree_next S ℓ o hSt hJ1 hJ2 hN hc hj⟩

end Erdos1194Log
