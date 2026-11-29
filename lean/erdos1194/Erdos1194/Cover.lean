import Erdos1194.Defs

/-!
# Erdős 1194, upper side: the covering step (common module; no `sorry`)

Deterministic, for an arbitrary type: if a family of sets with at most `r` elements has no `t`
pairwise disjoint members inside `Ω'`, then a set of at most `r·(t - 1)` elements of `Ω'` meets
every non-empty member inside `Ω'`.  Written in package B2 (`cover_`); package B3 had a copy
(`thinhi_cover`), which is now derived from `cover_exists` (merge round 3).
Used by Lemma 4 (f), (g), (h), (i).
-/

namespace Erdos1194Log

open Finset

section Cover

variable {V : Type*} [DecidableEq V]

/-- The bad event of a family `S` of sets for the kept set `Ω'`: there are `t` members of `S`,
pairwise disjoint, all inside `Ω'`. -/
def cover_Bad (S : Finset (Finset V)) (Ω' : Finset V) (t : ℕ) : Prop :=
  ∃ U ∈ S.powersetCard t, (U : Set (Finset V)).PairwiseDisjoint id ∧ ∀ R ∈ U, R ⊆ Ω'

/-- The covering step.  If every member of `S` has at most `r` elements, and there are no `t`
pairwise disjoint members inside `Ω'`, then there is a set `C ⊆ Ω'` with at most `r·(t-1)`
elements that meets every non-empty member of `S` inside `Ω'`. -/
theorem cover_exists (S : Finset (Finset V)) (Ω' : Finset V) (r t : ℕ)
    (hcard : ∀ R ∈ S, R.card ≤ r) (hno : ¬ cover_Bad S Ω' t) :
    ∃ C : Finset V, C ⊆ Ω' ∧ C.card ≤ r * (t - 1) ∧
      ∀ R ∈ S, R ⊆ Ω' → R.Nonempty → ∃ x ∈ C, x ∈ R := by
  classical
  set A : Finset (Finset V) := S.filter (fun R => R ⊆ Ω') with hA
  set PD : Finset (Finset (Finset V)) :=
    A.powerset.filter (fun U => (U : Set (Finset V)).PairwiseDisjoint id) with hPD
  have hne : PD.Nonempty := ⟨∅, by simp [hPD]⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image PD Finset.card hne
  rw [hPD, Finset.mem_filter, Finset.mem_powerset] at hM
  obtain ⟨hMA, hMd⟩ := hM
  have hMlt : M.card < t := by
    by_contra hcon
    push Not at hcon
    obtain ⟨U, hUM, hUc⟩ := Finset.exists_subset_card_eq hcon
    apply hno
    refine ⟨U, ?_, hMd.subset (by exact_mod_cast hUM), ?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨fun R hR => (Finset.mem_filter.mp (hMA (hUM hR))).1, hUc⟩
    · intro R hR
      exact (Finset.mem_filter.mp (hMA (hUM hR))).2
  refine ⟨M.biUnion id, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨R, hR, hxR⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp (hMA hR)).2 hxR
  · calc (M.biUnion id).card ≤ M.card * r :=
          Finset.card_biUnion_le_card_mul M id r
            (fun R hR => hcard R (Finset.mem_filter.mp (hMA hR)).1)
      _ ≤ (t - 1) * r := Nat.mul_le_mul_right r (by omega)
      _ = r * (t - 1) := Nat.mul_comm _ _
  · intro R hR hRΩ hRne
    have hRA : R ∈ A := Finset.mem_filter.mpr ⟨hR, hRΩ⟩
    by_cases hRM : R ∈ M
    · obtain ⟨x, hx⟩ := hRne
      exact ⟨x, Finset.mem_biUnion.mpr ⟨R, hRM, hx⟩, hx⟩
    · by_contra hcon
      push Not at hcon
      have hins : insert R M ∈ PD := by
        rw [hPD, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.insert_subset hRA hMA, ?_⟩
        rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        refine ⟨hMd, fun R' hR' _ => ?_⟩
        show Disjoint R R'
        rw [Finset.disjoint_left]
        intro x hxR hxR'
        exact hcon x (Finset.mem_biUnion.mpr ⟨R', by exact_mod_cast hR', hxR'⟩) hxR
      have h1 := hmax (insert R M) hins
      rw [Finset.card_insert_of_notMem hRM] at h1
      omega

/-- The count after the covering step: if every member of `A` meets `C`, and every element of `C`
is in at most `K` members of `A`, then `A` has at most `|C|·K` members. -/
theorem cover_card_le (A : Finset (Finset V)) (C : Finset V) (K : ℕ)
    (hmeet : ∀ R ∈ A, ∃ x ∈ C, x ∈ R)
    (hK : ∀ x ∈ C, (A.filter (fun R => x ∈ R)).card ≤ K) : A.card ≤ C.card * K := by
  have hsub : A ⊆ C.biUnion (fun x => A.filter (fun R => x ∈ R)) := by
    intro R hR
    obtain ⟨x, hx, hxR⟩ := hmeet R hR
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hR, hxR⟩⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul C _ K hK)

/-- Members through a base with one element. -/
theorem thin4fg_filter1 (H : Finset (Finset V)) (c : V) (s : ℕ) :
    H.filter (fun R => ({c} : Finset V) ⊆ R ∧ R.card = s) =
      H.filter (fun R => c ∈ R ∧ R.card = s) := by
  apply Finset.filter_congr
  intro R _
  simp only [Finset.singleton_subset_iff]

/-- Members through a base with two elements. -/
theorem thin4fg_filter2 (H : Finset (Finset V)) (c c' : V) (s : ℕ) :
    H.filter (fun R => ({c, c'} : Finset V) ⊆ R ∧ R.card = s) =
      H.filter (fun R => c ∈ R ∧ c' ∈ R ∧ R.card = s) := by
  apply Finset.filter_congr
  intro R _
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, and_assoc]

/-- Members through a base with three elements. -/
theorem thin4fg_filter3 (H : Finset (Finset V)) (c c' c'' : V) (s : ℕ) :
    H.filter (fun R => ({c, c', c''} : Finset V) ⊆ R ∧ R.card = s) =
      H.filter (fun R => c ∈ R ∧ c' ∈ R ∧ c'' ∈ R ∧ R.card = s) := by
  apply Finset.filter_congr
  intro R _
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, and_assoc]

end Cover

end Erdos1194Log
