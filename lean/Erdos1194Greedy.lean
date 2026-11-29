/-
Erdős Problem 1194: a perfect difference set `A ⊆ ℕ` (positive integers) with `a_n ≤ 16 n^3`.

Author: schulzee (GitHub), with Claude (Anthropic).

SCOPE: this file proves ONLY the classical cubic bound `a_n ≤ 16 n^3`. It does NOT prove the bound
`a_n ≤ C n^3 / log n` of `paper/erdos1194_upper_bound.md`; there is no Lean proof of that bound.

This is NOT a new result. It is a Lean 4 proof of the two "solved" variants of the
formal-conjectures file `FormalConjectures/ErdosProblems/1194.lean`
(`erdos_1194.variants.exists_perfect_difference_set` and `erdos_1194.variants.greedy_upper_bound`),
for which that file cites an Isabelle proof only. The mathematics is the construction of
V. F. Lev, *Reconstructing integer sets from their representation functions*,
Electron. J. Combin. 11 (2004), R78, Section 3 (and, before that, of Erdős; see
Pollington–Vanden Eynden, Canad. Math. Bull. 24 (1981)): at step `n`, if `n` is not yet a
difference, adjoin a pair `z, z + n`, where `z` avoids at most `2k^3 + 3k^2 + 3k` values
(`k` = current number of elements). The explicit constant `16` is a by-product of the counting.

The choice of `z` is not the least admissible one (classical choice among admissible `z` below the
bound), so the set is not literally Lev's set; the bound and the proof are his.
-/
import Mathlib
import FormalConjectures.ErdosProblems.«1194»

/-! # Erdős 1194: a perfect difference set with `a_n ≤ 16 n^3` (Lev's greedy bound) -/

namespace Erdos1194Greedy

open Finset

/-- Sidon property of a finite set of naturals, in additive form:
`a - b = c - d` only trivially. -/
def Sid (F : Finset ℕ) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ∀ d ∈ F, a + d = b + c → (a = b ∧ c = d) ∨ (a = c ∧ b = d)

/-- Adjoining one element `x` keeps the Sidon property if `x ∉ F + F - F` and `2x ∉ F + F`. -/
lemma sid_insert {F : Finset ℕ} {x : ℕ} (hF : Sid F)
    (h1 : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, x + c ≠ a + b)
    (h2 : ∀ a ∈ F, ∀ b ∈ F, x + x ≠ a + b) : Sid (insert x F) := by
  intro a ha b hb c hc d hd h
  simp only [mem_insert] at ha hb hc hd
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    rcases hd with hd | hd
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · subst ha hd; exact absurd h (h2 b hb c hc)
  · subst ha; exact absurd h (h1 b hb c hc d hd)
  · omega
  · subst hb hc; exact absurd h.symm (h2 a ha d hd)
  · omega
  · subst hb; exact absurd h.symm (h1 a ha d hd c hc)
  · omega
  · subst hc; exact absurd (by omega) (h1 a ha d hd b hb)
  · subst hd; exact absurd (by omega) (h1 b hb c hc a ha)
  · exact hF a ha b hb c hc d hd h

/-- Adjoining a pair `z, z + n`, where `n` is not yet a difference of `F`. -/
lemma sid_pair {F : Finset ℕ} {z n : ℕ} (hn : 0 < n) (hF : Sid F)
    (hnD : ∀ a ∈ F, ∀ b ∈ F, a ≠ b + n)
    (A1 : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, z + c ≠ a + b)
    (A2 : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, z + n + c ≠ a + b)
    (B1 : ∀ a ∈ F, ∀ b ∈ F, z + z ≠ a + b)
    (B2 : ∀ a ∈ F, ∀ b ∈ F, z + z + n ≠ a + b)
    (B3 : ∀ a ∈ F, ∀ b ∈ F, z + z + n + n ≠ a + b)
    (C1 : ∀ c ∈ F, z ≠ c + n)
    (C2 : ∀ c ∈ F, z + n ≠ c)
    (C3 : ∀ c ∈ F, z + n + n ≠ c) :
    Sid (insert (z + n) (insert z F)) := by
  apply sid_insert (sid_insert hF A1 B1)
  · intro a ha b hb c hc
    simp only [mem_insert] at ha hb hc
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
    · omega
    · have := C1 c hc; omega
    · have := C2 b hb; omega
    · have := hnD b hb c hc; omega
    · have := C2 a ha; omega
    · have := hnD a ha c hc; omega
    · have := B2 a ha b hb; omega
    · exact A2 a ha b hb c hc
  · intro a ha b hb
    simp only [mem_insert] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · omega
    · have := C3 b hb; omega
    · have := C3 a ha; omega
    · have := B3 a ha b hb; omega

/-- The counting step: an admissible `z` exists in `[1, 2k^3 + 3k^2 + 3k + 1]`, `k = |F|`. -/
lemma exists_z (F : Finset ℕ) (n : ℕ) :
    ∃ z, 1 ≤ z ∧ z ≤ 2 * F.card ^ 3 + 3 * F.card ^ 2 + 3 * F.card + 1 ∧
      (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, z + c ≠ a + b) ∧
      (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, z + n + c ≠ a + b) ∧
      (∀ a ∈ F, ∀ b ∈ F, z + z ≠ a + b) ∧
      (∀ a ∈ F, ∀ b ∈ F, z + z + n ≠ a + b) ∧
      (∀ a ∈ F, ∀ b ∈ F, z + z + n + n ≠ a + b) ∧
      (∀ c ∈ F, z ≠ c + n) ∧ (∀ c ∈ F, z + n ≠ c) ∧ (∀ c ∈ F, z + n + n ≠ c) := by
  classical
  set k := F.card with hk
  let S1 : Finset ℕ := (F ×ˢ F ×ˢ F).image (fun t => t.1 + t.2.1 - t.2.2)
  let S2 : Finset ℕ := (F ×ˢ F ×ˢ F).image (fun t => t.1 + t.2.1 - t.2.2 - n)
  let S3 : Finset ℕ := (F ×ˢ F).image (fun t => (t.1 + t.2) / 2)
  let S4 : Finset ℕ := (F ×ˢ F).image (fun t => (t.1 + t.2 - n) / 2)
  let S5 : Finset ℕ := (F ×ˢ F).image (fun t => (t.1 + t.2 - n - n) / 2)
  let S6 : Finset ℕ := F.image (fun c => c + n)
  let S7 : Finset ℕ := F.image (fun c => c - n)
  let S8 : Finset ℕ := F.image (fun c => c - n - n)
  let Bad : Finset ℕ := S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 ∪ S7 ∪ S8
  have c3 : (F ×ˢ F ×ˢ F).card = k ^ 3 := by
    rw [card_product, card_product]; ring
  have c2 : (F ×ˢ F).card = k ^ 2 := by
    rw [card_product]; ring
  have h1 : S1.card ≤ k ^ 3 := c3 ▸ card_image_le
  have h2 : S2.card ≤ k ^ 3 := c3 ▸ card_image_le
  have h3 : S3.card ≤ k ^ 2 := c2 ▸ card_image_le
  have h4 : S4.card ≤ k ^ 2 := c2 ▸ card_image_le
  have h5 : S5.card ≤ k ^ 2 := c2 ▸ card_image_le
  have h6 : S6.card ≤ k := card_image_le
  have h7 : S7.card ≤ k := card_image_le
  have h8 : S8.card ≤ k := card_image_le
  have hBad : Bad.card ≤ 2 * k ^ 3 + 3 * k ^ 2 + 3 * k := by
    have e1 := card_union_le (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 ∪ S7) S8
    have e2 := card_union_le (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6) S7
    have e3 := card_union_le (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) S6
    have e4 := card_union_le (S1 ∪ S2 ∪ S3 ∪ S4) S5
    have e5 := card_union_le (S1 ∪ S2 ∪ S3) S4
    have e6 := card_union_le (S1 ∪ S2) S3
    have e7 := card_union_le S1 S2
    show (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 ∪ S7 ∪ S8).card ≤ _
    omega
  have hlt : Bad.card < (Icc 1 (2 * k ^ 3 + 3 * k ^ 2 + 3 * k + 1)).card := by
    rw [Nat.card_Icc]; omega
  obtain ⟨z, hzI, hzB⟩ := exists_mem_notMem_of_card_lt_card hlt
  rw [mem_Icc] at hzI
  have hz : z ∉ S1 ∧ z ∉ S2 ∧ z ∉ S3 ∧ z ∉ S4 ∧ z ∉ S5 ∧ z ∉ S6 ∧ z ∉ S7 ∧ z ∉ S8 := by
    simpa [Bad, mem_union, not_or, and_assoc] using hzB
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8⟩ := hz
  refine ⟨z, hzI.1, hzI.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb c hc h
    exact z1 (mem_image.2 ⟨(a, b, c), by simp [ha, hb, hc], by simp only; omega⟩)
  · intro a ha b hb c hc h
    exact z2 (mem_image.2 ⟨(a, b, c), by simp [ha, hb, hc], by simp only; omega⟩)
  · intro a ha b hb h
    exact z3 (mem_image.2 ⟨(a, b), by simp [ha, hb], by show (a + b) / 2 = z; omega⟩)
  · intro a ha b hb h
    exact z4 (mem_image.2 ⟨(a, b), by simp [ha, hb], by show (a + b - (n : ℕ)) / 2 = z; omega⟩)
  · intro a ha b hb h
    exact z5 (mem_image.2 ⟨(a, b), by simp [ha, hb], by show (a + b - n - n) / 2 = z; omega⟩)
  · intro c hc h
    exact z6 (mem_image.2 ⟨c, hc, by show c + n = z; omega⟩)
  · intro c hc h
    exact z7 (mem_image.2 ⟨c, hc, by show c - n = z; omega⟩)
  · intro c hc h
    exact z8 (mem_image.2 ⟨c, hc, by show c - n - n = z; omega⟩)

/-- The invariant after step `n`. -/
structure Inv (n : ℕ) (F : Finset ℕ) : Prop where
  sid : Sid F
  pos : ∀ x ∈ F, 1 ≤ x
  card : F.card ≤ 2 * n
  bd : ∀ x ∈ F, x ≤ 16 * n ^ 3
  cov : ∀ m, 1 ≤ m → m ≤ n → ∃ a ∈ F, ∃ b ∈ F, a = b + m

lemma inv_zero : Inv 0 ∅ where
  sid := by intro a ha; simp at ha
  pos := by intro x hx; simp at hx
  card := by simp
  bd := by intro x hx; simp at hx
  cov := by intro m h1 h2; omega

lemma pow_bound (n k : ℕ) (hk : k ≤ 2 * n) :
    2 * k ^ 3 + 3 * k ^ 2 + 3 * k + 1 + (n + 1) ≤ 16 * (n + 1) ^ 3 := by
  have h3 : k ^ 3 ≤ (2 * n) ^ 3 := Nat.pow_le_pow_left hk 3
  have h2 : k ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left hk 2
  nlinarith [sq_nonneg n, Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2)]

/-- The step of the construction. -/
lemma step {n : ℕ} {F : Finset ℕ} (h : Inv n F) : ∃ F', F ⊆ F' ∧ Inv (n + 1) F' := by
  classical
  have mono : 16 * n ^ 3 ≤ 16 * (n + 1) ^ 3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) 3)
  by_cases hc : ∃ a ∈ F, ∃ b ∈ F, a = b + (n + 1)
  · refine ⟨F, Subset.refl _, h.sid, h.pos, by have := h.card; omega,
      fun x hx => (h.bd x hx).trans mono, ?_⟩
    intro m h1 h2
    rcases Nat.lt_or_ge m (n + 1) with hm | hm
    · exact h.cov m h1 (by omega)
    · have : m = n + 1 := by omega
      subst this; exact hc
  · push Not at hc
    obtain ⟨z, hz1, hz2, A1, A2, B1, B2, B3, C1, C2, C3⟩ := exists_z F (n + 1)
    have hzb : z + (n + 1) ≤ 16 * (n + 1) ^ 3 := by
      have := pow_bound n F.card h.card; omega
    refine ⟨insert (z + (n + 1)) (insert z F),
      (subset_insert _ _).trans (subset_insert _ _), ?_, ?_, ?_, ?_, ?_⟩
    · exact sid_pair (Nat.succ_pos n) h.sid (fun a ha b hb => hc a ha b hb) A1 A2 B1 B2 B3 C1 C2 C3
    · intro x hx
      simp only [mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · omega
      · exact hz1
      · exact h.pos x hx
    · have e1 := card_insert_le (z + (n + 1)) (insert z F)
      have e2 := card_insert_le z F
      have := h.card
      omega
    · intro x hx
      simp only [mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · exact hzb
      · omega
      · exact (h.bd x hx).trans mono
    · intro m h1 h2
      rcases Nat.lt_or_ge m (n + 1) with hm | hm
      · obtain ⟨a, ha, b, hb, hab⟩ := h.cov m h1 (by omega)
        exact ⟨a, by simp [ha], b, by simp [hb], hab⟩
      · have : m = n + 1 := by omega
        subst this
        exact ⟨z + (n + 1), by simp, z, by simp, rfl⟩

/-- The sequence of finite stages. -/
noncomputable def seq : (n : ℕ) → {F : Finset ℕ // Inv n F}
  | 0 => ⟨∅, inv_zero⟩
  | n + 1 => ⟨Classical.choose (step (seq n).2), (Classical.choose_spec (step (seq n).2)).2⟩

lemma seq_succ (n : ℕ) : (seq n).1 ⊆ (seq (n + 1)).1 :=
  (Classical.choose_spec (step (seq n).2)).1

lemma seq_mono {m n : ℕ} (h : m ≤ n) : (seq m).1 ⊆ (seq n).1 := by
  induction h with
  | refl => exact Subset.refl _
  | step _ ih => exact ih.trans (seq_succ _)

/-- The perfect difference set. -/
def A : Set ℕ := {x | ∃ n, x ∈ (seq n).1}

lemma A_sid {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (h : a + d = b + c) : (a = b ∧ c = d) ∨ (a = c ∧ b = d) := by
  obtain ⟨na, ha⟩ := ha
  obtain ⟨nb, hb⟩ := hb
  obtain ⟨nc, hc⟩ := hc
  obtain ⟨nd, hd⟩ := hd
  let N := max (max na nb) (max nc nd)
  exact (seq N).2.sid a (seq_mono (by simp [N]) ha) b (seq_mono (by simp [N]) hb)
    c (seq_mono (by simp [N]) hc) d (seq_mono (by simp [N]) hd) h

lemma A_cov {m : ℕ} (hm : 1 ≤ m) :
    ∃ a ∈ (seq m).1, ∃ b ∈ (seq m).1, a = b + m :=
  (seq m).2.cov m hm le_rfl

lemma surj_int (x : ℤ) (hx : x ≠ 0) : ∃ p ∈ A.offDiag, ((p.1 : ℤ) - (p.2 : ℤ)) = x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · obtain ⟨a, ha, b, hb, hab⟩ := A_cov (m := (-x).toNat) (by omega)
    exact ⟨(b, a), Set.mem_offDiag.2 ⟨⟨_, hb⟩, ⟨_, ha⟩, by omega⟩, by show ((b : ℤ) - (a : ℤ)) = x; omega⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := A_cov (m := x.toNat) (by omega)
    exact ⟨(a, b), Set.mem_offDiag.2 ⟨⟨_, ha⟩, ⟨_, hb⟩, by omega⟩, by show ((a : ℤ) - (b : ℤ)) = x; omega⟩

lemma A_pds : Erdos1194.IsPerfectDifferenceSetInt A := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    have := (seq n).2.pos 0 hn
    omega
  · -- maps to nonzero
    rintro ⟨a, b⟩ hab
    obtain ⟨-, -, hne⟩ := Set.mem_offDiag.1 hab
    show ((a : ℤ) - (b : ℤ)) ≠ 0
    omega
  · -- injective
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
    obtain ⟨ha, hb, hne⟩ := Set.mem_offDiag.1 hab
    obtain ⟨hc, hd, -⟩ := Set.mem_offDiag.1 hcd
    have h' : ((a : ℤ) - (b : ℤ)) = (c : ℤ) - (d : ℤ) := h
    have h'' : a + d = b + c := by omega
    rcases A_sid ha hb hc hd h'' with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact absurd h1 hne
    · exact Prod.ext h1 h2
  · -- surjective
    intro x hx
    obtain ⟨p, hp, hpx⟩ := surj_int x hx
    exact ⟨p, hp, hpx⟩

lemma A_bound {n a : ℕ} (hn : 0 < n) (h : Erdos1194.IsLargerElement A n a) : a ≤ 16 * n ^ 3 := by
  obtain ⟨ha, b, hb, hab⟩ := h
  obtain ⟨a', ha', b', hb', hab'⟩ := A_cov (m := n) hn
  rcases A_sid ha hb ⟨n, ha'⟩ ⟨n, hb'⟩ (by omega : a + b' = b + a') with ⟨h1, -⟩ | ⟨h1, -⟩
  · omega
  · rw [h1]; exact (seq n).2.bd a' ha'

/-- `erdos_1194.variants.exists_perfect_difference_set` of formal-conjectures. -/
theorem exists_perfect_difference_set :
    ∃ A : Set ℕ, Erdos1194.IsPerfectDifferenceSetInt A :=
  ⟨A, A_pds⟩

/-- `erdos_1194.variants.greedy_upper_bound` of formal-conjectures, with `C = 16`. -/
theorem greedy_upper_bound :
    ∃ A : Set ℕ, Erdos1194.IsPerfectDifferenceSetInt A ∧ ∃ C : ℝ, ∀ n : ℕ, 0 < n →
      ∀ a, Erdos1194.IsLargerElement A n a → (a : ℝ) ≤ C * (n : ℝ) ^ 3 := by
  refine ⟨A, A_pds, 16, fun n hn a h => ?_⟩
  have := A_bound hn h
  exact_mod_cast this

end Erdos1194Greedy
