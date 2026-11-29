import Erdos1194.T5.CaseThreeTools
import Erdos1194.Asymptotics

/-!
# Erdős 1194, upper side: Lemma 5 (module T5) — the cases with three candidates (no `sorry`)

* `caseItem_31`: the case `i = 3`, `o = 1` (paper §6, "i = 3" (i)).
* `caseItem_30`: the case `i = 3`, `o = 0` (paper §6, "i = 3" (ii)).

Both proofs: Lemma T (`c7b_lemT`) with `s = 100·log N` for every `u ∈ uRange D`.  The numbers
`mu l` come from `c7b_count` (the base point of a candidate that is in exactly one place is
eliminated) and, for `o = 0` and two fixed candidates, from `c7b_triv` (the third candidate is
free).  The multiplicity is `c7b_K2` (`c7b_triv` with one third candidate).

Constants (the paper has `Λ₈ = 8⁴` patterns; here `c7b_K = 7⁴·8`, `c7b_K2 = 7⁴·2`, not evaluated):
`o = 1`: `mu = (16K·N·D₀³·e, 8K·D₀²·e, 4K·e)`; `o = 0`: `mu = (8K·D₀³·e, 4K·e, 2K₂·N·D₀)` with
`e = 1.02·log N/C₁ ≥ N³/W`.  The bounds are `const·N·D₀⁵·(log N)³` and `const·N·D₀⁴·(log N)³`.
-/

namespace Erdos1194Log

namespace T5

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

/- ## 1. Enumerations of a set of three candidates -/

theorem c7b_enum1 {X : Finset (ℤ × ℤ)} (hX : X.card = 3) {t0 : ℤ × ℤ} (h0 : t0 ∈ X) :
    ∃ y z, t0 ≠ y ∧ t0 ≠ z ∧ y ≠ z ∧ X = {t0, y, z} := by
  have h2 : (X.erase t0).card = 2 := by rw [Finset.card_erase_of_mem h0, hX]
  obtain ⟨y, z, hyz, he⟩ := Finset.card_eq_two.mp h2
  have hy : y ∈ X.erase t0 := by rw [he]; simp
  have hz : z ∈ X.erase t0 := by rw [he]; simp
  refine ⟨y, z, (Finset.ne_of_mem_erase hy).symm, (Finset.ne_of_mem_erase hz).symm, hyz, ?_⟩
  rw [← he, Finset.insert_erase h0]

theorem c7b_enum2 {X : Finset (ℤ × ℤ)} (hX : X.card = 3) {t0 t1 : ℤ × ℤ} (h0 : t0 ∈ X)
    (h1 : t1 ∈ X) (h01 : t0 ≠ t1) : ∃ z, t0 ≠ z ∧ t1 ≠ z ∧ X = {t0, t1, z} := by
  obtain ⟨y, z, hy, hz, hyz, he⟩ := c7b_enum1 hX h0
  rw [he] at h1
  simp only [mem_insert, mem_singleton] at h1
  rcases h1 with h | h | h
  · exact absurd h.symm h01
  · rw [← h] at he hyz
    exact ⟨z, hz, hyz, he⟩
  · rw [← h] at he hyz
    exact ⟨y, hy, hyz.symm, by rw [he, Finset.pair_comm]⟩

/- ## 2. The numbers of decorated solutions through a set of candidates -/

/-- Case `(3, 1)`: the decorated solutions through `T`, for `|T| = 0, 1, 2`. -/
theorem c7b_cnt31 (D : StageData) (u : ℤ) (T : Finset (ℤ × ℤ)) :
    (T.card = 0 → ((c7b_set D u 3 1).filter (fun t => T ⊆ t.cands)).card ≤
      D.A.card * D.Cand.card * D.Cand.card * D.n * c7b_K) ∧
    (T.card = 1 → ((c7b_set D u 3 1).filter (fun t => T ⊆ t.cands)).card ≤
      D.A.card * 1 * D.Cand.card * D.n * c7b_K) ∧
    (T.card = 2 → ((c7b_set D u 3 1).filter (fun t => T ⊆ t.cands)).card ≤
      D.A.card * 1 * 1 * D.n * c7b_K) := by
  have key : ∀ s ∈ (c7b_set D u 3 1).filter (fun t => T ⊆ t.cands), ∀ c0 c1 c2 : ℤ × ℤ,
      s.cands = {c0, c1, c2} → c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
      s ∈ decSols D.A D.L D.Cand u ∧
        (∃ a ∈ D.A, ∀ j a', c7b_get s j = Sum.inl a' → a' = a) ∧ c7b_Once s c2 := by
    intro s hs c0 c1 c2 hc h01 h02 h12
    obtain ⟨hs2, -, hold⟩ := mem_filter.mp (mem_filter.mp hs).1
    obtain ⟨hsum, p0, p1, p2⟩ := c7b_cnt_three hc h01 h02 h12
    exact ⟨hs2, c7b_old_one hs2 hold, c7b_once_of_cnt (by omega)⟩
  refine ⟨fun hT => ?_, fun hT => ?_, fun hT => ?_⟩
  · refine c7b_count D u D.A D.Cand D.Cand _ (fun s hs => ?_)
    have hcard := (mem_filter.mp (mem_filter.mp hs).1).2.1
    obtain ⟨x, y, z, hxy, hxz, hyz, hc⟩ := Finset.card_eq_three.mp hcard
    obtain ⟨k1, k2, k3⟩ := key s hs x y z hc hxy hxz hyz
    have hsub := cands_subset k1
    exact ⟨k1, k2, x, hsub (by rw [hc]; simp), y, hsub (by rw [hc]; simp), z, hc, k3⟩
  · obtain ⟨t0, hT0⟩ := Finset.card_eq_one.mp hT
    refine le_trans (c7b_count D u D.A {t0} D.Cand _ (fun s hs => ?_))
      (by rw [card_singleton]; exact le_rfl)
    have hcard := (mem_filter.mp (mem_filter.mp hs).1).2.1
    have ht0 : t0 ∈ s.cands := (mem_filter.mp hs).2 (by rw [hT0]; exact mem_singleton_self t0)
    obtain ⟨y, z, hxy, hxz, hyz, hc⟩ := c7b_enum1 hcard ht0
    obtain ⟨k1, k2, k3⟩ := key s hs t0 y z hc hxy hxz hyz
    have hsub := cands_subset k1
    exact ⟨k1, k2, t0, mem_singleton_self t0, y, hsub (by rw [hc]; simp), z, hc, k3⟩
  · obtain ⟨t0, t1, h01, hT0⟩ := Finset.card_eq_two.mp hT
    refine le_trans (c7b_count D u D.A {t0} {t1} _ (fun s hs => ?_))
      (by rw [card_singleton, card_singleton]; exact le_rfl)
    have hcard := (mem_filter.mp (mem_filter.mp hs).1).2.1
    have ht0 : t0 ∈ s.cands := (mem_filter.mp hs).2 (by rw [hT0]; simp)
    have ht1 : t1 ∈ s.cands := (mem_filter.mp hs).2 (by rw [hT0]; simp)
    obtain ⟨z, hxz, hyz, hc⟩ := c7b_enum2 hcard ht0 ht1 h01
    obtain ⟨k1, k2, k3⟩ := key s hs t0 t1 z hc h01 hxz hyz
    exact ⟨k1, k2, t0, mem_singleton_self t0, t1, mem_singleton_self t1, z, hc, k3⟩

/-- Case `(3, 0)`: the decorated solutions through `T`, for `|T| = 0, 1, 2`. -/
theorem c7b_cnt30 (D : StageData) (hA : IsSidon D.A) (u : ℤ) (T : Finset (ℤ × ℤ)) :
    (T.card = 0 → ((c7b_set D u 3 0).filter (fun t => T ⊆ t.cands)).card ≤
      1 * D.Cand.card * D.Cand.card * D.n * c7b_K) ∧
    (T.card = 1 → ((c7b_set D u 3 0).filter (fun t => T ⊆ t.cands)).card ≤
      1 * 1 * D.Cand.card * D.n * c7b_K) ∧
    (T.card = 2 → ((c7b_set D u 3 0).filter (fun t => T ⊆ t.cands)).card ≤
      D.Cand.card * c7b_K2) := by
  have key : ∀ s ∈ (c7b_set D u 3 0).filter (fun t => T ⊆ t.cands), ∀ c0 c1 c2 : ℤ × ℤ,
      s.cands = {c0, c1, c2} → c0 ≠ c1 → c0 ≠ c2 → c1 ≠ c2 →
      s ∈ decSols D.A D.L D.Cand u ∧
        (∃ a ∈ ({0} : Finset ℤ), ∀ j a', c7b_get s j = Sum.inl a' → a' = a) ∧
        (c7b_Once s c1 ∨ c7b_Once s c2) := by
    intro s hs c0 c1 c2 hc h01 h02 h12
    obtain ⟨hs2, -, hold⟩ := mem_filter.mp (mem_filter.mp hs).1
    obtain ⟨hsum, p0, p1, p2⟩ := c7b_cnt_three hc h01 h02 h12
    refine ⟨hs2, ⟨0, mem_singleton_self 0, c7b_old_zero hold⟩, ?_⟩
    have hor : c7b_cnt s c1 = 1 ∨ c7b_cnt s c2 = 1 := by omega
    rcases hor with h | h
    · exact Or.inl (c7b_once_of_cnt h)
    · exact Or.inr (c7b_once_of_cnt h)
  refine ⟨fun hT => ?_, fun hT => ?_, fun hT => ?_⟩
  · refine le_trans (c7b_count D u {0} D.Cand D.Cand _ (fun s hs => ?_))
      (by rw [card_singleton]; exact le_rfl)
    have hcard := (mem_filter.mp (mem_filter.mp hs).1).2.1
    obtain ⟨x, y, z, hxy, hxz, hyz, hc⟩ := Finset.card_eq_three.mp hcard
    obtain ⟨k1, k2, k3⟩ := key s hs x y z hc hxy hxz hyz
    have hsub := cands_subset k1
    have hx : x ∈ D.Cand := hsub (by rw [hc]; simp)
    have hy : y ∈ D.Cand := hsub (by rw [hc]; simp)
    have hz : z ∈ D.Cand := hsub (by rw [hc]; simp)
    rcases k3 with k3 | k3
    · exact ⟨k1, k2, x, hx, z, hz, y, by rw [hc, Finset.pair_comm], k3⟩
    · exact ⟨k1, k2, x, hx, y, hy, z, hc, k3⟩
  · obtain ⟨t0, hT0⟩ := Finset.card_eq_one.mp hT
    refine le_trans (c7b_count D u {0} {t0} D.Cand _ (fun s hs => ?_))
      (by rw [card_singleton, card_singleton]; exact le_rfl)
    have hcard := (mem_filter.mp (mem_filter.mp hs).1).2.1
    have ht0 : t0 ∈ s.cands := (mem_filter.mp hs).2 (by rw [hT0]; exact mem_singleton_self t0)
    obtain ⟨y, z, hxy, hxz, hyz, hc⟩ := c7b_enum1 hcard ht0
    obtain ⟨k1, k2, k3⟩ := key s hs t0 y z hc hxy hxz hyz
    have hsub := cands_subset k1
    have hy : y ∈ D.Cand := hsub (by rw [hc]; simp)
    have hz : z ∈ D.Cand := hsub (by rw [hc]; simp)
    rcases k3 with k3 | k3
    · exact ⟨k1, k2, t0, mem_singleton_self t0, z, hz, y, by rw [hc, Finset.pair_comm], k3⟩
    · exact ⟨k1, k2, t0, mem_singleton_self t0, y, hy, z, hc, k3⟩
  · obtain ⟨t0, t1, h01, hT0⟩ := Finset.card_eq_two.mp hT
    refine c7b_triv hA D.L D.Cand u t0 t1 D.Cand _ (fun s hs => ?_)
    obtain ⟨hs2, hcard, hold⟩ := mem_filter.mp (mem_filter.mp hs).1
    have ht0 : t0 ∈ s.cands := (mem_filter.mp hs).2 (by rw [hT0]; simp)
    have ht1 : t1 ∈ s.cands := (mem_filter.mp hs).2 (by rw [hT0]; simp)
    obtain ⟨z, hxz, hyz, hc⟩ := c7b_enum2 hcard ht0 ht1 h01
    refine ⟨hs2, by omega, z, cands_subset hs2 (by rw [hc]; simp), ?_⟩
    rw [hc]

/-- The multiplicity: at most `c7b_K2` decorated solutions with at most one old coordinate have
the same set of three candidates. -/
theorem c7b_mult (D : StageData) (hA : IsSidon D.A) (u : ℤ) (o : ℕ) (ho : o ≤ 1)
    (X : Finset (ℤ × ℤ)) :
    ((c7b_set D u 3 o).filter (fun t => t.cands = X)).card ≤ c7b_K2 := by
  by_cases hX : X.card = 3
  · obtain ⟨x, y, z, -, -, -, hXe⟩ := Finset.card_eq_three.mp hX
    refine le_trans (c7b_triv hA D.L D.Cand u x y {z} _ (fun s hs => ?_))
      (by rw [card_singleton, one_mul])
    obtain ⟨hs1, hs2⟩ := mem_filter.mp hs
    obtain ⟨h1, -, h3⟩ := mem_filter.mp hs1
    refine ⟨h1, by omega, z, mem_singleton_self z, ?_⟩
    rw [hs2, hXe]
  · refine le_trans (le_of_eq (Finset.card_eq_zero.mpr ?_)) (Nat.zero_le _)
    rw [filter_eq_empty_iff]
    intro s hs hsX
    exact hX (hsX ▸ (mem_filter.mp hs).2.1)

/- ## 3. Arithmetic with plain variables -/

theorem c7b_mul_le {X r N Y c e : ℝ} (hr0 : 0 ≤ r) (hr : N ^ 3 * r ≤ e) (hc : 0 ≤ c)
    (hY : 0 ≤ Y) (hX : X ≤ c * N ^ 3 * Y) : X * r ≤ c * Y * e := by
  calc X * r ≤ c * N ^ 3 * Y * r := mul_le_mul_of_nonneg_right hX hr0
    _ = c * Y * (N ^ 3 * r) := by ring
    _ ≤ c * Y * e := mul_le_mul_of_nonneg_left hr (mul_nonneg hc hY)

/-- The three means of the case `(3, 1)`: `w` is `W`, `r = 1/W`, `d = D₀`, `e ≥ N³/W`. -/
theorem c7b_ar31 {K a n w r d N e : ℝ} (hK : 0 ≤ K) (hwr : w * r = 1) (hr0 : 0 ≤ r)
    (ha : a ≤ 2 * N) (hn0 : 0 ≤ n) (hn : n ≤ 2 * N) (hN : 0 < N) (hd0 : 0 ≤ d) (hdN : d ≤ N)
    (hr : N ^ 3 * r ≤ e) :
    a * (n * w) * (n * w) * n * K * (d * r) ^ 3 ≤ 16 * K * (N * d ^ 3) * e ∧
    a * 1 * (n * w) * n * K * (d * r) ^ 2 ≤ 8 * K * d ^ 2 * e ∧
    a * 1 * 1 * n * K * (d * r) ^ 1 ≤ 4 * K * e := by
  have hn2 : n ^ 2 ≤ (2 * N) ^ 2 := pow_le_pow_left₀ hn0 hn 2
  have hn3 : n ^ 3 ≤ (2 * N) ^ 3 := pow_le_pow_left₀ hn0 hn 3
  have hN2 : 0 ≤ (2 * N) ^ 2 := by positivity
  have hN3 : 0 ≤ (2 * N) ^ 3 := by positivity
  have hKd3 : 0 ≤ K * d ^ 3 := mul_nonneg hK (pow_nonneg hd0 3)
  have hKd2 : 0 ≤ K * d ^ 2 := mul_nonneg hK (pow_nonneg hd0 2)
  refine ⟨?_, ?_, ?_⟩
  · have e1 : a * (n * w) * (n * w) * n * K * (d * r) ^ 3 = K * d ^ 3 * (a * n ^ 3 * r) := by
      linear_combination (K * d ^ 3 * a * n ^ 3 * r * (w * r + 1)) * hwr
    have h1 : a * n ^ 3 ≤ 16 * N ^ 3 * N := by
      have h := mul_le_mul_of_nonneg_right ha (pow_nonneg hn0 3)
      have h' := mul_le_mul_of_nonneg_left hn3 (by linarith : (0 : ℝ) ≤ 2 * N)
      have e : 2 * N * (2 * N) ^ 3 = 16 * N ^ 3 * N := by ring
      linarith
    have h2 := c7b_mul_le hr0 hr (by norm_num) hN.le h1
    rw [e1]
    have h3 := mul_le_mul_of_nonneg_left h2 hKd3
    have e2 : K * d ^ 3 * (16 * N * e) = 16 * K * (N * d ^ 3) * e := by ring
    linarith
  · have e1 : a * 1 * (n * w) * n * K * (d * r) ^ 2 = K * d ^ 2 * (a * n ^ 2 * r) := by
      linear_combination (K * d ^ 2 * a * n ^ 2 * r) * hwr
    have h1 : a * n ^ 2 ≤ 8 * N ^ 3 * 1 := by
      have h := mul_le_mul_of_nonneg_right ha (pow_nonneg hn0 2)
      have h' := mul_le_mul_of_nonneg_left hn2 (by linarith : (0 : ℝ) ≤ 2 * N)
      have e : 2 * N * (2 * N) ^ 2 = 8 * N ^ 3 * 1 := by ring
      linarith
    have h2 := c7b_mul_le hr0 hr (by norm_num) zero_le_one h1
    rw [e1]
    have h3 := mul_le_mul_of_nonneg_left h2 hKd2
    have e2 : K * d ^ 2 * (8 * 1 * e) = 8 * K * d ^ 2 * e := by ring
    linarith
  · have e1 : a * 1 * 1 * n * K * (d * r) ^ 1 = K * (a * n * d * r) := by ring
    have h1 : a * n * d ≤ 4 * N ^ 3 * 1 := by
      have h := mul_le_mul_of_nonneg_right ha hn0
      have h' := mul_le_mul_of_nonneg_left hn (by linarith : (0 : ℝ) ≤ 2 * N)
      have h4 : a * n ≤ 4 * N ^ 2 := by
        have e : 2 * N * (2 * N) = 4 * N ^ 2 := by ring
        linarith
      have h5 := mul_le_mul_of_nonneg_right h4 hd0
      have h6 := mul_le_mul_of_nonneg_left hdN (by positivity : (0 : ℝ) ≤ 4 * N ^ 2)
      have e : 4 * N ^ 2 * N = 4 * N ^ 3 * 1 := by ring
      linarith
    have h2 := c7b_mul_le hr0 hr (by norm_num) zero_le_one h1
    rw [e1]
    have h3 := mul_le_mul_of_nonneg_left h2 hK
    have e2 : K * (4 * 1 * e) = 4 * K * e := by ring
    linarith

/-- The three means of the case `(3, 0)`. -/
theorem c7b_ar30 {K K2 n w r d N e : ℝ} (hK : 0 ≤ K) (hK2 : 0 ≤ K2) (hwr : w * r = 1)
    (hr0 : 0 ≤ r) (hn0 : 0 ≤ n) (hn : n ≤ 2 * N) (hN : 0 < N) (hd0 : 0 ≤ d) (hdN : d ^ 2 ≤ N)
    (hr : N ^ 3 * r ≤ e) :
    1 * (n * w) * (n * w) * n * K * (d * r) ^ 3 ≤ 8 * K * d ^ 3 * e ∧
    1 * 1 * (n * w) * n * K * (d * r) ^ 2 ≤ 4 * K * e ∧
    (n * w) * K2 * (d * r) ^ 1 ≤ 2 * K2 * (N * d) := by
  have hn2 : n ^ 2 ≤ (2 * N) ^ 2 := pow_le_pow_left₀ hn0 hn 2
  have hn3 : n ^ 3 ≤ (2 * N) ^ 3 := pow_le_pow_left₀ hn0 hn 3
  have hKd3 : 0 ≤ K * d ^ 3 := mul_nonneg hK (pow_nonneg hd0 3)
  refine ⟨?_, ?_, ?_⟩
  · have e1 : 1 * (n * w) * (n * w) * n * K * (d * r) ^ 3 = K * d ^ 3 * (n ^ 3 * r) := by
      linear_combination (K * d ^ 3 * n ^ 3 * r * (w * r + 1)) * hwr
    have h1 : n ^ 3 ≤ 8 * N ^ 3 * 1 := by
      have e : (2 * N) ^ 3 = 8 * N ^ 3 * 1 := by ring
      linarith
    have h2 := c7b_mul_le hr0 hr (by norm_num) zero_le_one h1
    rw [e1]
    have h3 := mul_le_mul_of_nonneg_left h2 hKd3
    have e2 : K * d ^ 3 * (8 * 1 * e) = 8 * K * d ^ 3 * e := by ring
    linarith
  · have e1 : 1 * 1 * (n * w) * n * K * (d * r) ^ 2 = K * (n ^ 2 * d ^ 2 * r) := by
      linear_combination (K * n ^ 2 * d ^ 2 * r) * hwr
    have h1 : n ^ 2 * d ^ 2 ≤ 4 * N ^ 3 * 1 := by
      have h := mul_le_mul_of_nonneg_right hn2 (pow_nonneg hd0 2)
      have h' := mul_le_mul_of_nonneg_left hdN (by positivity : (0 : ℝ) ≤ (2 * N) ^ 2)
      have e : (2 * N) ^ 2 * N = 4 * N ^ 3 * 1 := by ring
      linarith
    have h2 := c7b_mul_le hr0 hr (by norm_num) zero_le_one h1
    rw [e1]
    have h3 := mul_le_mul_of_nonneg_left h2 hK
    have e2 : K * (4 * 1 * e) = 4 * K * e := by ring
    linarith
  · have e1 : (n * w) * K2 * (d * r) ^ 1 = K2 * (n * d) := by
      linear_combination (K2 * n * d) * hwr
    have h1 : n * d ≤ 2 * N * d := mul_le_mul_of_nonneg_right hn hd0
    rw [e1]
    have h3 := mul_le_mul_of_nonneg_left h1 hK2
    have e2 : K2 * (2 * N * d) = 2 * K2 * (N * d) := by ring
    linarith

/-- One threshold of Lemma T: `max(e²·mu, 100·log N) ≤ (e²·c + 100)·X·log N`. -/
theorem c7b_tau {mu c X l : ℝ} (hc : 0 ≤ c) (hX : 1 ≤ X) (hl : 1 ≤ l) (hmu : mu ≤ c * X * l) :
    max (Real.exp 2 * mu) (100 * l) ≤ (Real.exp 2 * c + 100) * X * l := by
  have he := (Real.exp_pos 2).le
  have hX0 : 0 ≤ X := by linarith
  have hl0 : 0 ≤ l := by linarith
  have hXl : l ≤ X * l := le_mul_of_one_le_left hl0 hX
  have h0 : 0 ≤ c * X * l := mul_nonneg (mul_nonneg hc hX0) hl0
  have h1 := mul_le_mul_of_nonneg_left hmu he
  have h2 := mul_nonneg he h0
  have e : (Real.exp 2 * c + 100) * X * l = Real.exp 2 * (c * X * l) + 100 * (X * l) := by ring
  rw [e]
  apply max_le <;> linarith

theorem c7b_prod_le {t0 t1 t2 b0 b1 b2 : ℝ} (h0 : 0 ≤ t0) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2)
    (l0 : t0 ≤ b0) (l1 : t1 ≤ b1) (l2 : t2 ≤ b2) : t0 * t1 * t2 ≤ b0 * b1 * b2 :=
  mul_le_mul (mul_le_mul l0 l1 h1 (h0.trans l0)) l2 h2
    (mul_nonneg (h0.trans l0) (h1.trans l1))

/-- The numbers `mu 0`, `mu 1`, `mu 2` as a function. -/
def c7b_mu (m0 m1 m2 : ℝ) (l : ℕ) : ℝ := if l = 0 then m0 else if l = 1 then m1 else m2

theorem c7b_mu_zero (m0 m1 m2 : ℝ) : c7b_mu m0 m1 m2 0 = m0 := rfl
theorem c7b_mu_one (m0 m1 m2 : ℝ) : c7b_mu m0 m1 m2 1 = m1 := rfl
theorem c7b_mu_two (m0 m1 m2 : ℝ) : c7b_mu m0 m1 m2 2 = m2 := rfl

theorem c7b_prod3 (f : ℕ → ℝ) : ∏ l ∈ Finset.range 3, f l = f 0 * f 1 * f 2 := by
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero, one_mul]

/-- The final inequality: `C·N·D₀^k·(log N)³ ≤ N^(1 + 15θ/2)` for large `N`, if `k < 15/2`. -/
theorem c7b_final (C : ℝ) (k : ℕ) (hk : (k : ℝ) < 15 / 2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      C * ((N : ℝ) * ((N : ℝ) ^ paperThin.θ) ^ k) * Real.log N ^ 3 ≤
        (N : ℝ) ^ (1 + 15 / 2 * paperThin.θ) := by
  have hθ : (0 : ℝ) < paperThin.θ := by norm_num [paperThin]
  obtain ⟨N₀, hN₀⟩ := asymPowLog C 1 (1 + k * paperThin.θ) (1 + 15 / 2 * paperThin.θ) 3 0
    one_pos (by nlinarith)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have h := hN₀ N ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  simp only [Real.rpow_zero, mul_one, one_mul] at h
  have e1 : (N : ℝ) * ((N : ℝ) ^ paperThin.θ) ^ k = (N : ℝ) ^ (1 + k * paperThin.θ) := by
    rw [Real.rpow_add hNpos, Real.rpow_one, mul_comm (k : ℝ), Real.rpow_mul hNpos.le,
      Real.rpow_natCast]
  have e2 : Real.log N ^ (3 : ℝ) = Real.log N ^ (3 : ℕ) := by
    exact_mod_cast Real.rpow_natCast (Real.log N) 3
  rw [e1, ← e2]
  exact h

/- ## 4. The union bound over `u` -/

theorem c7b_prob_sum (D : StageData) {C₁ : ℝ} {Nstar : ℕ} (hD : D.Hyp C₁ Nstar (6 / 5))
    (h3 : 3 ≤ D.N) (hn : D.n ≤ 2 * D.N) :
    ∑ _u ∈ uRange D, (1 + (D.Cand.card : ℝ)) ^ (3 - 1) * Real.exp (-(100 * Real.log D.N)) ≤
      1 / 100 := by
  have hN3 : (3 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast h3
  have hNpos : (0 : ℝ) < (D.N : ℝ) := by linarith
  rw [Finset.sum_const, nsmul_eq_mul]
  have hWn : D.Wn ≤ D.N ^ 4 := by
    have h1 : D.Wn ≤ D.P := by
      unfold StageData.Wn StageData.W
      omega
    exact h1.trans hD.hPhi
  have h1 : D.n * D.Wn ≤ 2 * D.N * D.N ^ 4 := Nat.mul_le_mul hn hWn
  have h3' : 2 * D.N * D.N ^ 4 = 2 * D.N ^ 5 := by ring
  have hb : D.A.card + 2 * (D.n * D.Wn) ≤ 6 * D.N ^ 5 := by
    have h2 : D.N ≤ D.N ^ 5 := Nat.le_self_pow (by norm_num) _
    have h4 := hD.card
    linarith
  have hcardN : (uRange D).card ≤ (6 * D.N ^ 5) ^ 4 :=
    (uRange_card_le D).trans (Nat.pow_le_pow_left hb 4)
  have hcard : ((uRange D).card : ℝ) ≤ 1296 * (D.N : ℝ) ^ 20 := by
    have h : ((uRange D).card : ℝ) ≤ ((6 * D.N ^ 5) ^ 4 : ℕ) := by exact_mod_cast hcardN
    push_cast at h
    have e : (6 * (D.N : ℝ) ^ 5) ^ 4 = 1296 * (D.N : ℝ) ^ 20 := by ring
    linarith
  have hCand : (D.Cand.card : ℝ) ≤ 2 * (D.N : ℝ) ^ 5 := by
    have h : D.Cand.card ≤ 2 * D.N ^ 5 := by
      rw [thin_card_cand]
      omega
    exact_mod_cast h
  have hone : (1 : ℝ) ≤ (D.N : ℝ) ^ 5 := one_le_pow₀ (by linarith)
  have hsq : (1 + (D.Cand.card : ℝ)) ^ (3 - 1) ≤ 9 * (D.N : ℝ) ^ 10 := by
    have h : 1 + (D.Cand.card : ℝ) ≤ 3 * (D.N : ℝ) ^ 5 := by linarith
    calc (1 + (D.Cand.card : ℝ)) ^ (3 - 1) = (1 + (D.Cand.card : ℝ)) ^ 2 := by norm_num
      _ ≤ (3 * (D.N : ℝ) ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
      _ = 9 * (D.N : ℝ) ^ 10 := by ring
  have hexp : Real.exp (-(100 * Real.log D.N)) = ((D.N : ℝ) ^ 100)⁻¹ := by
    have e1 : (D.N : ℝ) ^ (100 : ℝ) = (D.N : ℝ) ^ (100 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (D.N : ℝ) 100
    rw [← e1, ← Real.rpow_neg hNpos.le, Real.rpow_def_of_pos hNpos]
    congr 1
    ring
  rw [hexp]
  have h70 : (1166400 : ℝ) ≤ (D.N : ℝ) ^ 70 := by
    calc (1166400 : ℝ) ≤ 3 ^ 70 := by norm_num
      _ ≤ (D.N : ℝ) ^ 70 := pow_le_pow_left₀ (by norm_num) hN3 70
  have hpos100 : (0 : ℝ) < (D.N : ℝ) ^ 100 := by positivity
  calc ((uRange D).card : ℝ) * ((1 + (D.Cand.card : ℝ)) ^ (3 - 1) * ((D.N : ℝ) ^ 100)⁻¹)
      ≤ 1296 * (D.N : ℝ) ^ 20 * (9 * (D.N : ℝ) ^ 10 * ((D.N : ℝ) ^ 100)⁻¹) :=
        mul_le_mul hcard (mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hpos100.le))
          (by positivity) (by positivity)
    _ = 11664 * (D.N : ℝ) ^ 30 / (D.N : ℝ) ^ 100 := by ring
    _ ≤ 1 / 100 := by
        rw [div_le_div_iff₀ hpos100 (by norm_num)]
        have e : (D.N : ℝ) ^ 100 = (D.N : ℝ) ^ 30 * (D.N : ℝ) ^ 70 := by ring
        have h30 : (0 : ℝ) ≤ (D.N : ℝ) ^ 30 := by positivity
        have h := mul_le_mul_of_nonneg_left h70 h30
        rw [e]
        linarith

/- ## 5. The common end of the two cases -/

/-- A case with three candidates and at most one old coordinate follows from the bounds `mu` of
Lemma T and the final inequality. -/
theorem c7b_finish (o : ℕ) (ho : o ≤ 1)
    (h : ∀ C₁ : ℝ, 0 < C₁ → ∃ Nstar : ℕ, ∀ D : StageData, D.Hyp C₁ Nstar (6 / 5) →
      D.I.Nonempty → ∃ mu : ℕ → ℝ,
        (∀ u : ℤ, ∀ T : Finset (ℤ × ℤ), T ⊆ D.Cand → T.card < 3 →
          (((c7b_set D u 3 o).filter (fun t => T ⊆ t.cands)).card : ℝ) *
            ((D.keepProb paperThin.θ : ℝ≥0) : ℝ) ^ (3 - T.card) ≤ mu T.card) ∧
        (c7b_K2 : ℝ) * (3 : ℕ).factorial *
          ∏ l ∈ Finset.range 3, max (Real.exp 2 * mu l) (100 * Real.log D.N) ≤
            (D.N : ℝ) ^ (1 + 15 / 2 * paperThin.θ)) :
    CaseItem paperThin (6 / 5) 3 o := by
  apply thinItem_of_bad_events
  intro C₁ hC
  obtain ⟨N₁, hN₁⟩ := stageNumerics C₁ (6 / 5) paperThin.θ hC (by norm_num [paperThin])
    (by norm_num [paperThin])
  obtain ⟨N₂, hN₂⟩ := h C₁ hC
  refine ⟨max N₁ N₂, fun D hD hne => ?_⟩
  obtain ⟨h3, hlog, -, -, -, hn, -, -⟩ := hN₁ D (hD.mono (le_max_left _ _))
  obtain ⟨mu, hmu, hbound⟩ := hN₂ D (hD.mono (le_max_right _ _)) hne
  refine ⟨ℤ, uRange D, fun u ω => (c7b_K2 : ℝ) * (3 : ℕ).factorial *
      ∏ l ∈ Finset.range 3, max (Real.exp 2 * mu l) (100 * Real.log D.N) <
        (caseCount D (D.kept ω) u 3 o : ℝ), ?_, ?_⟩
  · intro ω hω
    unfold CaseEvent at hω
    push Not at hω
    obtain ⟨-, u, -, hu⟩ := hω
    have hmem : u ∈ uRange D := by
      by_contra hno
      have h0 := caseCount_eq_zero (D.kept_subset ω) hno 3 o
      rw [h0, Nat.cast_zero] at hu
      have hp := Real.rpow_nonneg (Nat.cast_nonneg D.N) (1 + 15 / 2 * paperThin.θ)
      linarith
    exact ⟨u, hmem, lt_of_le_of_lt hbound hu⟩
  · refine (Finset.sum_le_sum (fun u _ => c7b_lemT D paperThin.θ u 3 o c7b_K2 mu
      (100 * Real.log D.N) (by norm_num) (fun X => c7b_mult D hD.sidon u o ho X) (hmu u)
      (by linarith))).trans ?_
    exact c7b_prob_sum D hD h3 hn

/- ## 6. The case `i = 3`, `o = 1` -/

/-- **Lemma 5, case `i = 3`, `o = 1`** (paper §6, "i = 3" (i)). -/
theorem caseItem_31 : CaseItem paperThin (6 / 5) 3 1 := by
  apply c7b_finish 1 le_rfl
  intro C₁ hC
  obtain ⟨N₁, hN₁⟩ := stageNumerics C₁ (6 / 5) paperThin.θ hC (by norm_num [paperThin])
    (by norm_num [paperThin])
  obtain ⟨N₂, hN₂⟩ := c7b_final ((c7b_K2 : ℝ) * 6 *
    ((Real.exp 2 * (16 * c7b_K * 1.02 / C₁) + 100) *
      (Real.exp 2 * (8 * c7b_K * 1.02 / C₁) + 100) *
      (Real.exp 2 * (4 * c7b_K * 1.02 / C₁) + 100))) 5 (by norm_num)
  refine ⟨max N₁ N₂, fun D hD _ => ?_⟩
  obtain ⟨h3, hlog, -, heta, -, hn, hD0W, hkp⟩ := hN₁ D (hD.mono (le_max_left _ _))
  have hfin := hN₂ D.N ((le_max_right _ _).trans hD.hN)
  have hN3 : (3 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast h3
  have hNpos : (0 : ℝ) < (D.N : ℝ) := by linarith
  have hd1 : 1 ≤ D.D0 paperThin.θ :=
    Real.one_le_rpow (by linarith) (by norm_num [paperThin])
  have hd0 : 0 < D.D0 paperThin.θ := by linarith
  have hdN : D.D0 paperThin.θ ≤ (D.N : ℝ) :=
    asym_stage_D0_le_N D (by norm_num [paperThin]) (by omega)
  have hWr : (0 : ℝ) < ((D.W : ℤ) : ℝ) := lt_of_lt_of_le hd0 hD0W
  have hW0 : 0 ≤ D.W := by exact_mod_cast hWr.le
  have hWn := thin_Wn_cast D hW0
  have ha : (D.A.card : ℝ) ≤ 2 * (D.N : ℝ) := by exact_mod_cast hD.card
  have hn' : (D.n : ℝ) ≤ 2 * (D.N : ℝ) := by exact_mod_cast hn
  have heta' : (D.N : ℝ) ^ 3 * ((D.W : ℤ) : ℝ)⁻¹ ≤ 1.02 * Real.log D.N / C₁ := by
    rw [← div_eq_mul_inv]
    exact heta
  have hwr : ((D.W : ℤ) : ℝ) * ((D.W : ℤ) : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hWr.ne'
  have hr0 : 0 ≤ ((D.W : ℤ) : ℝ)⁻¹ := inv_nonneg.mpr hWr.le
  have hp : ((D.keepProb paperThin.θ : ℝ≥0) : ℝ) = D.D0 paperThin.θ * ((D.W : ℤ) : ℝ)⁻¹ := by
    rw [hkp, div_eq_mul_inv]
  have hdr : 0 ≤ D.D0 paperThin.θ * ((D.W : ℤ) : ℝ)⁻¹ := mul_nonneg hd0.le hr0
  have hK0 : (0 : ℝ) ≤ (c7b_K : ℝ) := Nat.cast_nonneg _
  have hlog0 : 0 ≤ Real.log D.N := by linarith
  obtain ⟨A0, A1, A2⟩ := c7b_ar31 (K := (c7b_K : ℝ)) (a := (D.A.card : ℝ)) (n := (D.n : ℝ))
    hK0 hwr hr0 ha (Nat.cast_nonneg _) hn' hNpos hd0.le hdN heta'
  refine ⟨c7b_mu (16 * c7b_K * ((D.N : ℝ) * D.D0 paperThin.θ ^ 3) * (1.02 * Real.log D.N / C₁))
    (8 * c7b_K * D.D0 paperThin.θ ^ 2 * (1.02 * Real.log D.N / C₁))
    (4 * c7b_K * (1.02 * Real.log D.N / C₁)), ?_, ?_⟩
  · intro u T _ hcard
    obtain ⟨c0, c1, c2⟩ := c7b_cnt31 D u T
    rw [hp]
    have hT3 : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
    rcases hT3 with h0 | h1 | h2
    · have hc : (((c7b_set D u 3 1).filter (fun t => T ⊆ t.cands)).card : ℝ) ≤
          (D.A.card : ℝ) * ((D.n : ℝ) * (D.Wn : ℝ)) * ((D.n : ℝ) * (D.Wn : ℝ)) * (D.n : ℝ) *
            (c7b_K : ℝ) := by
        have h' := c0 h0
        rw [thin_card_cand] at h'
        exact_mod_cast h'
      rw [hWn] at hc
      rw [h0, c7b_mu_zero]
      exact le_trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hdr _)) A0
    · have hc : (((c7b_set D u 3 1).filter (fun t => T ⊆ t.cands)).card : ℝ) ≤
          (D.A.card : ℝ) * 1 * ((D.n : ℝ) * (D.Wn : ℝ)) * (D.n : ℝ) * (c7b_K : ℝ) := by
        have h' := c1 h1
        rw [thin_card_cand] at h'
        exact_mod_cast h'
      rw [hWn] at hc
      rw [h1, c7b_mu_one]
      exact le_trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hdr _)) A1
    · have hc : (((c7b_set D u 3 1).filter (fun t => T ⊆ t.cands)).card : ℝ) ≤
          (D.A.card : ℝ) * 1 * 1 * (D.n : ℝ) * (c7b_K : ℝ) := by
        have h' := c2 h2
        exact_mod_cast h'
      rw [h2, c7b_mu_two]
      exact le_trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hdr _)) A2
  · rw [c7b_prod3, c7b_mu_zero, c7b_mu_one, c7b_mu_two]
    have hX0 : 1 ≤ (D.N : ℝ) * D.D0 paperThin.θ ^ 3 :=
      one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hd1)
    have hX1 : 1 ≤ D.D0 paperThin.θ ^ 2 := one_le_pow₀ hd1
    have t0 := c7b_tau (c := 16 * c7b_K * 1.02 / C₁) (X := (D.N : ℝ) * D.D0 paperThin.θ ^ 3)
      (l := Real.log D.N)
      (mu := 16 * c7b_K * ((D.N : ℝ) * D.D0 paperThin.θ ^ 3) * (1.02 * Real.log D.N / C₁))
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) (by norm_num)) hC.le) hX0 hlog
      (le_of_eq (by ring))
    have t1 := c7b_tau (c := 8 * c7b_K * 1.02 / C₁) (X := D.D0 paperThin.θ ^ 2)
      (l := Real.log D.N)
      (mu := 8 * c7b_K * D.D0 paperThin.θ ^ 2 * (1.02 * Real.log D.N / C₁))
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) (by norm_num)) hC.le) hX1 hlog
      (le_of_eq (by ring))
    have t2 := c7b_tau (c := 4 * c7b_K * 1.02 / C₁) (X := 1) (l := Real.log D.N)
      (mu := 4 * c7b_K * (1.02 * Real.log D.N / C₁))
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) (by norm_num)) hC.le) le_rfl hlog
      (le_of_eq (by ring))
    have hs0 : (0 : ℝ) ≤ 100 * Real.log D.N := by linarith
    have hprod := c7b_prod_le (le_trans hs0 (le_max_right _ _)) (le_trans hs0 (le_max_right _ _))
      (le_trans hs0 (le_max_right _ _)) t0 t1 t2
    have hfac : (((3 : ℕ).factorial : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac]
    have h1 := mul_le_mul_of_nonneg_left hprod
      (mul_nonneg (Nat.cast_nonneg c7b_K2) (by norm_num) : (0 : ℝ) ≤ (c7b_K2 : ℝ) * 6)
    refine h1.trans (le_trans (le_of_eq ?_) hfin)
    unfold StageData.D0
    ring

/- ## 7. The case `i = 3`, `o = 0` -/

/-- **Lemma 5, case `i = 3`, `o = 0`** (paper §6, "i = 3" (ii)). -/
theorem caseItem_30 : CaseItem paperThin (6 / 5) 3 0 := by
  apply c7b_finish 0 (by norm_num)
  intro C₁ hC
  obtain ⟨N₁, hN₁⟩ := stageNumerics C₁ (6 / 5) paperThin.θ hC (by norm_num [paperThin])
    (by norm_num [paperThin])
  obtain ⟨N₂, hN₂⟩ := c7b_final ((c7b_K2 : ℝ) * 6 *
    ((Real.exp 2 * (8 * c7b_K * 1.02 / C₁) + 100) *
      (Real.exp 2 * (4 * c7b_K * 1.02 / C₁) + 100) *
      (Real.exp 2 * (2 * c7b_K2) + 100))) 4 (by norm_num)
  refine ⟨max N₁ N₂, fun D hD _ => ?_⟩
  obtain ⟨h3, hlog, -, heta, -, hn, hD0W, hkp⟩ := hN₁ D (hD.mono (le_max_left _ _))
  have hfin := hN₂ D.N ((le_max_right _ _).trans hD.hN)
  have hN3 : (3 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast h3
  have hNpos : (0 : ℝ) < (D.N : ℝ) := by linarith
  have hd1 : 1 ≤ D.D0 paperThin.θ :=
    Real.one_le_rpow (by linarith) (by norm_num [paperThin])
  have hd0 : 0 < D.D0 paperThin.θ := by linarith
  have hd2N : D.D0 paperThin.θ ^ 2 ≤ (D.N : ℝ) := by
    unfold StageData.D0
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    calc (D.N : ℝ) ^ (paperThin.θ * ((2 : ℕ) : ℝ)) ≤ (D.N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [paperThin])
      _ = (D.N : ℝ) := Real.rpow_one _
  have hWr : (0 : ℝ) < ((D.W : ℤ) : ℝ) := lt_of_lt_of_le hd0 hD0W
  have hW0 : 0 ≤ D.W := by exact_mod_cast hWr.le
  have hWn := thin_Wn_cast D hW0
  have hn' : (D.n : ℝ) ≤ 2 * (D.N : ℝ) := by exact_mod_cast hn
  have heta' : (D.N : ℝ) ^ 3 * ((D.W : ℤ) : ℝ)⁻¹ ≤ 1.02 * Real.log D.N / C₁ := by
    rw [← div_eq_mul_inv]
    exact heta
  have hwr : ((D.W : ℤ) : ℝ) * ((D.W : ℤ) : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hWr.ne'
  have hr0 : 0 ≤ ((D.W : ℤ) : ℝ)⁻¹ := inv_nonneg.mpr hWr.le
  have hp : ((D.keepProb paperThin.θ : ℝ≥0) : ℝ) = D.D0 paperThin.θ * ((D.W : ℤ) : ℝ)⁻¹ := by
    rw [hkp, div_eq_mul_inv]
  have hdr : 0 ≤ D.D0 paperThin.θ * ((D.W : ℤ) : ℝ)⁻¹ := mul_nonneg hd0.le hr0
  have hK0 : (0 : ℝ) ≤ (c7b_K : ℝ) := Nat.cast_nonneg _
  have hK20 : (0 : ℝ) ≤ (c7b_K2 : ℝ) := Nat.cast_nonneg _
  have hlog0 : 0 ≤ Real.log D.N := by linarith
  obtain ⟨A0, A1, A2⟩ := c7b_ar30 (K := (c7b_K : ℝ)) (K2 := (c7b_K2 : ℝ)) (n := (D.n : ℝ))
    hK0 hK20 hwr hr0 (Nat.cast_nonneg _) hn' hNpos hd0.le hd2N heta'
  refine ⟨c7b_mu (8 * c7b_K * D.D0 paperThin.θ ^ 3 * (1.02 * Real.log D.N / C₁))
    (4 * c7b_K * (1.02 * Real.log D.N / C₁))
    (2 * c7b_K2 * ((D.N : ℝ) * D.D0 paperThin.θ)), ?_, ?_⟩
  · intro u T _ hcard
    obtain ⟨c0, c1, c2⟩ := c7b_cnt30 D hD.sidon u T
    rw [hp]
    have hT3 : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
    rcases hT3 with h0 | h1 | h2
    · have hc : (((c7b_set D u 3 0).filter (fun t => T ⊆ t.cands)).card : ℝ) ≤
          1 * ((D.n : ℝ) * (D.Wn : ℝ)) * ((D.n : ℝ) * (D.Wn : ℝ)) * (D.n : ℝ) *
            (c7b_K : ℝ) := by
        have h' := c0 h0
        rw [thin_card_cand] at h'
        exact_mod_cast h'
      rw [hWn] at hc
      rw [h0, c7b_mu_zero]
      exact le_trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hdr _)) A0
    · have hc : (((c7b_set D u 3 0).filter (fun t => T ⊆ t.cands)).card : ℝ) ≤
          1 * 1 * ((D.n : ℝ) * (D.Wn : ℝ)) * (D.n : ℝ) * (c7b_K : ℝ) := by
        have h' := c1 h1
        rw [thin_card_cand] at h'
        exact_mod_cast h'
      rw [hWn] at hc
      rw [h1, c7b_mu_one]
      exact le_trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hdr _)) A1
    · have hc : (((c7b_set D u 3 0).filter (fun t => T ⊆ t.cands)).card : ℝ) ≤
          ((D.n : ℝ) * (D.Wn : ℝ)) * (c7b_K2 : ℝ) := by
        have h' := c2 h2
        rw [thin_card_cand] at h'
        exact_mod_cast h'
      rw [hWn] at hc
      rw [h2, c7b_mu_two]
      exact le_trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hdr _)) A2
  · rw [c7b_prod3, c7b_mu_zero, c7b_mu_one, c7b_mu_two]
    have hX0 : 1 ≤ D.D0 paperThin.θ ^ 3 := one_le_pow₀ hd1
    have hX2 : 1 ≤ (D.N : ℝ) * D.D0 paperThin.θ :=
      one_le_mul_of_one_le_of_one_le (by linarith) hd1
    have t0 := c7b_tau (c := 8 * c7b_K * 1.02 / C₁) (X := D.D0 paperThin.θ ^ 3)
      (l := Real.log D.N)
      (mu := 8 * c7b_K * D.D0 paperThin.θ ^ 3 * (1.02 * Real.log D.N / C₁))
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) (by norm_num)) hC.le) hX0 hlog
      (le_of_eq (by ring))
    have t1 := c7b_tau (c := 4 * c7b_K * 1.02 / C₁) (X := 1) (l := Real.log D.N)
      (mu := 4 * c7b_K * (1.02 * Real.log D.N / C₁))
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) (by norm_num)) hC.le) le_rfl hlog
      (le_of_eq (by ring))
    have hm2 : 2 * (c7b_K2 : ℝ) * ((D.N : ℝ) * D.D0 paperThin.θ) ≤
        2 * (c7b_K2 : ℝ) * ((D.N : ℝ) * D.D0 paperThin.θ) * Real.log D.N :=
      le_mul_of_one_le_right
        (mul_nonneg (mul_nonneg (by norm_num) hK20) (mul_nonneg hNpos.le hd0.le)) hlog
    have t2 := c7b_tau (c := 2 * (c7b_K2 : ℝ)) (X := (D.N : ℝ) * D.D0 paperThin.θ)
      (l := Real.log D.N) (mu := 2 * (c7b_K2 : ℝ) * ((D.N : ℝ) * D.D0 paperThin.θ))
      (mul_nonneg (by norm_num) hK20) hX2 hlog hm2
    have hs0 : (0 : ℝ) ≤ 100 * Real.log D.N := by linarith
    have hprod := c7b_prod_le (le_trans hs0 (le_max_right _ _)) (le_trans hs0 (le_max_right _ _))
      (le_trans hs0 (le_max_right _ _)) t0 t1 t2
    have hfac : (((3 : ℕ).factorial : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac]
    have h1 := mul_le_mul_of_nonneg_left hprod
      (mul_nonneg (Nat.cast_nonneg c7b_K2) (by norm_num) : (0 : ℝ) ≤ (c7b_K2 : ℝ) * 6)
    refine h1.trans (le_trans (le_of_eq ?_) hfin)
    unfold StageData.D0
    ring

end T5

end Erdos1194Log
