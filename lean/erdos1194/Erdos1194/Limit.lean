import Erdos1194.Statements

/-!
# Erdős 1194, upper side: module L4b, the limit (complete proof, no `sorry`)

The union of the stages is a Sidon set of non-negative integers that represents every positive
integer; the shift by 1 gives a set of positive integers (`0 ∉ A`); the bound for `a_n` follows
from (R4), (R5) and the monotonicity of `x^3 / log x`.
-/

namespace Erdos1194Log

open Finset

/-- The limit set: the union of the stages, shifted by 1. -/
def limitSet (A : ℕ → Finset ℤ) : Set ℕ := {x | ∃ j, ((x : ℤ) - 1) ∈ A j}

/-- `x^3 / log x` is non-decreasing for `x ≥ 8`. -/
theorem cube_div_log_mono {x y : ℝ} (hx : 8 ≤ x) (hxy : x ≤ y) :
    x ^ 3 / Real.log x ≤ y ^ 3 / Real.log y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hlx : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx0).mpr (by have := Real.exp_one_lt_d9; linarith)
  have hly : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = y / x := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by rw [ht, le_div_iff₀ hx0]; linarith
  have hyt : y = x * t := by rw [ht]; field_simp
  have hlogt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlogy : Real.log y = Real.log x + Real.log t := by
    rw [hyt, Real.log_mul (ne_of_gt hx0) (by linarith)]
  have h5 : 0 ≤ t * (t - 1) * (t + 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have e : t ^ 3 - 1 = (t - 1) + t * (t - 1) * (t + 1) := by ring
  have h0 : 0 ≤ t ^ 3 - 1 := by linarith
  have h6 : (t ^ 3 - 1) * 1 ≤ (t ^ 3 - 1) * Real.log x := mul_le_mul_of_nonneg_left hlx h0
  have e2 : (t ^ 3 - 1) * Real.log x = t ^ 3 * Real.log x - Real.log x := by ring
  have h4 : Real.log y ≤ t ^ 3 * Real.log x := by rw [hlogy]; linarith
  calc x ^ 3 * Real.log y ≤ x ^ 3 * (t ^ 3 * Real.log x) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = y ^ 3 * Real.log x := by rw [hyt]; ring

/-- Module L4b. -/
theorem limit : Limit := by
  intro c N₀ P K A h8 hPbd hmono hInv hNew
  have hmonoA : ∀ i j, i ≤ j → A i ⊆ A j := by
    intro i j hij
    induction hij with
    | refl => exact Subset.refl _
    | step _ ih => exact ih.trans (hmono _)
  have hsid : ∀ {x y z w : ℤ} {i j k l : ℕ}, x ∈ A i → y ∈ A j → z ∈ A k → w ∈ A l →
      x + w = y + z → (x = y ∧ z = w) ∨ (x = z ∧ y = w) := by
    intro x y z w i j k l hx hy hz hw h
    exact (hInv (max (max i j) (max k l))).sidon
      x (hmonoA _ _ (le_trans (le_max_left i j) (le_max_left _ _)) hx)
      y (hmonoA _ _ (le_trans (le_max_right i j) (le_max_left _ _)) hy)
      z (hmonoA _ _ (le_trans (le_max_left k l) (le_max_right _ _)) hz)
      w (hmonoA _ _ (le_trans (le_max_right k l) (le_max_right _ _)) hw) h
  have hnonneg : ∀ {x : ℤ} {j : ℕ}, x ∈ A j → 0 ≤ x := fun h => ((hInv _).bd _ h).1
  have hcov : ∀ m : ℤ, 1 ≤ m → ∃ j, m ∈ diffs (A j) := by
    intro m hm
    refine ⟨m.toNat, (hInv m.toNat).cov m hm ?_⟩
    have h1 : m.toNat < 2 ^ m.toNat := Nat.lt_two_pow_self
    have h2 : 2 ^ m.toNat ≤ Nseq N₀ m.toNat := by
      unfold Nseq
      exact Nat.le_mul_of_pos_right _ (by omega)
    have h3 : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
    omega
  have As_sid : ∀ {a b c d : ℕ}, a ∈ limitSet A → b ∈ limitSet A → c ∈ limitSet A →
      d ∈ limitSet A → a + d = b + c → (a = b ∧ c = d) ∨ (a = c ∧ b = d) := by
    rintro a b c d ⟨i, ha⟩ ⟨j, hb⟩ ⟨k, hc⟩ ⟨l, hd⟩ h
    rcases hsid ha hb hc hd (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; constructor <;> omega
    · right; constructor <;> omega
  have mem_As : ∀ {u : ℤ} {j : ℕ}, u ∈ A j →
      (u + 1).toNat ∈ limitSet A ∧ (((u + 1).toNat : ℕ) : ℤ) = u + 1 := by
    intro u j hu
    have h0 := hnonneg hu
    have e : (((u + 1).toNat : ℕ) : ℤ) = u + 1 := Int.toNat_of_nonneg (by omega)
    refine ⟨⟨j, ?_⟩, e⟩
    rw [e, add_sub_cancel_right]
    exact hu
  have hrep : ∀ m : ℕ, 1 ≤ m → ∃ a ∈ limitSet A, ∃ b ∈ limitSet A, a = b + m := by
    intro m hm
    obtain ⟨j, hj⟩ := hcov m (by exact_mod_cast hm)
    obtain ⟨u, hu, v, hv, -, huv⟩ := mem_diffs.mp hj
    obtain ⟨hua, eu⟩ := mem_As hu
    obtain ⟨hva, ev⟩ := mem_As hv
    exact ⟨_, hua, _, hva, by omega⟩
  have surj : ∀ x : ℤ, x ≠ 0 → ∃ p ∈ (limitSet A).offDiag, ((p.1 : ℤ) - (p.2 : ℤ)) = x := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · obtain ⟨a, ha, b, hb, hab⟩ := hrep (-x).toNat (by omega)
      exact ⟨(b, a), Set.mem_offDiag.2 ⟨hb, ha, by omega⟩,
        by show ((b : ℤ) - (a : ℤ)) = x; omega⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := hrep x.toNat (by omega)
      exact ⟨(a, b), Set.mem_offDiag.2 ⟨ha, hb, by omega⟩,
        by show ((a : ℤ) - (b : ℤ)) = x; omega⟩
  have hpds : Erdos1194.IsPerfectDifferenceSetInt (limitSet A) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨j, hj⟩
      have := hnonneg hj
      omega
    · rintro ⟨a, b⟩ hab
      obtain ⟨-, -, hne⟩ := Set.mem_offDiag.1 hab
      show ((a : ℤ) - (b : ℤ)) ≠ 0
      omega
    · rintro ⟨a, b⟩ hab ⟨c', d⟩ hcd h
      obtain ⟨ha, hb, hne⟩ := Set.mem_offDiag.1 hab
      obtain ⟨hc, hd, -⟩ := Set.mem_offDiag.1 hcd
      have h' : ((a : ℤ) - (b : ℤ)) = (c' : ℤ) - (d : ℤ) := h
      have h'' : a + d = b + c' := by omega
      rcases As_sid ha hb hc hd h'' with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact absurd h1 hne
      · exact Prod.ext h1 h2
    · intro x hx
      obtain ⟨p, hp, hpx⟩ := surj x hx
      exact ⟨p, hp, hpx⟩
  have hN8 : ∀ j, (8 : ℝ) ≤ (Nseq N₀ j : ℝ) := fun j => by
    exact_mod_cast le_trans h8 (le_Nseq N₀ j)
  have hc0 : 0 ≤ c := by
    by_contra hneg
    push Not at hneg
    have hlog : 0 < Real.log (Nseq N₀ 0) := Real.log_pos (by linarith [hN8 0])
    have hpos : 0 < (Nseq N₀ 0 : ℝ) ^ 3 / Real.log (Nseq N₀ 0) :=
      div_pos (pow_pos (by linarith [hN8 0]) 3) hlog
    have h1 := hPbd 0
    have h2 : (0 : ℝ) ≤ P 0 := Nat.cast_nonneg _
    rw [mul_div_assoc] at h1
    nlinarith
  refine ⟨limitSet A, hpds, max (3 * c + 1) (3 * (P 0 : ℝ) + 1), ?_⟩
  rintro n hn a ⟨⟨ia, ha'⟩, b, ⟨ib, hb'⟩, hab⟩
  have hex : ∃ j, (n : ℤ) ∈ diffs (A j) := hcov n (by exact_mod_cast (by omega : 1 ≤ n))
  classical
  obtain ⟨j₀, hj₀mem, hmin⟩ : ∃ j, (n : ℤ) ∈ diffs (A j) ∧ ∀ i < j, (n : ℤ) ∉ diffs (A i) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  obtain ⟨x, hx, y, hy, hxy, hd⟩ := mem_diffs.mp hj₀mem
  have hxa : x = (a : ℤ) - 1 := by
    rcases hsid hx hy ha' hb' (by omega) with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact absurd h1 hxy
    · exact h1
  have hbd := ((hInv j₀).bd x hx).2
  have haR : (a : ℝ) ≤ 3 * (P j₀ : ℝ) + 1 := by
    have h1 : (a : ℤ) ≤ 3 * (P j₀ : ℤ) + 1 := by omega
    exact_mod_cast h1
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hg1 : 1 ≤ (n : ℝ) ^ 3 / Real.log n := by
    rw [le_div_iff₀ hlogn]
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
    nlinarith [sq_nonneg ((n : ℝ) - 1), sq_nonneg (n : ℝ)]
  have hg0 : 0 ≤ (n : ℝ) ^ 3 / Real.log n := by linarith
  have hfinal : ∀ C' : ℝ, C' ≤ max (3 * c + 1) (3 * (P 0 : ℝ) + 1) →
      (a : ℝ) ≤ C' * ((n : ℝ) ^ 3 / Real.log n) →
      (a : ℝ) ≤ max (3 * c + 1) (3 * (P 0 : ℝ) + 1) * (n : ℝ) ^ 3 / Real.log n := by
    intro C' hC' h
    rw [mul_div_assoc]
    exact h.trans (mul_le_mul_of_nonneg_right hC' hg0)
  cases j₀ with
  | zero =>
    apply hfinal (3 * (P 0 : ℝ) + 1) (le_max_right _ _)
    have h2 : (0 : ℝ) ≤ P 0 := Nat.cast_nonneg _
    nlinarith
  | succ j =>
    have hlt : (Nseq N₀ (j + 1) : ℤ) < n := hNew j n hj₀mem (by omega) (hmin j (Nat.lt_succ_self j))
    have hle : (Nseq N₀ (j + 1) : ℝ) ≤ n := by
      have h1 : (Nseq N₀ (j + 1) : ℤ) ≤ n := le_of_lt hlt
      exact_mod_cast h1
    have hmonoG := cube_div_log_mono (hN8 (j + 1)) hle
    have hP := hPbd (j + 1)
    rw [mul_div_assoc] at hP
    have hcG : c * ((Nseq N₀ (j + 1) : ℝ) ^ 3 / Real.log (Nseq N₀ (j + 1))) ≤
        c * ((n : ℝ) ^ 3 / Real.log n) := mul_le_mul_of_nonneg_left hmonoG hc0
    apply hfinal (3 * c + 1) (le_max_left _ _)
    linarith

end Erdos1194Log
