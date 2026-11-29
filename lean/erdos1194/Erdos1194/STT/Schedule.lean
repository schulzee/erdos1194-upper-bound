import Erdos1194.STT.Statements
import Erdos1194.Asymptotics

/-!
# Erdős 1194, upper side: Lemma S and the numerical conditions (module M4, package B5)

Proofs of two frozen statements of `STT/Statements.lean` and of the non-vacuity of the round
conditions:

* `numerics : STT.Numerics` — STT_PROOF §6.10: the round conditions (RC) give (n1)–(n13);
* `scheduleLemma : STT.ScheduleLemma` — STT_PROOF §4.2–§4.3: (E1)–(E3) for large `ℓ`, Lemma S;
* `roundCond_initial` — for large `ℓ` the initial data `λ = ℓ`, `ω = ω₀` satisfy (RC);
* `roundCond_nonvacuous` — (RC) is satisfiable for every `k, a ≥ 1`.

Helpers (prefix `sched_`):

* `sched_monoE`, `sched_monoL` — every monomial `k^a·u^b·w^d·s^c·ε` (resp. `k^a·u^b·s^c`) of lower
  degree is bounded by (E1) (resp. (E2′));
* `sched_numCond` — (n1)–(n13) for abstract real numbers `ε, ω, W, λ, s`;
* `sched_condE1`, `sched_condE2`, `sched_condE3` — (E1), (E2), (E3) for large `ℓ`;
* `sched_one_sub_ge_exp`, `sched_nextLam_le`, `sched_le_nextLam`, `sched_lamSeq_le`,
  `sched_lamSeq_ge_exp`, `sched_eps_mul_T` — the steps of the proof of Lemma S (c).
-/

namespace Erdos1194Log

open Finset
open STT

/- ## 1. Monomial bounds from (E1) and (E2′) -/

/-- (E1) bounds every monomial `k^a·u^b·w^d·s^c·ε` with `a ≤ 2`, `b + d ≤ 3`, `c ≤ 3`,
`0 ≤ u, w ≤ V`, by `10⁻⁷`. -/
theorem sched_monoE {k V s ε u w : ℝ} (hk : 1 ≤ k) (hV : 1 ≤ V) (hs : 7 ≤ s) (hε : 0 ≤ ε)
    (hu0 : 0 ≤ u) (huV : u ≤ V) (hw0 : 0 ≤ w) (hwV : w ≤ V)
    (hE : 10 ^ 7 * k ^ 2 * V ^ 3 * s ^ 3 * ε ≤ 1) {a b d c : ℕ} (ha : a ≤ 2) (hbd : b + d ≤ 3)
    (hc : c ≤ 3) : k ^ a * u ^ b * w ^ d * s ^ c * ε ≤ 1 / 10 ^ 7 := by
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have hV0 : (0 : ℝ) ≤ V := by linarith
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hs1 : (1 : ℝ) ≤ s := by linarith
  have h1 : k ^ a ≤ k ^ 2 := pow_le_pow_right₀ hk ha
  have h3 : s ^ c ≤ s ^ 3 := pow_le_pow_right₀ hs1 hc
  have h4 : u ^ b * w ^ d ≤ V ^ 3 :=
    calc u ^ b * w ^ d ≤ V ^ b * V ^ d :=
          mul_le_mul (pow_le_pow_left₀ hu0 huV b) (pow_le_pow_left₀ hw0 hwV d)
            (pow_nonneg hw0 _) (pow_nonneg hV0 _)
      _ = V ^ (b + d) := (pow_add V b d).symm
      _ ≤ V ^ 3 := pow_le_pow_right₀ hV hbd
  have h5 : k ^ a * (u ^ b * w ^ d) ≤ k ^ 2 * V ^ 3 :=
    mul_le_mul h1 h4 (mul_nonneg (pow_nonneg hu0 _) (pow_nonneg hw0 _)) (pow_nonneg hk0 _)
  have h6 : k ^ a * (u ^ b * w ^ d) * s ^ c ≤ k ^ 2 * V ^ 3 * s ^ 3 :=
    mul_le_mul h5 h3 (pow_nonneg hs0 _) (mul_nonneg (pow_nonneg hk0 _) (pow_nonneg hV0 _))
  have h7 := mul_le_mul_of_nonneg_right h6 hε
  have e : k ^ a * u ^ b * w ^ d * s ^ c * ε = k ^ a * (u ^ b * w ^ d) * s ^ c * ε := by ring
  have h8 : k ^ 2 * V ^ 3 * s ^ 3 * ε ≤ 1 / 10 ^ 7 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  rw [e]
  exact h7.trans h8

/-- (E2′) bounds every monomial `k^a·u^b·s^c` with `a ≤ 2`, `b ≤ 1`, `c ≤ 4`, `0 ≤ u ≤ V`, by
`x/10¹⁰` (`x = ε·λ`). -/
theorem sched_monoL {k V s x u : ℝ} (hk : 1 ≤ k) (hV : 1 ≤ V) (hs : 7 ≤ s)
    (hu0 : 0 ≤ u) (huV : u ≤ V) (hL : 10 ^ 10 * k ^ 2 * V * s ^ 4 ≤ x) {a b c : ℕ}
    (ha : a ≤ 2) (hb : b ≤ 1) (hc : c ≤ 4) : k ^ a * u ^ b * s ^ c ≤ x / 10 ^ 10 := by
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have hV0 : (0 : ℝ) ≤ V := by linarith
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hs1 : (1 : ℝ) ≤ s := by linarith
  have h1 : k ^ a ≤ k ^ 2 := pow_le_pow_right₀ hk ha
  have h3 : s ^ c ≤ s ^ 4 := pow_le_pow_right₀ hs1 hc
  have h2 : u ^ b ≤ V :=
    calc u ^ b ≤ V ^ b := pow_le_pow_left₀ hu0 huV b
      _ ≤ V ^ 1 := pow_le_pow_right₀ hV hb
      _ = V := pow_one V
  have h5 : k ^ a * u ^ b ≤ k ^ 2 * V :=
    mul_le_mul h1 h2 (pow_nonneg hu0 _) (pow_nonneg hk0 _)
  have h6 : k ^ a * u ^ b * s ^ c ≤ k ^ 2 * V * s ^ 4 :=
    mul_le_mul h5 h3 (pow_nonneg hs0 _) (mul_nonneg (pow_nonneg hk0 _) hV0)
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-- `e² ≤ 8`. -/
theorem sched_exp_two_le : Real.exp 2 ≤ 8 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h3 := Real.exp_pos 1
  rw [h2]
  nlinarith

/- ## 2. The numerical conditions (n1)–(n13) -/

/-- STT_PROOF §6.10 for abstract real numbers: (E1) and (E2′) with a bound `W ≥ ω` (the paper has
`W = ω₀`), `0 < ε ≤ 1`, `ω > 1/8`, `s ≥ 7`, `k ≥ 1` give (n1)–(n13). -/
theorem sched_numCond {k : ℕ} {ε ω W lam s : ℝ} (hk : 1 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hω : 1 / 8 < ω) (hωW : ω ≤ W) (hs : 7 ≤ s)
    (hE : 10 ^ 7 * (k : ℝ) ^ 2 * (1 + W) ^ 3 * s ^ 3 * ε ≤ 1)
    (hL : 10 ^ 10 * (k : ℝ) ^ 2 * (1 + W) * s ^ 4 ≤ ε * lam) :
    NumCond k ε ω lam s := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hω0 : 0 < ω := by linarith
  have hs0 : 0 < s := by linarith
  have hV : (1 : ℝ) ≤ 1 + W := by linarith
  have hu0 : (0 : ℝ) ≤ 1 + ω := by linarith
  have huV : 1 + ω ≤ 1 + W := by linarith
  have hwV : ω ≤ 1 + W := by linarith
  have mE : ∀ a b d c : ℕ, a ≤ 2 → b + d ≤ 3 → c ≤ 3 →
      (k : ℝ) ^ a * (1 + ω) ^ b * ω ^ d * s ^ c * ε ≤ 1 / 10 ^ 7 := fun a b d c ha hbd hc =>
    sched_monoE hkR hV hs hε0.le hu0 huV hω0.le hwV hE ha hbd hc
  have mL : ∀ a b c : ℕ, a ≤ 2 → b ≤ 1 → c ≤ 4 →
      (k : ℝ) ^ a * (1 + ω) ^ b * s ^ c ≤ ε * lam / 10 ^ 10 := fun a b c ha hb hc =>
    sched_monoL hkR hV hs hu0 huV hL ha hb hc
  have hx10 : (10 : ℝ) ^ 10 ≤ ε * lam := by
    have h := mL 0 0 0 (by norm_num) (by norm_num) (by norm_num)
    rw [le_div_iff₀ (by norm_num)] at h
    linarith
  have hlam0 : 0 < lam := by
    by_contra h
    have h' : lam ≤ 0 := not_lt.1 h
    have h2 := mul_nonneg hε0.le (neg_nonneg.2 h')
    have h3 : (0 : ℝ) < 10 ^ 10 := by norm_num
    linarith
  have hxlam : ε * lam ≤ lam := by
    have h := mul_le_mul_of_nonneg_right hε1 hlam0.le
    linarith
  have hlam1 : 1 ≤ lam := by
    have h3 : (1 : ℝ) ≤ 10 ^ 10 := by norm_num
    linarith
  have hy : ε * lam / 8 ≤ ε * ω * lam := by
    have h := mul_nonneg (sub_nonneg.2 hω.le) (mul_nonneg hε0.le hlam0.le)
    linarith
  have he : ∀ t : ℝ, 0 ≤ t → Real.exp 2 * t ≤ 8 * t := fun t ht =>
    mul_le_mul_of_nonneg_right sched_exp_two_le ht
  have hp0 : 0 ≤ ε / lam := div_nonneg hε0.le hlam0.le
  have hp1 : ε / lam ≤ 1 := by rw [div_le_one hlam0]; linarith
  have hpk2 : ε / lam * (k : ℝ) ^ 2 ≤ 1 / 10 ^ 10 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hlam0]
    have h := mL 2 0 0 (by norm_num) (by norm_num) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right hε1 (sq_nonneg (k : ℝ))
    linarith
  have hpk1 : ε / lam * (k : ℝ) ≤ 1 / 10 ^ 10 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hlam0]
    have h := mL 1 0 0 (by norm_num) (by norm_num) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right hε1 hk0.le
    linarith
  have hp2k : (ε / lam) ^ 2 * (k : ℝ) ≤ 1 / 10 ^ 10 := by
    have h := mul_le_mul_of_nonneg_right hp1 (mul_nonneg hp0 hk0.le)
    linarith
  have hg : gamma = 1 / 100 := rfl
  have hd : delta = 1 / 1000 := rfl
  refine
    { eps_pos := hε0
      eps_le := hε1
      om_gt := hω
      lam_ge := hlam1
      s_ge := hs
      k_ge := hk
      n1a := ?_
      n1b := ?_
      n2 := ?_
      n3 := ?_
      n4 := ?_
      n5a := ?_
      n5b := ?_
      n5c := ?_
      n6a := ?_
      n6b := ?_
      n6c := ?_
      n7 := ?_
      n8 := ?_
      n9a := ?_
      n9b := ?_
      n9c := ?_
      n10a := ?_
      n10b := ?_
      n10c := ?_
      n11a := ?_
      n11b := ?_
      n11c := ?_
      n11d := ?_
      n12a := ?_
      n12b := ?_
      n13a := ?_
      n13b := ?_
      n13c := ?_ }
  · -- n1a
    rw [hg]
    linarith [mE 0 0 1 0 (by norm_num) (by norm_num) (by norm_num)]
  · -- n1b
    linarith [mE 0 0 1 0 (by norm_num) (by norm_num) (by norm_num),
      mE 0 0 0 0 (by norm_num) (by norm_num) (by norm_num)]
  · -- n2
    rw [hg]
    have h1 := mE 0 2 0 0 (by norm_num) (by norm_num) (by norm_num)
    have h2 : (ω + 1 / 100) ^ 2 ≤ (1 + ω) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ε)
    have h4 : ε * ((1 + ω) ^ 2 * ε) ≤ ε * (1 / 10 ^ 7) :=
      mul_le_mul_of_nonneg_left (by linarith) hε0.le
    linarith
  · -- n3
    rw [hd, div_le_div_iff₀ hlam0 (by norm_num)]
    have h3 : (1000 : ℝ) ≤ 10 ^ 10 := by norm_num
    linarith
  · -- n4
    rw [hg]
    linarith [mL 1 1 1 (by norm_num) (by norm_num) (by norm_num)]
  · -- n5a
    rw [hg]
    linarith [mE 1 0 1 1 (by norm_num) (by norm_num) (by norm_num),
      he ((k : ℝ) * ε * ω * s) (by positivity)]
  · -- n5b
    rw [hg]
    linarith [mL 1 0 2 (by norm_num) (by norm_num) (by norm_num)]
  · -- n5c
    linarith [he (ε / lam * (k : ℝ)) (by positivity)]
  · -- n6a
    rw [hg]
    have h0 : 0 ≤ (k : ℝ) * ε * ω * s ^ 2 := by positivity
    linarith [mE 1 0 1 2 (by norm_num) (by norm_num) (by norm_num),
      he ((k : ℝ) * ε ^ 2 * ω * s ^ 2) (by positivity), mul_le_mul_of_nonneg_right hε1 h0]
  · -- n6b
    rw [hg]
    linarith [mL 1 0 3 (by norm_num) (by norm_num) (by norm_num)]
  · -- n6c
    linarith [he ((ε / lam) ^ 2 * (k : ℝ)) (by positivity)]
  · -- n7
    rw [hd]
    linarith [mL 2 0 1 (by norm_num) (by norm_num) (by norm_num),
      mL 1 0 1 (by norm_num) (by norm_num) (by norm_num)]
  · -- n8
    rw [hd]
    linarith [mL 1 0 1 (by norm_num) (by norm_num) (by norm_num)]
  · -- n9a
    rw [hd]
    linarith [mE 1 0 0 1 (by norm_num) (by norm_num) (by norm_num),
      he ((k : ℝ) * ε * s) (by positivity)]
  · -- n9b
    rw [hd]
    linarith [mL 1 0 2 (by norm_num) (by norm_num) (by norm_num)]
  · -- n9c
    linarith [he (ε / lam * (k : ℝ)) (by positivity)]
  · -- n10a
    rw [hd]
    linarith [mE 1 0 0 1 (by norm_num) (by norm_num) (by norm_num),
      he ((k : ℝ) * ε * s) (by positivity)]
  · -- n10b
    rw [hd]
    linarith [mL 1 0 2 (by norm_num) (by norm_num) (by norm_num)]
  · -- n10c
    linarith [mE 1 0 0 0 (by norm_num) (by norm_num) (by norm_num),
      he ((k : ℝ) * ε) (by positivity)]
  · -- n11a
    rw [hd]
    linarith [mE 2 0 1 3 (by norm_num) (by norm_num) (by norm_num),
      he ((k : ℝ) ^ 2 * ε * ω * s ^ 3) (by positivity)]
  · -- n11b
    rw [hd]
    linarith [mL 2 0 4 (by norm_num) (by norm_num) (by norm_num)]
  · -- n11c
    linarith [mE 1 0 1 0 (by norm_num) (by norm_num) (by norm_num),
      he ((k : ℝ) * ε * ω) (by positivity)]
  · -- n11d
    linarith [he (ε / lam * (k : ℝ) ^ 2) (by positivity)]
  · -- n12a
    rw [hd]
    linarith [mL 1 0 0 (by norm_num) (by norm_num) (by norm_num)]
  · -- n12b
    rw [hd]
    linarith [mL 2 0 1 (by norm_num) (by norm_num) (by norm_num)]
  · -- n13a
    rw [hd]
    linarith [mE 2 2 0 1 (by norm_num) (by norm_num) (by norm_num),
      he ((k : ℝ) ^ 2 * ε * (1 + ω) ^ 2 * s) (by positivity)]
  · -- n13b
    rw [hd]
    linarith [mL 2 0 2 (by norm_num) (by norm_num) (by norm_num)]
  · -- n13c
    linarith [mE 2 1 0 0 (by norm_num) (by norm_num) (by norm_num),
      he ((k : ℝ) ^ 2 * ε * (1 + ω)) (by positivity)]

/-- Basic facts on `ℓ` from `1/8 < ω₀`: `ℓ > 1`. -/
theorem sched_one_lt_of_om0 {ℓ : ℕ} (h : 1 / 8 < om0 ℓ) : (1 : ℝ) < ℓ := by
  by_contra hc
  have h1 : Real.log (ℓ : ℝ) ≤ 0 := Real.log_nonpos (Nat.cast_nonneg _) (not_lt.1 hc)
  unfold om0 alpha at h
  linarith

/-- `0 < ε` for `ℓ ≥ 1`. -/
theorem sched_eps_pos {ℓ : ℕ} (h : (1 : ℝ) ≤ ℓ) : 0 < eps ℓ :=
  Real.rpow_pos_of_pos (by linarith) _

/-- `ε ≤ 1` for `ℓ ≥ 1`. -/
theorem sched_eps_le_one {ℓ : ℕ} (h : (1 : ℝ) ≤ ℓ) : eps ℓ ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)

/-- `s ≥ 7` for `ℓ ≥ 1`. -/
theorem sched_sPar_ge (a : ℕ) {ℓ : ℕ} (h : (1 : ℝ) ≤ ℓ) : 7 ≤ sPar a ℓ := by
  have hL : 0 ≤ Real.log (ℓ : ℝ) := Real.log_nonneg h
  have ha : (0 : ℝ) ≤ 4 * (a : ℝ) + 4 := by positivity
  have := mul_nonneg ha hL
  unfold sPar
  linarith

/-- Module R5 (STT_PROOF §6.10): the round conditions give (n1)–(n13). -/
theorem numerics : STT.Numerics := by
  intro k a ℓ lam om hk _ h
  obtain ⟨h1, h2, _, _, h5, h6⟩ := h
  have hℓ : (1 : ℝ) < ℓ := sched_one_lt_of_om0 (lt_of_lt_of_le h1 h2)
  exact sched_numCond hk (sched_eps_pos hℓ.le) (sched_eps_le_one hℓ.le) h1 h2
    (sched_sPar_ge a hℓ.le) h6 h5

/- ## 3. The conditions (E1), (E2), (E3) for large `ℓ` -/

/-- `1 + ω₀ ≤ 2·log ℓ` and `1 + 8·ω₀ ≤ 2·log ℓ` and `s ≤ (4a + 11)·log ℓ` if `log ℓ ≥ 1`. -/
theorem sched_log_bounds (a : ℕ) {ℓ : ℕ} (hL : 1 ≤ Real.log (ℓ : ℝ)) :
    0 ≤ om0 ℓ ∧ 1 + om0 ℓ ≤ 2 * Real.log ℓ ∧ 1 + 8 * om0 ℓ ≤ 2 * Real.log ℓ ∧
      sPar a ℓ ≤ (4 * (a : ℝ) + 11) * Real.log ℓ := by
  unfold om0 alpha sPar
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  nlinarith

/-- (E1) for large `ℓ`; the threshold is at least 3. -/
theorem sched_condE1 (k a : ℕ) : ∃ ℓ₀ : ℕ, 3 ≤ ℓ₀ ∧ ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → CondE1 k a ℓ := by
  have hA : (0 : ℝ) < 4 * (a : ℝ) + 11 := by positivity
  have hC : (0 : ℝ) < 8 * 10 ^ 7 * ((k : ℝ) ^ 2 + 1) * (4 * (a : ℝ) + 11) ^ 3 := by positivity
  obtain ⟨N₀, h3, hN₀⟩ := asym_log_rpow_le_rpow ((6 : ℕ) : ℝ) (one_div_pos.2 hC)
    (show (0 : ℝ) < 1 / 3 by norm_num)
  refine ⟨N₀, h3, fun ℓ hℓ => ?_⟩
  have hL1 : 1 ≤ Real.log (ℓ : ℝ) := asym_one_le_log (le_trans h3 hℓ)
  have hℓ3 : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast le_trans h3 hℓ
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by linarith
  obtain ⟨hom, hV, _, hs⟩ := sched_log_bounds a hL1
  have hs7 : 7 ≤ sPar a ℓ := sched_sPar_ge a (by linarith)
  have hlog := hN₀ ℓ hℓ
  rw [Real.rpow_natCast] at hlog
  have hR : 0 < (ℓ : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hℓ0 _
  have hb : 10 ^ 7 * (k : ℝ) ^ 2 * (1 + om0 ℓ) ^ 3 * sPar a ℓ ^ 3 ≤ (ℓ : ℝ) ^ (1 / 3 : ℝ) := by
    have p1 : (1 + om0 ℓ) ^ 3 ≤ (2 * Real.log ℓ) ^ 3 := pow_le_pow_left₀ (by linarith) hV 3
    have p2 : sPar a ℓ ^ 3 ≤ ((4 * (a : ℝ) + 11) * Real.log ℓ) ^ 3 :=
      pow_le_pow_left₀ (by linarith) hs 3
    have p3 : (1 + om0 ℓ) ^ 3 * sPar a ℓ ^ 3 ≤
        (2 * Real.log ℓ) ^ 3 * ((4 * (a : ℝ) + 11) * Real.log ℓ) ^ 3 :=
      mul_le_mul p1 p2 (by positivity) (by positivity)
    have hk2 : (0 : ℝ) ≤ 10 ^ 7 * (k : ℝ) ^ 2 := by positivity
    have p4 := mul_le_mul_of_nonneg_left p3 hk2
    have p5 := mul_le_mul_of_nonneg_left hlog hC.le
    have p6 : 8 * 10 ^ 7 * ((k : ℝ) ^ 2 + 1) * (4 * (a : ℝ) + 11) ^ 3 *
        (1 / (8 * 10 ^ 7 * ((k : ℝ) ^ 2 + 1) * (4 * (a : ℝ) + 11) ^ 3) *
          (ℓ : ℝ) ^ (1 / 3 : ℝ)) = (ℓ : ℝ) ^ (1 / 3 : ℝ) := by
      field_simp
    have p7 : (0 : ℝ) ≤ 8 * 10 ^ 7 * (4 * (a : ℝ) + 11) ^ 3 * Real.log ℓ ^ 6 := by positivity
    nlinarith
  unfold CondE1
  have he : eps ℓ = ((ℓ : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
    unfold eps
    rw [Real.rpow_neg hℓ0.le]
  rw [he, ← div_eq_mul_inv, div_le_one hR]
  exact hb

/-- (E2) for large `ℓ`; the threshold is at least 3. -/
theorem sched_condE2 (k a : ℕ) : ∃ ℓ₀ : ℕ, 3 ≤ ℓ₀ ∧ ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → CondE2 k a ℓ := by
  have hA : (0 : ℝ) < 4 * (a : ℝ) + 11 := by positivity
  have hC : (0 : ℝ) < 2 * 10 ^ 10 * ((k : ℝ) ^ 2 + 1) * (4 * (a : ℝ) + 11) ^ 4 := by positivity
  obtain ⟨N₀, h3, hN₀⟩ := asym_log_rpow_le_rpow ((5 : ℕ) : ℝ) (one_div_pos.2 hC)
    (show (0 : ℝ) < 5 / 12 by norm_num)
  refine ⟨N₀, h3, fun ℓ hℓ => ?_⟩
  have hL1 : 1 ≤ Real.log (ℓ : ℝ) := asym_one_le_log (le_trans h3 hℓ)
  have hℓ3 : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast le_trans h3 hℓ
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by linarith
  obtain ⟨hom, hV, _, hs⟩ := sched_log_bounds a hL1
  have hs7 : 7 ≤ sPar a ℓ := sched_sPar_ge a (by linarith)
  have hlog := hN₀ ℓ hℓ
  rw [Real.rpow_natCast] at hlog
  have he : eps ℓ * (ℓ : ℝ) ^ (3 / 4 : ℝ) = (ℓ : ℝ) ^ (5 / 12 : ℝ) := by
    unfold eps
    rw [← Real.rpow_add hℓ0]
    norm_num
  unfold CondE2
  rw [he]
  have p2 : sPar a ℓ ^ 4 ≤ ((4 * (a : ℝ) + 11) * Real.log ℓ) ^ 4 :=
    pow_le_pow_left₀ (by linarith) hs 4
  have p3 : (1 + om0 ℓ) * sPar a ℓ ^ 4 ≤
      (2 * Real.log ℓ) * ((4 * (a : ℝ) + 11) * Real.log ℓ) ^ 4 :=
    mul_le_mul hV p2 (by positivity) (by positivity)
  have hk2 : (0 : ℝ) ≤ 10 ^ 10 * (k : ℝ) ^ 2 := by positivity
  have p4 := mul_le_mul_of_nonneg_left p3 hk2
  have p5 := mul_le_mul_of_nonneg_left hlog hC.le
  have p6 : 2 * 10 ^ 10 * ((k : ℝ) ^ 2 + 1) * (4 * (a : ℝ) + 11) ^ 4 *
      (1 / (2 * 10 ^ 10 * ((k : ℝ) ^ 2 + 1) * (4 * (a : ℝ) + 11) ^ 4) *
        (ℓ : ℝ) ^ (5 / 12 : ℝ)) = (ℓ : ℝ) ^ (5 / 12 : ℝ) := by
    field_simp
  have p7 : (0 : ℝ) ≤ 2 * 10 ^ 10 * (4 * (a : ℝ) + 11) ^ 4 * Real.log ℓ ^ 5 := by positivity
  nlinarith

/-- (E3) for large `ℓ`; the threshold is at least 3. -/
theorem sched_condE3 : ∃ ℓ₀ : ℕ, 3 ≤ ℓ₀ ∧ ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → CondE3 ℓ := by
  obtain ⟨N₀, _, hN₀⟩ := asym_log_le_rpow (show (0 : ℝ) < 1 / 4 by norm_num)
    (show (0 : ℝ) < 0.13 by norm_num)
  refine ⟨max 3 N₀, le_max_left _ _, fun ℓ hℓ => ?_⟩
  have hL1 : 1 ≤ Real.log (ℓ : ℝ) := asym_one_le_log (le_trans (le_max_left _ _) hℓ)
  obtain ⟨hom, _, hV, _⟩ := sched_log_bounds 0 hL1
  have hlog := hN₀ ℓ (le_trans (le_max_right _ _) hℓ)
  have h1 : (1 : ℝ) ≤ 1 + 8 * om0 ℓ := by linarith
  have h2 : (1 + 8 * om0 ℓ) ^ (0.04 : ℝ) ≤ (1 + 8 * om0 ℓ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  rw [Real.rpow_one] at h2
  unfold CondE3
  linarith

/- ## 4. The schedule: the list sizes `λ_i` -/

/-- `1 - x ≥ e^{-2x}` for `0 ≤ x ≤ 1/2`. -/
theorem sched_one_sub_ge_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  have h2 : 2 * x + 1 ≤ Real.exp (2 * x) := Real.add_one_le_exp _
  have h3 : 0 < 2 * x + 1 := by linarith
  rw [Real.exp_neg]
  calc (Real.exp (2 * x))⁻¹ ≤ (2 * x + 1)⁻¹ := inv_anti₀ h3 h2
    _ ≤ 1 - x := by
        rw [inv_le_iff_one_le_mul₀ h3]
        nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

/-- `λ′ ≤ λ` if `θ ≥ 0`. -/
theorem sched_nextLam_le (ℓ lam : ℕ) {om : ℝ} (h : 0 ≤ eps ℓ * om + gamma * eps ℓ) :
    nextLam ℓ lam om ≤ lam := by
  unfold nextLam
  rw [Nat.ceil_le]
  have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) lam) h
  nlinarith

/-- `λ·(1 - θ) ≤ λ′`. -/
theorem sched_le_nextLam (ℓ lam : ℕ) (om : ℝ) :
    (lam : ℝ) * (1 - (eps ℓ * om + gamma * eps ℓ)) ≤ nextLam ℓ lam om := by
  unfold nextLam
  have h := Nat.le_ceil ((lam : ℝ) * (1 - eps ℓ * om - gamma * eps ℓ))
  have e : (lam : ℝ) * (1 - (eps ℓ * om + gamma * eps ℓ)) =
      (lam : ℝ) * (1 - eps ℓ * om - gamma * eps ℓ) := by ring
  rw [e]
  exact h

/-- `λ_i ≤ ℓ` if every `θ_r` is non-negative. -/
theorem sched_lamSeq_le (ℓ : ℕ) (h : ∀ r, 0 ≤ eps ℓ * omSeq ℓ r + gamma * eps ℓ) (i : ℕ) :
    lamSeq ℓ i ≤ ℓ := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact le_trans (sched_nextLam_le ℓ _ (h i)) ih

/-- `λ_i ≥ ℓ·exp(-(4ω₀·(1 - q^i) + 2γ·ε·i))`, `q = 1 - ε/2`, if `0 ≤ θ_r ≤ 1/2` for every `r`.
The exponent is `2·Σ_{r<i} θ_r` in closed form. -/
theorem sched_lamSeq_ge_exp (ℓ : ℕ)
    (h0 : ∀ r, 0 ≤ eps ℓ * omSeq ℓ r + gamma * eps ℓ)
    (h1 : ∀ r, eps ℓ * omSeq ℓ r + gamma * eps ℓ ≤ 1 / 2) (i : ℕ) :
    (ℓ : ℝ) * Real.exp (-(4 * om0 ℓ * (1 - (1 - eps ℓ / 2) ^ i) + 2 * gamma * eps ℓ * i)) ≤
      lamSeq ℓ i := by
  induction i with
  | zero => simp [lamSeq]
  | succ i ih =>
    have e : -(4 * om0 ℓ * (1 - (1 - eps ℓ / 2) ^ (i + 1)) + 2 * gamma * eps ℓ * ((i + 1 : ℕ) : ℝ))
        = -(4 * om0 ℓ * (1 - (1 - eps ℓ / 2) ^ i) + 2 * gamma * eps ℓ * i) +
          -(2 * (eps ℓ * omSeq ℓ i + gamma * eps ℓ)) := by
      unfold omSeq
      push_cast
      ring
    rw [e, Real.exp_add, ← mul_assoc]
    have h2 := sched_one_sub_ge_exp (h0 i) (h1 i)
    have h3 := sched_le_nextLam ℓ (lamSeq ℓ i) (omSeq ℓ i)
    have h4 : (0 : ℝ) ≤ 1 - (eps ℓ * omSeq ℓ i + gamma * eps ℓ) := by linarith [h1 i]
    calc (ℓ : ℝ) * Real.exp (-(4 * om0 ℓ * (1 - (1 - eps ℓ / 2) ^ i) + 2 * gamma * eps ℓ * i)) *
          Real.exp (-(2 * (eps ℓ * omSeq ℓ i + gamma * eps ℓ)))
        ≤ (lamSeq ℓ i : ℝ) * (1 - (eps ℓ * omSeq ℓ i + gamma * eps ℓ)) :=
          mul_le_mul ih h2 (Real.exp_pos _).le (Nat.cast_nonneg _)
      _ ≤ (lamSeq ℓ (i + 1) : ℝ) := h3

/-- `ε·j < 2·log(8ω₀)` if `ω_j > 1/8` (`0 < ε ≤ 1`, `ω₀ > 0`). -/
theorem sched_eps_mul_T {ℓ : ℕ} (hε0 : 0 < eps ℓ) (hε1 : eps ℓ ≤ 1) (hom : 0 < om0 ℓ) {j : ℕ}
    (hj : 1 / 8 < omSeq ℓ j) : eps ℓ * j < 2 * Real.log (8 * om0 ℓ) := by
  have hq0 : 0 ≤ 1 - eps ℓ / 2 := by linarith
  have hq : 1 - eps ℓ / 2 ≤ Real.exp (-(eps ℓ / 2)) := by
    have := Real.add_one_le_exp (-(eps ℓ / 2))
    linarith
  have h1 : (1 - eps ℓ / 2) ^ j ≤ Real.exp ((j : ℝ) * (-(eps ℓ / 2))) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hq0 hq j
  have h2 : 1 / 8 < om0 ℓ * Real.exp ((j : ℝ) * (-(eps ℓ / 2))) :=
    lt_of_lt_of_le hj (mul_le_mul_of_nonneg_left h1 hom.le)
  have h3 : Real.exp (eps ℓ * j / 2) < 8 * om0 ℓ := by
    have e : (j : ℝ) * (-(eps ℓ / 2)) = -(eps ℓ * j / 2) := by ring
    rw [e, Real.exp_neg] at h2
    have hp := Real.exp_pos (eps ℓ * j / 2)
    have h4 : om0 ℓ * (Real.exp (eps ℓ * j / 2))⁻¹ * Real.exp (eps ℓ * j / 2) = om0 ℓ := by
      field_simp
    have h5 := mul_lt_mul_of_pos_right h2 hp
    rw [h4] at h5
    linarith
  have h6 := (Real.lt_log_iff_exp_lt (by linarith : (0 : ℝ) < 8 * om0 ℓ)).2 h3
  linarith

/- ## 5. Lemma S -/

/-- Lemma S for one `ℓ ≥ 3` with (E1), (E2), (E3) (STT_PROOF §4.3). -/
theorem sched_lemmaS {k a ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 3 ≤ ℓ) (hE1 : CondE1 k a ℓ)
    (hE2 : CondE2 k a ℓ) (hE3 : CondE3 ℓ) :
    ∃ T : ℕ, omSeq ℓ T ≤ 1 / 8 ∧ (∀ i, i < T → 1 / 8 < omSeq ℓ i) ∧
      (∀ i, omSeq ℓ i ≤ om0 ℓ) ∧
      (∀ i, eps ℓ * omSeq ℓ i + gamma * eps ℓ ≤ 1 / 10 ^ 7) ∧
      (∀ i, i ≤ T → (ℓ : ℝ) ^ (3 / 4 : ℝ) ≤ lamSeq ℓ i ∧ lamSeq ℓ i ≤ ℓ ∧
        10 ^ 10 * (k : ℝ) ^ 2 * (1 + om0 ℓ) * sPar a ℓ ^ 4 ≤ eps ℓ * lamSeq ℓ i) := by
  classical
  have hL1 : 1 ≤ Real.log (ℓ : ℝ) := asym_one_le_log hℓ
  have hℓ3 : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by linarith
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by linarith
  have hε0 : 0 < eps ℓ := sched_eps_pos hℓ1
  have hε1 : eps ℓ ≤ 1 := sched_eps_le_one hℓ1
  have hs7 : 7 ≤ sPar a ℓ := sched_sPar_ge a hℓ1
  have hom : 0 < om0 ℓ := by unfold om0 alpha; linarith
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hq0 : 0 ≤ 1 - eps ℓ / 2 := by linarith
  have hq1 : 1 - eps ℓ / 2 < 1 := by linarith
  have hg : gamma = 1 / 100 := rfl
  -- (a) `ω_i ≤ ω₀`, `ω_i ≥ 0`
  have hpow1 : ∀ i : ℕ, (1 - eps ℓ / 2) ^ i ≤ 1 := fun i => pow_le_one₀ hq0 hq1.le
  have hpow0 : ∀ i : ℕ, 0 ≤ (1 - eps ℓ / 2) ^ i := fun i => pow_nonneg hq0 i
  have homle : ∀ i, omSeq ℓ i ≤ om0 ℓ := fun i => by
    have := mul_le_mul_of_nonneg_left (hpow1 i) hom.le
    unfold omSeq
    linarith
  have hom0 : ∀ i, 0 ≤ omSeq ℓ i := fun i => by
    unfold omSeq
    exact mul_nonneg hom.le (hpow0 i)
  -- (b) `θ_i ≤ 10⁻⁷`
  have hV : (1 : ℝ) ≤ 1 + om0 ℓ := by linarith
  have hεV : eps ℓ * (1 + om0 ℓ) ≤ 1 / 10 ^ 7 := by
    have h := sched_monoE hkR hV hs7 hε0.le (by linarith : (0 : ℝ) ≤ 1 + om0 ℓ) le_rfl
      (by linarith : (0 : ℝ) ≤ 1 + om0 ℓ) le_rfl hE1 (a := 0) (b := 1) (d := 0) (c := 0)
      (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hθ0 : ∀ r, 0 ≤ eps ℓ * omSeq ℓ r + gamma * eps ℓ := fun r => by
    have := mul_nonneg hε0.le (hom0 r)
    rw [hg]
    linarith
  have hθ : ∀ r, eps ℓ * omSeq ℓ r + gamma * eps ℓ ≤ 1 / 10 ^ 7 := fun r => by
    have := mul_le_mul_of_nonneg_left (homle r) hε0.le
    rw [hg]
    linarith
  have hθ2 : ∀ r, eps ℓ * omSeq ℓ r + gamma * eps ℓ ≤ 1 / 2 := fun r => by
    have := hθ r
    have h7 : (1 : ℝ) / 10 ^ 7 ≤ 1 / 2 := by norm_num
    linarith
  -- the first round `T` with `ω_T ≤ 1/8`
  have hex : ∃ i, omSeq ℓ i ≤ 1 / 8 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 1 / 8) hom) hq1
    refine ⟨n, ?_⟩
    rw [lt_div_iff₀ hom] at hn
    unfold omSeq
    linarith
  refine ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_le.1 (Nat.find_min hex hi), homle,
    hθ, fun i hi => ?_⟩
  have hle : lamSeq ℓ i ≤ ℓ := sched_lamSeq_le ℓ hθ0 i
  -- (c) the lower bound
  have hlow : (ℓ : ℝ) ^ (3 / 4 : ℝ) ≤ lamSeq ℓ i := by
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0
      have h := Real.rpow_le_rpow_of_exponent_le hℓ1 (show (3 / 4 : ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one] at h
      simpa [lamSeq] using h
    · have hT : 1 ≤ Nat.find hex := le_trans hi0 hi
      have hj : 1 / 8 < omSeq ℓ (Nat.find hex - 1) :=
        not_le.1 (Nat.find_min hex (by omega))
      have h8 : 1 < 8 * om0 ℓ := by
        have := homle (Nat.find hex - 1)
        linarith
      have hεT := sched_eps_mul_T hε0 hε1 hom hj
      have hcast : ((Nat.find hex - 1 : ℕ) : ℝ) = (Nat.find hex : ℝ) - 1 := by
        rw [Nat.cast_sub hT]; simp
      rw [hcast] at hεT
      have hiT : (i : ℝ) ≤ (Nat.find hex : ℝ) := by exact_mod_cast hi
      have hεi : eps ℓ * i ≤ eps ℓ * (Nat.find hex : ℝ) :=
        mul_le_mul_of_nonneg_left hiT hε0.le
      -- (E3) in logarithmic form
      have h18 : (0 : ℝ) < 1 + 8 * om0 ℓ := by linarith
      have hlogE3 : Real.log 2 + 0.04 * Real.log (1 + 8 * om0 ℓ) ≤ 0.13 * Real.log ℓ := by
        have h := Real.log_le_log (by positivity) hE3
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos h18 _).ne',
          Real.log_rpow h18, Real.log_rpow hℓ0] at h
        exact h
      have hlog8 : Real.log (8 * om0 ℓ) ≤ Real.log (1 + 8 * om0 ℓ) :=
        Real.log_le_log (by linarith) (by linarith)
      have hlog8' : 0 ≤ Real.log (8 * om0 ℓ) := Real.log_nonneg h8.le
      have hlog2 := Real.log_two_gt_d9
      have hA : 4 * om0 ℓ * (1 - (1 - eps ℓ / 2) ^ i) + 2 * gamma * eps ℓ * i ≤
          Real.log ℓ / 4 := by
        have t1 : 4 * om0 ℓ * (1 - (1 - eps ℓ / 2) ^ i) ≤ 4 * om0 ℓ := by
          have := mul_nonneg hom.le (hpow0 i)
          linarith
        have t2 : 4 * om0 ℓ = 0.12 * Real.log ℓ := by unfold om0 alpha; ring
        rw [hg]
        norm_num at hlogE3 hlog2 t2 ⊢
        linarith
      have hge := sched_lamSeq_ge_exp ℓ hθ0 hθ2 i
      have hrp : (ℓ : ℝ) ^ (3 / 4 : ℝ) = (ℓ : ℝ) * Real.exp (-(Real.log ℓ / 4)) := by
        rw [Real.rpow_def_of_pos hℓ0]
        nth_rewrite 2 [← Real.exp_log hℓ0]
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hrp]
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hℓ0.le) hge
      linarith
  refine ⟨hlow, hle, ?_⟩
  -- (d)
  unfold CondE2 at hE2
  exact le_trans hE2 (mul_le_mul_of_nonneg_left hlow hε0.le)

/-- Lemma S with the conditions (E1)–(E3) (STT_PROOF §4.2–§4.3). -/
theorem scheduleLemma : STT.ScheduleLemma := by
  intro k a hk _
  obtain ⟨N₁, h31, hN₁⟩ := sched_condE1 k a
  obtain ⟨N₂, _, hN₂⟩ := sched_condE2 k a
  obtain ⟨N₃, _, hN₃⟩ := sched_condE3
  refine ⟨max N₁ (max N₂ N₃), fun ℓ hℓ => ?_⟩
  have h1 : N₁ ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have h2 : N₂ ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hℓ
  have h3 : N₃ ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hℓ
  exact ⟨hN₁ ℓ h1, hN₂ ℓ h2, hN₃ ℓ h3,
    sched_lemmaS hk (le_trans h31 h1) (hN₁ ℓ h1) (hN₂ ℓ h2) (hN₃ ℓ h3)⟩

/- ## 6. Non-vacuity of the round conditions -/

/-- `ω₀ > 1/8` for `ℓ ≥ 128` (`0.03·log 128 = 0.21·log 2 > 0.145`). -/
theorem sched_om0_gt {ℓ : ℕ} (hℓ : 128 ≤ ℓ) : 1 / 8 < om0 ℓ := by
  have h128 : (128 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have h1 : Real.log (128 : ℝ) ≤ Real.log ℓ := Real.log_le_log (by norm_num) h128
  have h2 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
    have e : (128 : ℝ) = 2 ^ 7 := by norm_num
    rw [e, Real.log_pow]
    norm_num
  have h3 := Real.log_two_gt_d9
  unfold om0 alpha
  norm_num at h3 ⊢
  linarith

/-- For large `ℓ` the initial data of the schedule (`λ = ℓ`, `ω = ω₀`) satisfy the round
conditions (RC). -/
theorem roundCond_initial (k a : ℕ) (hk : 1 ≤ k) (ha : 1 ≤ a) :
    ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → STT.RoundCond k a ℓ ℓ (om0 ℓ) := by
  obtain ⟨N, hN⟩ := scheduleLemma k a hk ha
  refine ⟨max N 128, fun ℓ hℓ => ?_⟩
  obtain ⟨hE1, _, _, T, _, _, _, _, hc⟩ := hN ℓ (le_trans (le_max_left _ _) hℓ)
  obtain ⟨h1, _, h3⟩ := hc 0 (Nat.zero_le _)
  exact ⟨sched_om0_gt (le_trans (le_max_right _ _) hℓ), le_rfl, h1, le_rfl, h3, hE1⟩

/-- The hypotheses of the probabilistic round statements are satisfiable: for every `k, a ≥ 1`
there are `ℓ`, `λ`, `ω` with (RC). -/
theorem roundCond_nonvacuous :
    ∀ k a : ℕ, 1 ≤ k → 1 ≤ a → ∃ ℓ lam : ℕ, ∃ om : ℝ, STT.RoundCond k a ℓ lam om := by
  intro k a hk ha
  obtain ⟨ℓ₀, h⟩ := roundCond_initial k a hk ha
  exact ⟨ℓ₀, ℓ₀, om0 ℓ₀, h ℓ₀ le_rfl⟩

end Erdos1194Log
