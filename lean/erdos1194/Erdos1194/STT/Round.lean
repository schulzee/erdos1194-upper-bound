import Erdos1194.STT.Assembly

/-!
# Erdős 1194, upper side: the Round Lemma from the statements of the round (STT_PROOF §6.9, §7)

`roundLemma_of`: the statements `Numerics`, `RoundDeterministic`, `ClaimA`, `ClaimShrink`,
`DestroyInequality`, `ExpectY`, `Dist1`, `Dist2`, `DegOver`, `WeightRecursion` give `RoundLemma`.

Steps: the union bound of §6.9 (`exists_outcome`; the total failure probability is at most
`180·e^{-7} < 1`), Claim B from its parts (`claimB_of_not_badB`), the new state
(`exists_next`), and the proof of the Round Lemma of §7.
-/

namespace Erdos1194Log
namespace STT

open Finset Erdos207 Erdos207.FiniteLaw
open scoped NNReal

/- ## 1. Union bounds with real numbers -/

section Prob

variable {Ω : Type} [Fintype Ω]

theorem prob_or_le_real (L : FiniteLaw Ω) (P Q : Ω → Prop) {a b : ℝ}
    (hP : ((L.probability P : ℝ≥0) : ℝ) ≤ a) (hQ : ((L.probability Q : ℝ≥0) : ℝ) ≤ b) :
    ((L.probability (fun ω => P ω ∨ Q ω) : ℝ≥0) : ℝ) ≤ a + b := by
  have h : ((L.probability (fun ω => P ω ∨ Q ω) : ℝ≥0) : ℝ) ≤
      ((L.probability P : ℝ≥0) : ℝ) + ((L.probability Q : ℝ≥0) : ℝ) := by
    exact_mod_cast L.probability_or_le P Q
  linarith

theorem prob_exists_le_real (L : FiniteLaw Ω) {I : Type} (T : Finset I) (P : I → Ω → Prop)
    (b : I → ℝ) (h : ∀ i ∈ T, ((L.probability (P i) : ℝ≥0) : ℝ) ≤ b i) :
    ((L.probability (fun ω => ∃ i ∈ T, P i ω) : ℝ≥0) : ℝ) ≤ ∑ i ∈ T, b i := by
  have h' : ((L.probability (fun ω => ∃ i ∈ T, P i ω) : ℝ≥0) : ℝ) ≤
      ∑ i ∈ T, ((L.probability (P i) : ℝ≥0) : ℝ) := by
    exact_mod_cast L.probability_exists_le T P
  exact h'.trans (sum_le_sum h)

theorem prob_le_of_imp_false (L : FiniteLaw Ω) (P : Ω → Prop) (h : ∀ ω, ¬ P ω) {b : ℝ}
    (hb : 0 ≤ b) : ((L.probability P : ℝ≥0) : ℝ) ≤ b := by
  have h0 : L.probability P ≤ L.probability (fun _ => False) :=
    L.probability_mono (fun ω hω => h ω hω)
  rw [L.probability_false] at h0
  have h1 : ((L.probability P : ℝ≥0) : ℝ) ≤ 0 := by exact_mod_cast h0
  linarith

theorem exists_not_of_prob_lt_one (L : FiniteLaw Ω) (P : Ω → Prop)
    (h : ((L.probability P : ℝ≥0) : ℝ) < 1) : ∃ ω, ¬ P ω := by
  by_contra hnone
  have hall : ∀ ω, P ω := fun ω => by
    by_contra hω
    exact hnone ⟨ω, hω⟩
  have hP : P = fun _ => True := funext fun ω => propext ⟨fun _ => trivial, fun _ => hall ω⟩
  rw [hP, L.probability_true] at h
  simp at h

end Prob

variable {V K : Type} [DecidableEq V] [DecidableEq K]

/- ## 2. The bad event of Claim B and the union bound -/

/-- The union of the seven bad events of Claim B for `c` and `j` (§6.9). -/
def BadB (S : StarSystem V K) (ℓ : ℕ) (X : State V K) (o : X.Coord → Bool) (j : ℕ) (c : V) :
    Prop :=
  (X.Y S o j c : ℝ) < ((j : ℝ) - 1) * (X.kap ℓ + eps ℓ) * X.d S j c - 2 * X.err ℓ j ∨
  X.err ℓ j < (X.Dist1 S o j c : ℝ) ∨ X.err ℓ j < (X.Dist2 S o j c : ℝ) ∨
  X.err ℓ j < (X.Deg S o j c : ℝ) ∨ X.err ℓ j < (X.Over S o j c : ℝ) ∨
  (j ≤ 3 ∧ ¬ X.BiiEvent S ℓ o j c) ∨ ¬ X.BiiiEvent S ℓ o c

theorem eps_nonneg (ℓ : ℕ) : 0 ≤ eps ℓ := Real.rpow_nonneg (Nat.cast_nonneg ℓ) _

theorem State.err_nonneg (ℓ : ℕ) (X : State V K) (hom : 0 < X.om) (j : ℕ) : 0 ≤ X.err ℓ j := by
  unfold State.err delta
  have := eps_nonneg ℓ
  positivity

/-- `𝓡_5(c) = ∅`. -/
theorem State.Rj_five (S : StarSystem V K) (X : State V K) (h1 : X.J1 S) (h2 : X.J2 S) (c : V) :
    X.Rj S 5 c = ∅ := by
  refine eq_empty_of_forall_notMem (fun R hR => ?_)
  obtain ⟨hlive, -, hcard⟩ := mem_filter.mp hR
  have := (X.res_card S h1 h2 hlive).2
  omega

/-- Claim B for an outcome outside the bad events (uses Lemma R3). -/
theorem claimB_of_not_badB {k a ℓ : ℕ} (S : StarSystem V K) (X : State V K)
    (hT : Trimmed S k a ℓ) (hX : X.IsState S) (hR3 : DestroyInequality) {c : V}
    (hc : c ∈ X.listed) {j : ℕ} (hj2 : 2 ≤ j) (hj4 : j ≤ 4) (o : X.Coord → Bool)
    (hnb : ¬ BadB S ℓ X o j c) : X.ClaimBEvent S ℓ o j c := by
  simp only [BadB, not_or, not_lt, not_and, not_not] at hnb
  obtain ⟨hY, h1, h2, h3, h4, hbii, hbiii⟩ := hnb
  obtain ⟨hdet, -⟩ := hR3 k a V K S ℓ hT X hX c hc j hj2 hj4
  have hreal : (X.Y S o j c : ℝ) ≤ (X.Xj S o j c : ℝ) + (X.Dist1 S o j c : ℝ) +
      (X.Dist2 S o j c : ℝ) + (X.Deg S o j c : ℝ) + (X.Over S o j c : ℝ) := by
    exact_mod_cast hdet o
  refine ⟨?_, ?_, hbiii⟩
  · unfold State.BiEvent
    linarith
  · by_cases hj3 : j ≤ 3
    · exact hbii hj3
    · have hj : j = 4 := by omega
      subst hj
      unfold State.BiiEvent State.S1
      rw [X.Rj_five S hX.2.2.2.1 hX.2.2.2.2.1 c, sum_empty]
      have he := X.err_nonneg ℓ hX.2.2.1 4
      have hp : 0 ≤ X.pSel ℓ := by
        unfold State.pSel
        have := eps_nonneg ℓ
        positivity
      have : (0 : ℝ) ≤ ((4 : ℕ) : ℝ) * (X.d S (4 + 1) c : ℝ) * X.pSel ℓ := by positivity
      simpa using add_nonneg this he

theorem exp_seven_gt : (180 : ℝ) < Real.exp 7 := by
  have h1 : (2.5 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h7 : Real.exp 7 = Real.exp 1 ^ 7 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h7]
  calc (180 : ℝ) < 2.5 ^ 7 := by norm_num
    _ ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) h1.le 7

/-- `e^{-s} = e^{-7}·ℓ^{-(4a+4)}`. -/
theorem exp_neg_sPar (a ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Real.exp (-sPar a ℓ) = Real.exp (-7) * ((ℓ : ℝ) ^ (4 * a + 4))⁻¹ := by
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have h1 : (ℓ : ℝ) ^ (4 * a + 4) = Real.exp (((4 * a + 4 : ℕ) : ℝ) * Real.log ℓ) := by
    rw [Real.exp_nat_mul, Real.exp_log hℓ0]
  rw [h1, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  unfold sPar
  push_cast
  ring

/-- The count of §6.9: `|U| ≤ ℓ^(a+1)`, `|𝓛| ≤ ℓ^(a+1)`, `1 + |E| ≤ 3·ℓ^(a+1)`. -/
theorem card_bounds {k a ℓ : ℕ} (S : StarSystem V K) (X : State V K)
    (ctx : RoundCtx k a S ℓ X) :
    1 ≤ ℓ ∧ X.U.card ≤ ℓ ^ (a + 1) ∧ X.listed.card ≤ ℓ ^ (a + 1) ∧
      X.nE = 2 * X.listed.card := by
  obtain ⟨hU, -, hL⟩ := ctx.isState.1
  have hlam1 : 1 ≤ X.lam := ctx.isState.2.1
  have hlamℓ : X.lam ≤ ℓ := ctx.rc.2.2.2.1
  have hℓ : 1 ≤ ℓ := hlam1.trans hlamℓ
  have hUc : X.U.card ≤ ℓ ^ a := (card_le_card hU).trans ctx.trimmed.1
  have hpow : ℓ ^ a ≤ ℓ ^ (a + 1) := Nat.pow_le_pow_right hℓ (Nat.le_succ a)
  refine ⟨hℓ, hUc.trans hpow, ?_, ?_⟩
  · calc X.listed.card ≤ ∑ d ∈ X.U, (X.L d).card := card_biUnion_le
      _ = ∑ _d ∈ X.U, X.lam := sum_congr rfl (fun d hd => (hL d hd).2)
      _ = X.U.card * X.lam := by rw [sum_const, smul_eq_mul]
      _ ≤ ℓ ^ a * ℓ := Nat.mul_le_mul hUc hlamℓ
      _ = ℓ ^ (a + 1) := (pow_succ ℓ a).symm
  · unfold State.nE
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, mul_comm]

/-- §6.9: an outcome outside all bad events. -/
theorem exists_outcome {k a ℓ : ℕ} (S : StarSystem V K) (X : State V K)
    (ctx : RoundCtx k a S ℓ X)
    (hA : ∀ d ∈ X.U, (((X.law S ℓ).probability (fun o => ¬ X.ClaimAEvent S ℓ o d) : ℝ≥0) : ℝ) ≤
      3 * (1 + (X.nE : ℝ)) ^ 2 * Real.exp (-sPar a ℓ))
    (hB : ∀ c ∈ X.listed, ∀ j : ℕ, 2 ≤ j → j ≤ 4 →
      (((X.law S ℓ).probability (fun o => BadB S ℓ X o j c) : ℝ≥0) : ℝ) ≤
        (3 + 4 * (1 + (X.nE : ℝ)) + (1 + (X.nE : ℝ)) ^ 2 + (1 + (X.nE : ℝ)) ^ 3) *
          Real.exp (-sPar a ℓ)) :
    ∃ o : X.Coord → Bool, (∀ d ∈ X.U, X.ClaimAEvent S ℓ o d) ∧
      ∀ c ∈ X.listed, ∀ j : ℕ, 2 ≤ j → j ≤ 4 → ¬ BadB S ℓ X o j c := by
  obtain ⟨hℓ, hUc, hLc, hnE⟩ := card_bounds S X ctx
  -- the numbers
  have hN1 : (1 : ℝ) ≤ (ℓ : ℝ) ^ (a + 1) := one_le_pow₀ (by exact_mod_cast hℓ)
  have hu : (X.U.card : ℝ) ≤ (ℓ : ℝ) ^ (a + 1) := by exact_mod_cast hUc
  have hn : (X.listed.card : ℝ) ≤ (ℓ : ℝ) ^ (a + 1) := by exact_mod_cast hLc
  have hE : (X.nE : ℝ) = 2 * (X.listed.card : ℝ) := by exact_mod_cast hnE
  generalize hNdef : (ℓ : ℝ) ^ (a + 1) = N at hN1 hu hn
  generalize (X.U.card : ℝ) = u at hu
  have hn0 : (0 : ℝ) ≤ (X.listed.card : ℝ) := Nat.cast_nonneg _
  have hE1 : 1 + (X.nE : ℝ) ≤ 3 * N := by rw [hE]; linarith
  have hE0 : (1 : ℝ) ≤ 1 + (X.nE : ℝ) := by rw [hE]; linarith
  have hu0 : (0 : ℝ) ≤ u ∨ True := Or.inr trivial
  have hexp : Real.exp (-sPar a ℓ) = Real.exp (-7) * (N ^ 4)⁻¹ := by
    rw [exp_neg_sPar a ℓ hℓ, ← hNdef, ← pow_mul]
    congr 3
    ring
  have he0 : 0 ≤ Real.exp (-sPar a ℓ) := (Real.exp_pos _).le
  -- the union bound
  let J : Finset ℕ := {2, 3, 4}
  have hJ : ∀ j ∈ J, 2 ≤ j ∧ j ≤ 4 := by
    intro j hj
    have : j = 2 ∨ j = 3 ∨ j = 4 := by simpa [J] using hj
    omega
  have hbad := prob_or_le_real (X.law S ℓ)
    (fun o => ∃ d ∈ X.U, ¬ X.ClaimAEvent S ℓ o d)
    (fun o => ∃ c ∈ X.listed, ∃ j ∈ J, BadB S ℓ X o j c)
    (prob_exists_le_real (X.law S ℓ) X.U (fun d o => ¬ X.ClaimAEvent S ℓ o d) _ hA)
    (prob_exists_le_real (X.law S ℓ) X.listed (fun c o => ∃ j ∈ J, BadB S ℓ X o j c) _
      (fun c hc => prob_exists_le_real (X.law S ℓ) J (fun j o => BadB S ℓ X o j c) _
        (fun j hj => hB c hc j (hJ j hj).1 (hJ j hj).2)))
  have hlt : (∑ _d ∈ X.U, 3 * (1 + (X.nE : ℝ)) ^ 2 * Real.exp (-sPar a ℓ)) +
      ∑ _c ∈ X.listed, ∑ _j ∈ J,
        (3 + 4 * (1 + (X.nE : ℝ)) + (1 + (X.nE : ℝ)) ^ 2 + (1 + (X.nE : ℝ)) ^ 3) *
          Real.exp (-sPar a ℓ) < 1 := by
    have hJc : J.card = 3 := rfl
    simp only [sum_const, nsmul_eq_mul, hJc]
    generalize (1 + (X.nE : ℝ)) = E at hE1 hE0
    generalize (X.listed.card : ℝ) = n at hn hn0
    have hE2 : E ^ 2 ≤ (3 * N) ^ 2 := pow_le_pow_left₀ (by linarith) hE1 2
    have hE3 : E ^ 3 ≤ (3 * N) ^ 3 := pow_le_pow_left₀ (by linarith) hE1 3
    have hN2 : N ≤ N ^ 2 := by nlinarith
    have hN3 : N ^ 2 ≤ N ^ 3 := by nlinarith
    have hN4 : N ^ 3 ≤ N ^ 4 := by nlinarith
    have hcU : (X.U.card : ℝ) * (3 * E ^ 2) ≤ N * (27 * N ^ 2) := by
      have h0 : (0 : ℝ) ≤ (X.U.card : ℝ) := Nat.cast_nonneg _
      have hUle : (X.U.card : ℝ) ≤ N := by
        have := hUc
        rw [← hNdef]
        exact_mod_cast this
      have : 3 * E ^ 2 ≤ 27 * N ^ 2 := by nlinarith
      exact mul_le_mul hUle this (by positivity) (by linarith)
    have hcL : n * (((3 : ℕ) : ℝ) * (3 + 4 * E + E ^ 2 + E ^ 3)) ≤ N * (153 * N ^ 3) := by
      have : ((3 : ℕ) : ℝ) * (3 + 4 * E + E ^ 2 + E ^ 3) ≤ 153 * N ^ 3 := by
        push_cast
        nlinarith
      exact mul_le_mul hn this (by positivity) (by linarith)
    have htot : (X.U.card : ℝ) * (3 * E ^ 2) +
        n * (((3 : ℕ) : ℝ) * (3 + 4 * E + E ^ 2 + E ^ 3)) ≤ 180 * N ^ 4 := by nlinarith
    have hN4pos : (0 : ℝ) < N ^ 4 := by positivity
    have h7 : Real.exp (-7) * 180 < 1 := by
      rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos 7)]
      linarith [exp_seven_gt]
    calc (X.U.card : ℝ) * (3 * E ^ 2 * Real.exp (-sPar a ℓ)) +
          n * (((3 : ℕ) : ℝ) * ((3 + 4 * E + E ^ 2 + E ^ 3) * Real.exp (-sPar a ℓ)))
        = ((X.U.card : ℝ) * (3 * E ^ 2) + n * (((3 : ℕ) : ℝ) * (3 + 4 * E + E ^ 2 + E ^ 3))) *
          Real.exp (-sPar a ℓ) := by ring
      _ ≤ 180 * N ^ 4 * Real.exp (-sPar a ℓ) := mul_le_mul_of_nonneg_right htot he0
      _ = Real.exp (-7) * 180 := by
        rw [hexp]
        field_simp
      _ < 1 := h7
  obtain ⟨o, ho⟩ := exists_not_of_prob_lt_one (X.law S ℓ) _ (lt_of_le_of_lt hbad hlt)
  rw [not_or] at ho
  refine ⟨o, fun d hd => ?_, fun c hc j hj2 hj4 hbadB => ?_⟩
  · by_contra h
    exact ho.1 ⟨d, hd, h⟩
  · refine ho.2 ⟨c, hc, j, ?_, hbadB⟩
    have : j = 2 ∨ j = 3 ∨ j = 4 := by omega
    simpa [J] using this

/- ## 3. The new state -/

/-- Claim A for all classes gives a new state for the outcome `o`. -/
theorem exists_next (S : StarSystem V K) (ℓ : ℕ) (X : State V K) (hX : X.Struct S)
    (o : X.Coord → Bool) (hA : ∀ d ∈ X.U, X.ClaimAEvent S ℓ o d) :
    ∃ X' : State V K, X.IsNext S ℓ o X' := by
  classical
  have hsurv : ∀ d ∈ X.U, nextLam ℓ X.lam X.om ≤ (X.Surv S o d).card := by
    intro d hd
    have hsplit : (X.killedCount S o d) + (X.Surv S o d).card = (X.L d).card := by
      unfold State.killedCount State.Surv
      convert card_filter_add_card_filter_not (s := X.L d) (fun c => X.Killed S o c)
    rw [(hX.2.2 d hd).2] at hsplit
    have hreal : (X.killedCount S o d : ℝ) + ((X.Surv S o d).card : ℝ) = (X.lam : ℝ) := by
      exact_mod_cast hsplit
    have hk := hA d hd
    unfold State.ClaimAEvent State.theta State.kap at hk
    unfold nextLam
    rw [Nat.ceil_le]
    linarith
  have hex : ∀ d : K, ∃ t : Finset V, d ∈ X.Unew S o →
      t ⊆ X.Surv S o d ∧ t.card = nextLam ℓ X.lam X.om := by
    intro d
    by_cases hd : d ∈ X.Unew S o
    · obtain ⟨t, ht, htc⟩ := exists_subset_card_eq (hsurv d (mem_filter.mp hd).1)
      exact ⟨t, fun _ => ⟨ht, htc⟩⟩
    · exact ⟨∅, fun h => absurd h hd⟩
  choose L' hL' using hex
  refine ⟨⟨X.Unew S o, fun f => if h : X.Clean S o f then h.2.choose else X.m f, L',
    nextLam ℓ X.lam X.om, X.om * (1 - eps ℓ / 2)⟩, rfl, fun d hd => ?_, fun f _ hf => ?_,
    fun d hd => hL' d hd, rfl, rfl⟩
  · have hnc : ¬ X.Clean S o d := fun h => (mem_sdiff.mp hd).2 h.1
    simp only [dif_neg hnc]
  · simp only [dif_pos hf]
    have hmem : hf.2.choose ∈ ({hf.2.choose} : Finset V) := mem_singleton_self _
    rw [← hf.2.choose_spec.1] at hmem
    exact hmem

/- ## 4. The Round Lemma -/

/-- **The Round Lemma from the statements of the round** (STT_PROOF §6.9 and §7). -/
theorem roundLemma_of_parts (hNum : Numerics) (hR0 : RoundDeterministic) (hA : ClaimA)
    (hSh : ClaimShrink) (hR3 : DestroyInequality) (hY : ExpectY) (hD1 : Dist1) (hD2 : Dist2)
    (hDO : DegOver) (hW : WeightRecursion) : RoundLemma := by
  intro k a
  obtain ⟨ℓA, hA⟩ := hA k a
  obtain ⟨ℓSh, hSh⟩ := hSh k a
  obtain ⟨ℓY, hY⟩ := hY k a
  obtain ⟨ℓ1, hD1⟩ := hD1 k a
  obtain ⟨ℓ2, hD2⟩ := hD2 k a
  obtain ⟨ℓO, hDO⟩ := hDO k a
  obtain ⟨ℓW, hW⟩ := hW k a
  refine ⟨max ℓA (max ℓSh (max ℓY (max ℓ1 (max ℓ2 (max ℓO ℓW))))), ?_⟩
  intro V K _ _ S ℓ X hℓ ctx
  simp only [max_le_iff] at hℓ
  obtain ⟨hℓA, hℓSh, hℓY, hℓ1, hℓ2, hℓO, hℓW⟩ := hℓ
  have hXs := ctx.isState
  have num := hNum k a ℓ X.lam X.om ctx.hk ctx.ha ctx.rc
  have he0 : 0 ≤ Real.exp (-sPar a ℓ) := (Real.exp_pos _).le
  have hE0 : (0 : ℝ) ≤ 1 + (X.nE : ℝ) := by positivity
  -- the bad event of Claim B
  have hB : ∀ c ∈ X.listed, ∀ j : ℕ, 2 ≤ j → j ≤ 4 →
      (((X.law S ℓ).probability (fun o => BadB S ℓ X o j c) : ℝ≥0) : ℝ) ≤
        (3 + 4 * (1 + (X.nE : ℝ)) + (1 + (X.nE : ℝ)) ^ 2 + (1 + (X.nE : ℝ)) ^ 3) *
          Real.exp (-sPar a ℓ) := by
    intro c hc j hj2 hj4
    have p1 := hY V K S ℓ X hℓY ctx c hc j hj2 hj4
    have p2 := hD1 V K S ℓ X hℓ1 ctx c hc j hj2 hj4
    have p3 := hD2 V K S ℓ X hℓ2 ctx c hc j hj2 hj4
    obtain ⟨p4, p5⟩ := hDO V K S ℓ X hℓO ctx c hc j hj2 hj4
    obtain ⟨p6, p7⟩ := hSh V K S ℓ X hℓSh ctx c hc
    have p6' : (((X.law S ℓ).probability
        (fun o => j ≤ 3 ∧ ¬ X.BiiEvent S ℓ o j c) : ℝ≥0) : ℝ) ≤ Real.exp (-sPar a ℓ) := by
      by_cases hj3 : j ≤ 3
      · refine le_trans ?_ (p6 j hj2 hj3)
        exact_mod_cast (X.law S ℓ).probability_mono
          (P := fun o => j ≤ 3 ∧ ¬ X.BiiEvent S ℓ o j c)
          (Q := fun o => ¬ X.BiiEvent S ℓ o j c) (fun o ho => ho.2)
      · exact prob_le_of_imp_false _ _ (fun o ho => hj3 ho.1) he0
    have h := prob_or_le_real (X.law S ℓ) _ _ p1 (prob_or_le_real (X.law S ℓ) _ _ p2
      (prob_or_le_real (X.law S ℓ) _ _ p3 (prob_or_le_real (X.law S ℓ) _ _ p4
        (prob_or_le_real (X.law S ℓ) _ _ p5 (prob_or_le_real (X.law S ℓ) _ _ p6' p7)))))
    refine le_trans h (le_of_eq ?_)
    ring
  obtain ⟨o, hoA, hoB⟩ := exists_outcome S X ctx (fun d hd => hA V K S ℓ X hℓA ctx d hd) hB
  have hClaimB : ∀ c ∈ X.listed, ∀ j : ℕ, 2 ≤ j → j ≤ 4 → X.ClaimBEvent S ℓ o j c :=
    fun c hc j hj2 hj4 =>
      claimB_of_not_badB S X ctx.trimmed hXs hR3 hc hj2 hj4 o (hoB c hc j hj2 hj4)
  obtain ⟨X', hnext⟩ := exists_next S ℓ X hXs.1 o hoA
  obtain ⟨hstr, hJ1, hJ2, -, -⟩ := hR0 V K S ℓ X hXs o X' hnext
  have hJ3 := hW V K S ℓ X hℓW ctx o X' hnext hoA hClaimB
  obtain ⟨hU', hm', -, -, hlam', hom'⟩ := hnext
  refine ⟨X', ⟨hstr, ?_, ?_, hJ1, hJ2, hJ3⟩, ?_, hm', hlam', hom'⟩
  · -- `λ′ ≥ 1`
    rw [hlam']
    unfold nextLam
    have hpos : (0 : ℝ) < (X.lam : ℝ) * (1 - eps ℓ * X.om - gamma * eps ℓ) := by
      have h1 := num.n1a
      have h2 : (1 : ℝ) ≤ X.lam := num.lam_ge
      have : (0 : ℝ) < 1 - eps ℓ * X.om - gamma * eps ℓ := by linarith
      positivity
    exact Nat.ceil_pos.mpr hpos
  · -- `ω′ > 0`
    rw [hom']
    have h1 := num.eps_le
    have h2 := num.om_gt
    have : (0 : ℝ) < 1 - eps ℓ / 2 := by linarith
    have h3 : (0 : ℝ) < X.om := by linarith
    positivity
  · rw [hU']
    unfold State.Unew
    intro f hf
    simp only [mem_filter] at hf
    exact hf.1

end STT

open STT

/-- The Round Lemma from the statements of the round (acceptance form). -/
theorem roundLemma_of :
    STT.Numerics → STT.RoundDeterministic → STT.ClaimA → STT.ClaimShrink →
    STT.DestroyInequality → STT.ExpectY → STT.Dist1 → STT.Dist2 → STT.DegOver →
    STT.WeightRecursion → STT.RoundLemma :=
  roundLemma_of_parts

end Erdos1194Log
