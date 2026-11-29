import Erdos1194.STT.Assembly

/-!
# Erdős 1194, upper side: Lemma R3, the deterministic inequality of (B-i) (STT_PROOF §6.2, §6.3)

Proved here (no `sorry`):

* `State.r3_sum_gW`, `State.r3_sum_GW`: the two double counts behind the identities (6.1), with an
  arbitrary weight (`Σ_{c′ ∈ N} g(c′)·φ(c′) = Σ_R Σ_{c′ ∈ 𝓞(R)} φ(c′)` and
  `Σ_{f ∈ U} G(f)·ψ(f) = Σ_R Σ_{c′ ∈ 𝓞(R)} ψ(cl c′)`);
* `State.r3_card_trueCauses`: the number of true causes for `R` is
  `|𝓞(R) ∩ Coin| + Σ_{c′} |P(c′) ∖ {c} ∩ Sel| + Σ_{c′} |L(cl c′) ∩ Sel|`;
* `State.r3_Y_eq`: `Y = Σ_R #(true causes for R)`;
* `State.r3_Deg_add_Over`: `Deg + Over = Σ_R C(m°_R, 2)`;
* `State.r3_Dist_eq`: `Dist₁ + Dist₂ = Σ_R Σ_{c′ ∈ 𝓞(R)} (n_f(n_f − 1) + β_f)`, `f = cl c′`;
* `State.r3_main`: the inequality of Lemma R3 (needs only the structure of the state);
* `State.r3_gW_le`, `State.r3_GW_le`, `State.r3_GW_self`, `State.r3_hW_le`: the bounds of the
  coefficients from (K2), (K3), (K4);
* `destroyInequality_of : STT.LocalBounds → STT.DestroyInequality`.

The proof of the main inequality is per conflict `R ∈ 𝓡_j(c)`, with `t` the number of true
causes: `t ≤ 1[R is counted in X_j] + Σ_{c′ ∈ 𝓞(R)} (n_f(n_f − 1) + β_f) + C(t, 2)`.  If `R` is
counted, this is `t ≤ 1 + C(t, 2)`.  If `R` is not counted, no cause of type z or b is true, and
every class `f = cl c′` is not clean, so `n_f ≤ n_f(n_f − 1) + β_f`.
-/

namespace Erdos1194Log
namespace STT

open Finset

variable {V K : Type} [DecidableEq V] [DecidableEq K]

/-- `t ≤ 1 + C(t, 2)` (the form of `1[m ≥ 1] ≥ m − C(m, 2)` that the proof uses). -/
theorem r3_le_one_add_choose (t : ℕ) : t ≤ 1 + t.choose 2 := by
  cases t with
  | zero => simp
  | succ n =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    omega

namespace State

variable (S : StarSystem V K) (X : State V K)

/- ## 1. Basic facts about lists, residues and `𝓞(R)` -/

/-- A candidate of the list of an unserved class `f` has the class `f`. -/
theorem r3_cl_of_mem_L (hS : X.Struct S) {f : K} (hf : f ∈ X.U) {c : V} (hc : c ∈ X.L f) :
    S.cl c = f :=
  (mem_filter.mp ((hS.2.2 f hf).1 hc)).2

/-- A listed candidate is in the list of its own class, and this class is unserved. -/
theorem r3_listed (hS : X.Struct S) {c : V} (hc : c ∈ X.listed) :
    S.cl c ∈ X.U ∧ c ∈ X.L (S.cl c) := by
  obtain ⟨f, hf, hcf⟩ := mem_biUnion.mp hc
  rw [X.r3_cl_of_mem_L S hS hf hcf]
  exact ⟨hf, hcf⟩

omit [DecidableEq K] in
/-- A candidate of the list of an unserved class is listed. -/
theorem r3_mem_listed {f : K} (hf : f ∈ X.U) {c : V} (hc : c ∈ X.L f) : c ∈ X.listed :=
  mem_biUnion.mpr ⟨f, hf, hc⟩

theorem r3_mem_Rj {j : ℕ} {c : V} {R : Finset V} :
    R ∈ X.Rj S j c ↔ R ∈ X.live S ∧ c ∈ X.res S R ∧ (X.res S R).card = j :=
  mem_filter

theorem r3_mem_others {c c' : V} {R : Finset V} :
    c' ∈ X.others S c R ↔ c' ∈ X.res S R ∧ c' ≠ c := by
  rw [others, mem_sdiff, mem_singleton]

/-- The members of `𝓞(R)` are listed. -/
theorem r3_others_listed {j : ℕ} {c : V} {R : Finset V} (hR : R ∈ X.Rj S j c) {c' : V}
    (hc' : c' ∈ X.others S c R) : c' ∈ X.listed :=
  ((X.mem_live S).mp ((X.r3_mem_Rj S).mp hR).1).2 ((X.r3_mem_others S).mp hc').1

/-- `|𝓞(R)| = j − 1` for `R ∈ 𝓡_j(c)`. -/
theorem r3_card_others {j : ℕ} {c : V} {R : Finset V} (hR : R ∈ X.Rj S j c) :
    (X.others S c R).card = j - 1 := by
  obtain ⟨-, hc, hj⟩ := (X.r3_mem_Rj S).mp hR
  rw [others, sdiff_singleton_eq_erase, card_erase_of_mem hc, hj]

/-- The class map is injective on `𝓞(R)` (Lemma D2). -/
theorem r3_others_injOn {j : ℕ} {c : V} {R : Finset V} (hR : R ∈ X.Rj S j c) :
    Set.InjOn S.cl (X.others S c R : Set V) :=
  (X.res_injOn S ((X.r3_mem_Rj S).mp hR).1).mono
    (by intro x hx; exact ((X.r3_mem_others S).mp (mem_coe.mp hx)).1)

/-- `P(c′)` is a set of listed candidates. -/
theorem r3_P_subset (c' : V) : X.P S c' ⊆ X.listed := filter_subset _ _

/-- The classes `f ∈ U` whose list meets `𝓞(R)` are the classes of the members of `𝓞(R)`. -/
theorem r3_classes_others (hS : X.Struct S) {j : ℕ} {c : V} {R : Finset V}
    (hR : R ∈ X.Rj S j c) :
    X.U.filter (fun f => (X.others S c R ∩ X.L f).Nonempty) = (X.others S c R).image S.cl := by
  ext f
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨hf, c', hc'⟩
    obtain ⟨h1, h2⟩ := mem_inter.mp hc'
    exact ⟨c', h1, X.r3_cl_of_mem_L S hS hf h2⟩
  · rintro ⟨c', hc', rfl⟩
    obtain ⟨hU, hL⟩ := X.r3_listed S hS (X.r3_others_listed S hR hc')
    exact ⟨hU, c', mem_inter.mpr ⟨hc', hL⟩⟩

/- ## 2. The double counts (6.1) with weights -/

/-- `Σ_{c′ ∈ N} g(c′)·φ(c′) = Σ_{R ∈ 𝓡_j(c)} Σ_{c′ ∈ 𝓞(R)} φ(c′)`. -/
theorem r3_sum_gW (j : ℕ) (c : V) (φ : V → ℕ) :
    ∑ c' ∈ X.nbr S j c, X.gW S j c c' * φ c' =
      ∑ R ∈ X.Rj S j c, ∑ c' ∈ X.others S c R, φ c' := by
  have h : ∀ c' ∈ X.nbr S j c, X.gW S j c c' * φ c' =
      ∑ R ∈ (X.Rj S j c).filter (fun R => c' ∈ X.others S c R), φ c' := by
    intro c' _
    rw [sum_const, smul_eq_mul, gW]
  rw [sum_congr rfl h]
  refine sum_comm' (fun c' R => ?_)
  rw [mem_filter, nbr, mem_biUnion]
  constructor
  · rintro ⟨-, hR, hc'⟩
    exact ⟨hc', hR⟩
  · rintro ⟨hc', hR⟩
    exact ⟨⟨R, hR, hc'⟩, hR, hc'⟩

/-- `Σ_{f ∈ U} G(f)·ψ(f) = Σ_{R ∈ 𝓡_j(c)} Σ_{c′ ∈ 𝓞(R)} ψ(cl c′)`. -/
theorem r3_sum_GW (hS : X.Struct S) (j : ℕ) (c : V) (ψ : K → ℕ) :
    ∑ f ∈ X.U, X.GW S j c f * ψ f =
      ∑ R ∈ X.Rj S j c, ∑ c' ∈ X.others S c R, ψ (S.cl c') := by
  have h : ∀ f ∈ X.U, X.GW S j c f * ψ f =
      ∑ R ∈ (X.Rj S j c).filter (fun R => (X.others S c R ∩ X.L f).Nonempty), ψ f := by
    intro f _
    rw [sum_const, smul_eq_mul, GW]
  rw [sum_congr rfl h]
  have h2 : ∑ f ∈ X.U, ∑ R ∈ (X.Rj S j c).filter
        (fun R => (X.others S c R ∩ X.L f).Nonempty), ψ f =
      ∑ R ∈ X.Rj S j c, ∑ f ∈ X.U.filter (fun f => (X.others S c R ∩ X.L f).Nonempty), ψ f := by
    refine sum_comm' (fun f R => ?_)
    rw [mem_filter, mem_filter]
    tauto
  rw [h2]
  refine sum_congr rfl (fun R hR => ?_)
  rw [X.r3_classes_others S hS hR, sum_image (X.r3_others_injOn S hR)]

/-- The first identity of (6.1): `Σ_{c′ ∈ N} g(c′) = (j − 1)·d_j(c)`. -/
theorem r3_sum_gW_eq (j : ℕ) (c : V) :
    ∑ c' ∈ X.nbr S j c, X.gW S j c c' = (j - 1) * X.d S j c := by
  have h := X.r3_sum_gW S j c (fun _ => 1)
  simp only [mul_one, sum_const, smul_eq_mul] at h
  rw [h, sum_congr rfl (fun R hR => X.r3_card_others S hR), sum_const, smul_eq_mul, d, mul_comm]

/-- The second identity of (6.1): `Σ_{f ∈ U} G(f) = (j − 1)·d_j(c)`. -/
theorem r3_sum_GW_eq (hS : X.Struct S) (j : ℕ) (c : V) :
    ∑ f ∈ X.U, X.GW S j c f = (j - 1) * X.d S j c := by
  have h := X.r3_sum_GW S hS j c (fun _ => 1)
  simp only [mul_one, sum_const, smul_eq_mul] at h
  rw [h, sum_congr rfl (fun R hR => X.r3_card_others S hR), sum_const, smul_eq_mul, d, mul_comm]

/- ## 3. The true causes -/

variable (o : X.Coord → Bool)

omit [DecidableEq K] in
theorem r3_true_mem_onVars {v : V} : (v, true) ∈ X.onVars o ↔ v ∈ X.Sel o := by
  simp [onVars]

omit [DecidableEq K] in
theorem r3_false_mem_onVars {v : V} : (v, false) ∈ X.onVars o ↔ v ∈ X.Coin o := by
  simp [onVars]

/-- The true causes for `R`, sorted by type. -/
theorem r3_trueCauses_eq (c : V) (R : Finset V) :
    X.trueCauses S o c R =
      ((X.others S c R ∩ X.Coin o).image Cause.z ∪
        (X.others S c R).biUnion
          (fun c' => (((X.P S c').erase c) ∩ X.Sel o).image (Cause.b c'))) ∪
        (X.others S c R).biUnion (fun c' => (X.L (S.cl c') ∩ X.Sel o).image (Cause.u c')) := by
  ext e
  simp only [trueCauses, causes, mem_filter, mem_union, mem_image, mem_biUnion, mem_inter]
  cases e with
  | z c' =>
    simp only [Cause.var, r3_false_mem_onVars, Cause.z.injEq, exists_eq_right, reduceCtorEq,
      and_false, exists_false, or_false]
  | b c' s =>
    simp only [Cause.var, r3_true_mem_onVars, Cause.b.injEq, reduceCtorEq, and_false,
      exists_false, false_or, or_false]
    constructor
    · rintro ⟨⟨a, ha, x, hx, rfl, rfl⟩, hs⟩
      exact ⟨a, ha, x, ⟨hx, hs⟩, rfl, rfl⟩
    · rintro ⟨a, ha, x, ⟨hx, hs⟩, rfl, rfl⟩
      exact ⟨⟨a, ha, x, hx, rfl, rfl⟩, hs⟩
  | u c' s =>
    simp only [Cause.var, r3_true_mem_onVars, Cause.u.injEq, reduceCtorEq, and_false,
      exists_false, false_or]
    constructor
    · rintro ⟨⟨a, ha, x, hx, rfl, rfl⟩, hs⟩
      exact ⟨a, ha, x, ⟨hx, hs⟩, rfl, rfl⟩
    · rintro ⟨a, ha, x, ⟨hx, hs⟩, rfl, rfl⟩
      exact ⟨⟨a, ha, x, hx, rfl, rfl⟩, hs⟩

/-- The number of true causes for `R`: type z, type b, type u. -/
theorem r3_card_trueCauses (c : V) (R : Finset V) :
    (X.trueCauses S o c R).card =
      (X.others S c R ∩ X.Coin o).card +
        ∑ c' ∈ X.others S c R, (((X.P S c').erase c) ∩ X.Sel o).card +
        ∑ c' ∈ X.others S c R, (X.L (S.cl c') ∩ X.Sel o).card := by
  have hzinj : Function.Injective (Cause.z : V → Cause V) := fun a b h => by injection h
  have hbinj : ∀ c' : V, Function.Injective (Cause.b c' : V → Cause V) :=
    fun c' a b h => by injection h
  have huinj : ∀ c' : V, Function.Injective (Cause.u c' : V → Cause V) :=
    fun c' a b h => by injection h
  rw [r3_trueCauses_eq, card_union_of_disjoint, card_union_of_disjoint,
    card_image_of_injective _ hzinj, card_biUnion, card_biUnion]
  · congr 1
    · congr 1
      exact sum_congr rfl (fun c' _ => card_image_of_injective _ (hbinj c'))
    · exact sum_congr rfl (fun c' _ => card_image_of_injective _ (huinj c'))
  · intro a _ b _ hab
    rw [Function.onFun, disjoint_left]
    intro e he he'
    obtain ⟨x, -, rfl⟩ := mem_image.mp he
    obtain ⟨y, -, hy⟩ := mem_image.mp he'
    injection hy with h1 h2
    exact hab h1.symm
  · intro a _ b _ hab
    rw [Function.onFun, disjoint_left]
    intro e he he'
    obtain ⟨x, -, rfl⟩ := mem_image.mp he
    obtain ⟨y, -, hy⟩ := mem_image.mp he'
    injection hy with h1 h2
    exact hab h1.symm
  · rw [disjoint_left]
    intro e he he'
    obtain ⟨x, -, rfl⟩ := mem_image.mp he
    obtain ⟨a, -, ha⟩ := mem_biUnion.mp he'
    obtain ⟨y, -, hy⟩ := mem_image.mp ha
    injection hy
  · rw [disjoint_left]
    intro e he he'
    obtain ⟨a, -, ha⟩ := mem_biUnion.mp he'
    obtain ⟨y, -, rfl⟩ := mem_image.mp ha
    rcases mem_union.mp he with h | h
    · obtain ⟨x, -, hx⟩ := mem_image.mp h
      injection hx
    · obtain ⟨b, -, hb⟩ := mem_biUnion.mp h
      obtain ⟨x, -, hx⟩ := mem_image.mp hb
      injection hx

/- ## 4. `Y`, `Deg + Over`, `Dist₁ + Dist₂` and `X_j` as sums over `𝓡_j(c)` -/

/-- `Y^z = Σ_R |𝓞(R) ∩ Coin|`. -/
theorem r3_Yz_eq (j : ℕ) (c : V) :
    X.Yz S o j c = ∑ R ∈ X.Rj S j c, (X.others S c R ∩ X.Coin o).card := by
  have h := X.r3_sum_gW S j c (fun c' => if c' ∈ X.Coin o then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [Yz, ← filter_mem_eq_inter, sum_filter, h]
  refine sum_congr rfl (fun R _ => ?_)
  rw [← filter_mem_eq_inter, card_filter]

/-- `Y^b = Σ_R Σ_{c′ ∈ 𝓞(R)} |P(c′) ∖ {c} ∩ Sel|`. -/
theorem r3_Yb_eq (j : ℕ) (c : V) :
    X.Yb S o j c =
      ∑ R ∈ X.Rj S j c, ∑ c' ∈ X.others S c R, (((X.P S c').erase c) ∩ X.Sel o).card := by
  rw [← X.r3_sum_gW S j c (fun c' => (((X.P S c').erase c) ∩ X.Sel o).card), Yb]
  have h : ∀ c' ∈ X.nbr S j c, X.gW S j c c' * (((X.P S c').erase c) ∩ X.Sel o).card =
      ∑ s ∈ ((X.P S c').erase c) ∩ X.Sel o, X.gW S j c c' := by
    intro c' _
    rw [sum_const, smul_eq_mul, mul_comm]
  rw [sum_congr rfl h]
  simp only [hW]
  refine sum_comm' (fun s c' => ?_)
  simp only [mem_filter, mem_inter, mem_erase]
  constructor
  · rintro ⟨⟨⟨hsc, -⟩, hsel⟩, hc', hP⟩
    exact ⟨⟨⟨hsc, hP⟩, hsel⟩, hc'⟩
  · rintro ⟨⟨⟨hsc, hP⟩, hsel⟩, hc'⟩
    exact ⟨⟨⟨hsc, X.r3_P_subset S c' hP⟩, hsel⟩, hc', hP⟩

/-- `Σ_{s ∈ 𝓛 ∩ Sel} ψ(cl s) = Σ_{f ∈ U} ψ(f)·n_f` with `n_f = |L(f) ∩ Sel|`. -/
theorem r3_sum_listed_sel (hS : X.Struct S) (ψ : K → ℕ) :
    ∑ s ∈ X.listed ∩ X.Sel o, ψ (S.cl s) = ∑ f ∈ X.U, ψ f * (X.L f ∩ X.Sel o).card := by
  have hmaps : ∀ s ∈ X.listed ∩ X.Sel o, S.cl s ∈ X.U := fun s hs =>
    (X.r3_listed S hS (mem_inter.mp hs).1).1
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl (fun f hf => ?_)
  have hset : (X.listed ∩ X.Sel o).filter (fun s => S.cl s = f) = X.L f ∩ X.Sel o := by
    ext s
    rw [mem_filter, mem_inter, mem_inter]
    constructor
    · rintro ⟨⟨hl, hsel⟩, rfl⟩
      exact ⟨(X.r3_listed S hS hl).2, hsel⟩
    · rintro ⟨hL, hsel⟩
      exact ⟨⟨X.r3_mem_listed hf hL, hsel⟩, X.r3_cl_of_mem_L S hS hf hL⟩
  rw [hset, mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl (fun s hs => by rw [X.r3_cl_of_mem_L S hS hf (mem_inter.mp hs).1])

/-- `Y^u = Σ_R Σ_{c′ ∈ 𝓞(R)} |L(cl c′) ∩ Sel|`. -/
theorem r3_Yu_eq (hS : X.Struct S) (j : ℕ) (c : V) :
    X.Yu S o j c = ∑ R ∈ X.Rj S j c, ∑ c' ∈ X.others S c R, (X.L (S.cl c') ∩ X.Sel o).card := by
  rw [Yu, X.r3_sum_listed_sel S o hS (fun f => X.GW S j c f),
    X.r3_sum_GW S hS j c (fun f => (X.L f ∩ X.Sel o).card)]

/-- `Y = Σ_R #(true causes for R)`. -/
theorem r3_Y_eq (hS : X.Struct S) (j : ℕ) (c : V) :
    X.Y S o j c = ∑ R ∈ X.Rj S j c, (X.trueCauses S o c R).card := by
  rw [Y, X.r3_Yz_eq S o j c, X.r3_Yb_eq S o j c, X.r3_Yu_eq S o hS j c, ← sum_add_distrib,
    ← sum_add_distrib]
  exact sum_congr rfl (fun R _ => (X.r3_card_trueCauses S o c R).symm)

/-- `Deg + Over = Σ_R C(m°_R, 2)`, `m°_R` the number of true causes for `R`. -/
theorem r3_Deg_add_Over (j : ℕ) (c : V) :
    X.Deg S o j c + X.Over S o j c =
      ∑ R ∈ X.Rj S j c, (X.trueCauses S o c R).card.choose 2 := by
  rw [Deg, Over, ← sum_add_distrib]
  refine sum_congr rfl (fun R _ => ?_)
  rw [card_filter_add_card_filter_not, card_powersetCard]

open Classical in
/-- The defect of the class `f`: `n_f·(n_f − 1) + β_f`. -/
noncomputable def r3Bad (f : K) : ℕ :=
  (X.L f ∩ X.Sel o).card * ((X.L f ∩ X.Sel o).card - 1) +
    ((X.L f ∩ X.Sel o).filter (fun s => X.Blocked S o s)).card

/-- `Dist₁ + Dist₂ = Σ_R Σ_{c′ ∈ 𝓞(R)} (n_f·(n_f − 1) + β_f)` with `f = cl c′`. -/
theorem r3_Dist_eq (hS : X.Struct S) (j : ℕ) (c : V) :
    X.Dist1 S o j c + X.Dist2 S o j c =
      ∑ R ∈ X.Rj S j c, ∑ c' ∈ X.others S c R, X.r3Bad S o (S.cl c') := by
  rw [← X.r3_sum_GW S hS j c (fun f => X.r3Bad S o f), Dist1, Dist2, ← sum_add_distrib]
  refine sum_congr rfl (fun f _ => ?_)
  rw [r3Bad, mul_add]

open Classical in
/-- `X_j(c)` as a sum of indicators. -/
theorem r3_Xj_eq (j : ℕ) (c : V) :
    X.Xj S o j c = ∑ R ∈ X.Rj S j c,
      if (∃ c' ∈ X.others S c R, X.Killed S o c' ∨ X.Clean S o (S.cl c')) then 1 else 0 := by
  rw [Xj, card_filter]

/- ## 5. The inequality for one conflict -/

/-- `1[f clean] ≥ n_f − n_f·(n_f − 1) − β_f`, in the form: a class of `U` that is not clean has
`n_f ≤ n_f·(n_f − 1) + β_f`. -/
theorem r3_not_clean {f : K} (hf : f ∈ X.U) (hnc : ¬ X.Clean S o f) :
    (X.L f ∩ X.Sel o).card ≤ X.r3Bad S o f := by
  classical
  rw [r3Bad]
  rcases Nat.lt_or_ge (X.L f ∩ X.Sel o).card 2 with hlt | hge
  · rcases Nat.eq_zero_or_pos (X.L f ∩ X.Sel o).card with h0 | hpos
    · rw [h0]
      exact Nat.zero_le _
    · have h1 : (X.L f ∩ X.Sel o).card = 1 := by omega
      obtain ⟨s, hs⟩ := card_eq_one.mp h1
      have hbl : X.Blocked S o s := by
        by_contra hnb
        exact hnc ⟨hf, s, hs, hnb⟩
      have hmem : s ∈ (X.L f ∩ X.Sel o).filter (fun s => X.Blocked S o s) :=
        mem_filter.mpr ⟨by rw [hs]; exact mem_singleton_self s, hbl⟩
      have hpos' := card_pos.mpr ⟨s, hmem⟩
      omega
  · have h : (X.L f ∩ X.Sel o).card * 1 ≤
        (X.L f ∩ X.Sel o).card * ((X.L f ∩ X.Sel o).card - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- A true cause of type z or b kills `c′`: (z) `Z_{c′} = 1`. -/
theorem r3_killed_of_coin {c' : V} (h : c' ∈ X.Coin o) : X.Killed S o c' := Or.inr h

/-- A true cause of type b blocks `c′`: the live conflict with residue `{c′, s}` and `s ∈ Sel`. -/
theorem r3_blocked_of_partner {c' s : V} (hP : s ∈ X.P S c') (hs : s ∈ X.Sel o) :
    X.Blocked S o c' := by
  obtain ⟨-, -, R, hR, hres⟩ := mem_filter.mp hP
  refine ⟨R, hR, ?_, ?_⟩
  · rw [hres]
    exact mem_insert_self _ _
  · intro x hx
    rw [hres, mem_sdiff, mem_insert, mem_singleton, mem_singleton] at hx
    rcases hx.1 with h | h
    · exact absurd h hx.2
    · rw [h]
      exact hs

open Classical in
/-- The inequality (6.2) for one conflict `R ∈ 𝓡_j(c)`. -/
theorem r3_per_conflict (hS : X.Struct S) {j : ℕ} {c : V} {R : Finset V}
    (hR : R ∈ X.Rj S j c) :
    (X.trueCauses S o c R).card ≤
      (if (∃ c' ∈ X.others S c R, X.Killed S o c' ∨ X.Clean S o (S.cl c')) then 1 else 0) +
        ∑ c' ∈ X.others S c R, X.r3Bad S o (S.cl c') +
        (X.trueCauses S o c R).card.choose 2 := by
  by_cases hX : ∃ c' ∈ X.others S c R, X.Killed S o c' ∨ X.Clean S o (S.cl c')
  · rw [if_pos hX]
    have h := r3_le_one_add_choose (X.trueCauses S o c R).card
    omega
  · rw [if_neg hX]
    have hno : ∀ c' ∈ X.others S c R, ¬ X.Killed S o c' ∧ ¬ X.Clean S o (S.cl c') := by
      intro c' hc'
      constructor
      · intro hk
        exact hX ⟨c', hc', Or.inl hk⟩
      · intro hcl
        exact hX ⟨c', hc', Or.inr hcl⟩
    have hz : (X.others S c R ∩ X.Coin o).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨h1, h2⟩ := mem_inter.mp hx
      exact (hno x h1).1 (X.r3_killed_of_coin S o h2)
    have hb : ∑ c' ∈ X.others S c R, (((X.P S c').erase c) ∩ X.Sel o).card = 0 := by
      refine sum_eq_zero (fun c' hc' => ?_)
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro s hs
      obtain ⟨h1, h2⟩ := mem_inter.mp hs
      exact (hno c' hc').1 (Or.inl (X.r3_blocked_of_partner S o (mem_erase.mp h1).2 h2))
    have hu : ∑ c' ∈ X.others S c R, (X.L (S.cl c') ∩ X.Sel o).card ≤
        ∑ c' ∈ X.others S c R, X.r3Bad S o (S.cl c') := by
      refine sum_le_sum (fun c' hc' => ?_)
      exact X.r3_not_clean S o (X.r3_listed S hS (X.r3_others_listed S hR hc')).1 (hno c' hc').2
    rw [X.r3_card_trueCauses S o c R, hz, hb]
    omega

/-- Lemma R3, the inequality: `Y ≤ X_j + Dist₁ + Dist₂ + Deg + Over` for every outcome.  Only the
structure of the state is needed (`U ⊆ classes`, `L(d) ⊆ L₀(d)`). -/
theorem r3_main (hS : X.Struct S) (j : ℕ) (c : V) :
    X.Y S o j c ≤
      X.Xj S o j c + X.Dist1 S o j c + X.Dist2 S o j c + X.Deg S o j c + X.Over S o j c := by
  classical
  have h1 := X.r3_Y_eq S o hS j c
  have h2 := X.r3_Deg_add_Over S o j c
  have h3 := X.r3_Dist_eq S o hS j c
  have h4 := X.r3_Xj_eq S o j c
  have h5 : ∑ R ∈ X.Rj S j c, (X.trueCauses S o c R).card ≤
      ∑ R ∈ X.Rj S j c,
        ((if (∃ c' ∈ X.others S c R, X.Killed S o c' ∨ X.Clean S o (S.cl c')) then 1 else 0) +
          ∑ c' ∈ X.others S c R, X.r3Bad S o (S.cl c') +
          (X.trueCauses S o c R).card.choose 2) :=
    sum_le_sum (fun R hR => X.r3_per_conflict S o hS hR)
  rw [sum_add_distrib, sum_add_distrib] at h5
  omega

end State

/- ## 6. The bounds of the coefficients, from the local bounds -/

namespace State

variable (S : StarSystem V K) (X : State V K)

/-- `g(c′) ≤ k` from (K2). -/
theorem r3_gW_le {k : ℕ}
    (hK2 : ∀ T : Finset V, T ⊆ X.listed → 2 ≤ T.card →
      ((X.live S).filter (fun R => T ⊆ R)).card ≤ k)
    {c : V} (hc : c ∈ X.listed) (j : ℕ) (c' : V) : X.gW S j c c' ≤ k := by
  rw [gW]
  rcases ((X.Rj S j c).filter (fun R => c' ∈ X.others S c R)).eq_empty_or_nonempty with h | h
  · rw [h]
    exact Nat.zero_le _
  · obtain ⟨R0, hR0⟩ := h
    obtain ⟨hR0j, hc'0⟩ := mem_filter.mp hR0
    have hne : c' ≠ c := ((X.r3_mem_others S).mp hc'0).2
    have hc'l : c' ∈ X.listed := X.r3_others_listed S hR0j hc'0
    have hT : ({c, c'} : Finset V) ⊆ X.listed := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hc
      · rw [mem_singleton.mp hx]
        exact hc'l
    have hT2 : 2 ≤ ({c, c'} : Finset V).card := by
      rw [card_pair (Ne.symm hne)]
    refine le_trans (card_le_card ?_) (hK2 _ hT hT2)
    intro R hR
    obtain ⟨hRj, hc'R⟩ := mem_filter.mp hR
    obtain ⟨hlive, hcres, -⟩ := (X.r3_mem_Rj S).mp hRj
    refine mem_filter.mpr ⟨hlive, ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact X.res_subset S R hcres
    · rw [mem_singleton.mp hx]
      exact X.res_subset S R ((X.r3_mem_others S).mp hc'R).1

/-- `G(f) ≤ k` for `f ∈ U`, from (K3). -/
theorem r3_GW_le (hS : X.Struct S) {k : ℕ}
    (hK3 : ∀ s ∈ X.listed, ∀ f : K,
      ((X.live S).filter (fun R => s ∈ R ∧ ∃ c' ∈ R, c' ≠ s ∧ S.cl c' = f)).card ≤ k)
    {c : V} (hc : c ∈ X.listed) (j : ℕ) {f : K} (hf : f ∈ X.U) : X.GW S j c f ≤ k := by
  rw [GW]
  refine le_trans (card_le_card ?_) (hK3 c hc f)
  intro R hR
  obtain ⟨hRj, c', hc'⟩ := mem_filter.mp hR
  obtain ⟨hlive, hcres, -⟩ := (X.r3_mem_Rj S).mp hRj
  obtain ⟨h1, h2⟩ := mem_inter.mp hc'
  obtain ⟨h3, h4⟩ := (X.r3_mem_others S).mp h1
  exact mem_filter.mpr ⟨hlive, X.res_subset S R hcres, c', X.res_subset S R h3, h4,
    X.r3_cl_of_mem_L S hS hf h2⟩

/-- `G(cl c) = 0`: a residue has at most one member in each class. -/
theorem r3_GW_self (hS : X.Struct S) {c : V} (hc : c ∈ X.listed) (j : ℕ) :
    X.GW S j c (S.cl c) = 0 := by
  rw [GW, card_eq_zero, eq_empty_iff_forall_notMem]
  intro R hR
  obtain ⟨hRj, c', hc'⟩ := mem_filter.mp hR
  obtain ⟨hlive, hcres, -⟩ := (X.r3_mem_Rj S).mp hRj
  obtain ⟨h1, h2⟩ := mem_inter.mp hc'
  obtain ⟨h3, h4⟩ := (X.r3_mem_others S).mp h1
  have hcl : S.cl c' = S.cl c := X.r3_cl_of_mem_L S hS (X.r3_listed S hS hc).1 h2
  exact h4 (X.res_injOn S hlive (mem_coe.mpr h3) (mem_coe.mpr hcres) hcl)

/-- `h(s) ≤ k²` for `s ≠ c`, from (K2) and (K4). -/
theorem r3_hW_le {k : ℕ}
    (hK2 : ∀ T : Finset V, T ⊆ X.listed → 2 ≤ T.card →
      ((X.live S).filter (fun R => T ⊆ R)).card ≤ k)
    (hK4 : ∀ c₁ ∈ X.listed, ∀ c₂ ∈ X.listed, c₁ ≠ c₂ →
      (X.listed.filter (fun x => x ≠ c₁ ∧ x ≠ c₂ ∧ (∃ R ∈ X.live S, c₁ ∈ R ∧ x ∈ R) ∧
        ∃ R ∈ X.live S, c₂ ∈ R ∧ x ∈ R)).card ≤ k)
    {c : V} (hc : c ∈ X.listed) (j : ℕ) {s : V} (hsc : s ≠ c) : X.hW S j c s ≤ k ^ 2 := by
  rw [hW]
  have hcard : ((X.nbr S j c).filter (fun c' => s ∈ X.P S c')).card ≤ k := by
    by_cases hs : s ∈ X.listed
    · refine le_trans (card_le_card ?_) (hK4 c hc s hs (Ne.symm hsc))
      intro c' hc'
      obtain ⟨hnbr, hP⟩ := mem_filter.mp hc'
      obtain ⟨R, hRj, hc'R⟩ := mem_biUnion.mp hnbr
      obtain ⟨hlive, hcres, -⟩ := (X.r3_mem_Rj S).mp hRj
      obtain ⟨h3, h4⟩ := (X.r3_mem_others S).mp hc'R
      obtain ⟨-, hsc', R', hR', hres'⟩ := mem_filter.mp hP
      refine mem_filter.mpr ⟨X.r3_others_listed S hRj hc'R, h4, Ne.symm hsc',
        ⟨R, hlive, X.res_subset S R hcres, X.res_subset S R h3⟩, R', hR', ?_, ?_⟩
      · refine X.res_subset S R' ?_
        rw [hres']
        exact mem_insert_of_mem (mem_singleton_self s)
      · refine X.res_subset S R' ?_
        rw [hres']
        exact mem_insert_self _ _
    · have hemp : (X.nbr S j c).filter (fun c' => s ∈ X.P S c') = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro c' hc'
        exact hs (X.r3_P_subset S c' (mem_filter.mp hc').2)
      rw [hemp]
      exact Nat.zero_le _
  calc ∑ c' ∈ (X.nbr S j c).filter (fun c' => s ∈ X.P S c'), X.gW S j c c'
      ≤ ((X.nbr S j c).filter (fun c' => s ∈ X.P S c')).card • k :=
        sum_le_card_nsmul _ _ _ (fun c' _ => X.r3_gW_le S hK2 hc j c')
    _ ≤ k * k := by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right k hcard
    _ = k ^ 2 := (sq k).symm

end State

/-- Lemma R3 with the hypotheses that it uses: the structure of the state and the bounds (K2),
(K3), (K4) for this state. -/
theorem destroyInequality_of_bounds (S : StarSystem V K) (X : State V K) (hS : X.Struct S)
    {k : ℕ}
    (hK2 : ∀ T : Finset V, T ⊆ X.listed → 2 ≤ T.card →
      ((X.live S).filter (fun R => T ⊆ R)).card ≤ k)
    (hK3 : ∀ s ∈ X.listed, ∀ f : K,
      ((X.live S).filter (fun R => s ∈ R ∧ ∃ c' ∈ R, c' ≠ s ∧ S.cl c' = f)).card ≤ k)
    (hK4 : ∀ c₁ ∈ X.listed, ∀ c₂ ∈ X.listed, c₁ ≠ c₂ →
      (X.listed.filter (fun x => x ≠ c₁ ∧ x ≠ c₂ ∧ (∃ R ∈ X.live S, c₁ ∈ R ∧ x ∈ R) ∧
        ∃ R ∈ X.live S, c₂ ∈ R ∧ x ∈ R)).card ≤ k)
    {c : V} (hc : c ∈ X.listed) (j : ℕ) :
    (∀ o : X.Coord → Bool, X.Y S o j c ≤
      X.Xj S o j c + X.Dist1 S o j c + X.Dist2 S o j c + X.Deg S o j c + X.Over S o j c) ∧
    ∑ c' ∈ X.nbr S j c, X.gW S j c c' = (j - 1) * X.d S j c ∧
    ∑ f ∈ X.U, X.GW S j c f = (j - 1) * X.d S j c ∧
    (∀ c', X.gW S j c c' ≤ k) ∧ (∀ f ∈ X.U, X.GW S j c f ≤ k) ∧ X.GW S j c (S.cl c) = 0 ∧
    (∀ s, s ≠ c → X.hW S j c s ≤ k ^ 2) :=
  ⟨fun o => X.r3_main S o hS j c, X.r3_sum_gW_eq S j c, X.r3_sum_GW_eq S hS j c,
    fun c' => X.r3_gW_le S hK2 hc j c', fun _ hf => X.r3_GW_le S hS hK3 hc j hf,
    X.r3_GW_self S hS hc j, fun _ hs => X.r3_hW_le S hK2 hK4 hc j hs⟩

end STT

open STT

/-- Module R3: the local bounds give the deterministic inequality of (B-i). -/
theorem destroyInequality_of : STT.LocalBounds → STT.DestroyInequality := by
  intro hLB k a V K _ _ S ℓ hT X hX c hc j _ _
  obtain ⟨hK2, hK3, -, hK4⟩ := hLB k a V K S ℓ hT X hX
  exact destroyInequality_of_bounds S X hX.1 hK2 hK3 hK4 hc j

end Erdos1194Log
