#!/bin/bash
# Runs every acceptance command of the merged tree (M0, wave 1, wave A).  Prints one line each.
cd "$(dirname "$0")"
fail=0
A() { out="$(./accept.sh "$@" 2>&1 | tail -1)"; echo "$out"; case "$out" in "ACCEPT OK"*) ;; *) fail=1 ;; esac; }
A Erdos1194.FarBlock farBlock FarBlock
A Erdos1194.Schedule schedule Schedule
A Erdos1194.StageStep stageStep StageStep
A Erdos1194.Limit limit Limit
A Erdos1194.Transversal transversalLemma TransversalLemma
A Erdos1194.H0Structure h0Structure H0Structure
A Erdos1194.CommonPartners repBasics RepBasics
A Erdos1194.CommonPartners phi0Codegree Phi0Codegree
A Erdos1194.CommonPartners h0CommonPartners_of "H0Pairs → H0CommonPartners"
A Erdos1194.H0Pairs h0Pairs H0Pairs
A Erdos1194.H0Relation h0Relation_of "H0Pairs → H0Relation"
A Erdos1194.H0Relation patternCount PatternCount
A Erdos1194.H0Triples h0Triples_of "H0Pairs → H0Relation → PatternCount → H0Triples"
A Erdos1194.H0Quads h0Quads_of "H0Relation → PatternCount → H0Quads"
A Erdos1194.H0Quads h0QuadsClass_of "H0Quads → H0QuadsClass"
A Erdos1194.ConflictSystem h0Triples H0Triples
A Erdos1194.ConflictSystem h0Quads H0Quads
A Erdos1194.ConflictSystem h0CommonPartners H0CommonPartners
A Erdos1194.ConflictSystem h0QuadsClass H0QuadsClass
A Erdos1194.Bernstein bernsteinUpper BernsteinUpper
A Erdos1194.Bernstein bernsteinUpperSimple BernsteinUpperSimple
A Erdos1194.Bernstein bernsteinLower BernsteinLower
A Erdos1194.LemmaT lemmaT LemmaT
A Erdos1194.Asymptotics asymPowLog AsymPowLog
A Erdos1194.Asymptotics asymExp AsymExp
A Erdos1194.Asymptotics stageNumerics StageNumerics
A Erdos1194.CountingFinish countingFinish CountingFinish
A Erdos1194.CountingFinish not_countingFinishV1 "¬ CountingFinishV1"
A Erdos1194.CountingFinish not_starTransversalTheoremV1 "¬ StarTransversalTheoremV1"
A Erdos1194.CommonTriples h0CommonTriples H0CommonTriples
A Erdos1194.STT.Assembly starTransversal_of "STT.RoundLemma → STT.ScheduleLemma → CountingFinish → StarTransversalTheorem"
A Erdos1194.STT.Round roundLemma_of "STT.Numerics → STT.RoundDeterministic → STT.ClaimA → STT.ClaimShrink → STT.DestroyInequality → STT.ExpectY → STT.Dist1 → STT.Dist2 → STT.DegOver → STT.WeightRecursion → STT.RoundLemma"
A Erdos1194.Thin4ab lemma4a_of "StageNumerics → AsymExp → BernsteinUpperSimple → BernsteinLower → Lemma4a paperThin (6/5)"
A Erdos1194.Thin4ab lemma4b_of "StageNumerics → AsymPowLog → Lemma4b paperThin (6/5)"
A Erdos1194.Sanity2 hyp_nonvacuous "∀ (C₁ : ℝ), 0 < C₁ → ∀ (Nstar : ℕ) (σ : ℝ), ∃ D : StageData, D.Hyp C₁ Nstar σ ∧ D.I.Nonempty"
A Erdos1194.Thin4cde lemma4c "Lemma4c paperThin (6/5)"
A Erdos1194.Thin4cde lemma4d "Lemma4d paperThin (6/5)"
A Erdos1194.Thin4cde lemma4e "Lemma4e paperThin (6/5)"
A Erdos1194.Thin4fg lemma4f3 "Lemma4f3 paperThin (6/5)"
A Erdos1194.Thin4fg lemma4f2 "Lemma4f2 paperThin (6/5)"
A Erdos1194.Thin4fg lemma4g "Lemma4g paperThin (6/5)"
A Erdos1194.Thin4hi lemma4h "Lemma4h paperThin (6/5)"
A Erdos1194.Thin4hi lemma4i "Lemma4i paperThin (6/5)"
A Erdos1194.STT.Deterministic localBounds "STT.LocalBounds"
A Erdos1194.STT.Deterministic roundDeterministic "STT.RoundDeterministic"
A Erdos1194.STT.Schedule scheduleLemma "STT.ScheduleLemma"
A Erdos1194.STT.Schedule numerics "STT.Numerics"
A Erdos1194.STT.Schedule roundCond_nonvacuous "∀ k a : ℕ, 1 ≤ k → 1 ≤ a → ∃ ℓ lam : ℕ, ∃ om : ℝ, STT.RoundCond k a ℓ lam om"
A Erdos1194.STT.Destroy destroyInequality_of "STT.LocalBounds → STT.DestroyInequality"
A Erdos1194.STT.ClaimA claimA_of "STT.LocalBounds → STT.Numerics → STT.ClaimA"
A Erdos1194.STT.Shrink claimShrink_of "STT.LocalBounds → STT.Numerics → STT.ClaimShrink"
A Erdos1194.STT.Shrink dist1_of "STT.LocalBounds → STT.Numerics → STT.DestroyInequality → STT.Dist1"
A Erdos1194.STT.Weight weightRecursion_of "STT.RoundDeterministic → STT.Numerics → STT.WeightRecursion"
A Erdos1194.Application application "Application paperThin (6/5) paperK paperA"
A Erdos1194.T5.Assembly lemma5_of "T5.CaseBounds → Lemma5 paperThin (6/5) (23/20)"
A Erdos1194.T5.CaseOne T5.caseItem_13 "T5.CaseItem paperThin (6/5) 1 3"
A Erdos1194.T5.CaseOne T5.caseItem_1low "∀ {o : ℕ}, o ≤ 2 → T5.CaseItem paperThin (6/5) 1 o"
A Erdos1194.STT.ExpectY expectY_of "STT.LocalBounds → STT.Numerics → STT.DestroyInequality → STT.ExpectY"
A Erdos1194.STT.ExpectY dist2_of "STT.LocalBounds → STT.Numerics → STT.DestroyInequality → STT.Dist2"
A Erdos1194.STT.DegOver degOver_of "STT.LocalBounds → STT.Numerics → STT.DestroyInequality → STT.DegOver"
A Erdos1194.T5.CaseThree T5.caseItem_31 "T5.CaseItem paperThin (6/5) 3 1"
A Erdos1194.T5.CaseThree T5.caseItem_30 "T5.CaseItem paperThin (6/5) 3 0"
A Erdos1194.T5.CaseFour T5.caseItem_40 "T5.CaseItem paperThin (6/5) 4 0"
A Erdos1194.T5.CaseTwo T5.caseItem_22 "T5.CaseItem paperThin (6/5) 2 2"
A Erdos1194.T5.CaseTwo T5.caseItem_21 "T5.CaseItem paperThin (6/5) 2 1"
A Erdos1194.T5.CaseTwo T5.caseItem_20 "T5.CaseItem paperThin (6/5) 2 0"
[ $fail = 0 ] && echo "ALL ACCEPT OK" || echo "SOME ACCEPT FAILED"
exit $fail
