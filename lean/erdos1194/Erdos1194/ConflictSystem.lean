import Erdos1194.CommonPartners
import Erdos1194.H0Pairs
import Erdos1194.H0Relation
import Erdos1194.H0Triples
import Erdos1194.H0Quads

/-!
# Erdős 1194, upper side: milestone M2, the conflict system (complete; no `sorry`)

This module closes the implications of the work packages WP-1 … WP-5.  Proved in their own
modules, without hypothesis: `transversalLemma`, `h0Structure`, `repBasics`, `phi0Codegree`,
`h0Pairs`, `h0Relation`, `patternCount`.
-/

namespace Erdos1194Log

/-- C4, Lemma 3(f), first part. -/
theorem h0CommonPartners : H0CommonPartners := h0CommonPartners_of h0Pairs

/-- C3, Lemma 3(d). -/
theorem h0Triples : H0Triples := h0Triples_of h0Pairs h0Relation patternCount

/-- C3, Lemma 3(e). -/
theorem h0Quads : H0Quads := h0Quads_of h0Relation patternCount

/-- C5, first item. -/
theorem h0QuadsClass : H0QuadsClass := h0QuadsClass_of h0Quads

end Erdos1194Log
