import CodexAIGCPetersSteenbrinkCh03Sec05ExtStatements
import CodexAIGCPetersSteenbrinkCh03Sec05CarlsonStatements
import CodexAIGCPetersSteenbrinkCh03Sec05DecalageStatements
import CodexAIGCPetersSteenbrinkCh03Sec05TriangulatedMarking
import CodexAIGCPetersSteenbrinkCh03Sec05LeftFractionMarking
import CodexAIGCPetersSteenbrinkCh03Sec05AbsoluteStatements
import CodexAIGCPetersSteenbrinkCh03Sec05AbsoluteExtStatements
import CodexAIGCPetersSteenbrinkCh03Sec05HyperExt
import CodexAIGCPetersSteenbrinkCh03Sec05ExamplesStatements
import CodexAIGCPetersSteenbrinkCh03Sec05ProjectiveJacobian

/-!
# Peters–Steenbrink *Mixed Hodge Structures* §3.5
## Source-index completed, proof status deliberately mixed

The actual Gelfand–Manin ExtensionClasses and ExtensionOperations
(checkpoint 30), Mathlib Abelian.Ext and canonical original-R MHS
are imported and used in their real categories; not recreated as Prop stubs.

§3.5.1: Yoneda Ext, Definition 3.28, Lemma 3.29, Examples 3.30,
Theorem 3.31(1–2), Corollary 3.32, Remark 3.33 and Examples 3.34(1–3).

§3.5.2: Proposition 3.35, marking and Beilinson Lemma 3.36,
the actual Deligne (Dec W) weight shift and the precise Beilinson
five-to-two comparison delta and Cone(delta)[-1], Example 3.37,
E2 hyper-Ext groups, and short exact formula (III–17).

The only discarded printed claim is Remark 3.27, rejected by
the AUTHORS' OFFICIAL ERRATA. As requested, its false printed version
is not an active Lean theorem.

Pending proofs are explicit sorry; the GM higher comparison source
was independently verified by the user, but it requires an adapter to
the current fixed mathlib API (some mappingCone lemma names differ).
The relevant classification is therefore not reported as a no-sorry
current-project import.

Scope: original-R MHSs for Noetherian real subrings R with a field
rationalization, and integral-or-field scope where the book requires it.
The triangulated marking statement fixes shifts, cone triangles and
the natural marking comparison in both rational comparison models.
The Jacobian topology is fixed by the actual projected lattice, with the
complex Lie group claim under the weight bound on the Tate twist.
-/
