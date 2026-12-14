import CodexAIGCPetersSteenbrinkCh05Sec01Foundations
import CodexAIGCPetersSteenbrinkCh05Sec01SimplicialComplexes
import CodexAIGCPetersSteenbrinkCh05Sec01GodementStatements
import CodexAIGCPetersSteenbrinkCh05Sec01DerivedDescent
import CodexAIGCPetersSteenbrinkCh05Sec01DescentStatements

/-!
# Peters–Steenbrink Chapter 5 §5.1: verified *core* statement index
The scope is Definition 5.1, formulae (V–1), (V–5), (V–6), (V–8),
(V–9) and the conditional Def. 5.6/Remark 5.11 cohomological-descent
criterion. A canonical geometric-realization comparison (Propositions
5.7, 5.13) and the full algebraic geometry of 5.8–5.10 are pending.
This module is a named partial checkpoint, not "§5.1 complete".

Actual Godement and sheaf-pushforward complexes are retained.
The signed total needs sheaf-category colimits, passed as explicit
typeclass data. Existence of canonical cross-space Godement comparison
and some face/derived comparison proofs are explicit sorry.
-/
