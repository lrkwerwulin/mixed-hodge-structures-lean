import CodexAIGCPetersSteenbrinkCh03Sec04Statements
import CodexAIGCPetersSteenbrinkCh03Sec04SheafStatements
import CodexAIGCPetersSteenbrinkCh03Sec04RelativeStatements
import CodexAIGCPetersSteenbrinkCh03Sec04ConeHomotopy
import CodexAIGCPetersSteenbrinkCh03Sec04KahlerPairs

/-!
# Peters–Steenbrink, Mixed Hodge Structures, Chapter 3 §3.4
## Source-complete *statement-only* index (printed pages 76–78)

This import module covers:
* Theorem 3.22(1): cone of a morphism of MHCs, exact W_{m-1}/W_m
  and F^p/F^p filtration formula, and existence of the resulting sheaf MHC;
* Theorem 3.22(2): the canonical short exact cone sequence and the
  long exact sequence of mixed-Hodge cohomologies;
* Theorem 3.22(3): the Hodge–Grothendieck Euler characteristic,
  with explicit finite-degree support and the rationalized K0 target;
* Remark 3.23: the need for explicit comparison-zigzag/homotopy choices;
* Example 3.24: the relative Hodge cone shifted by [-1], relative MHS
  and the Euler-characteristic sign;
* Lemma–Definition 3.25: actual continuous-map f_* of genuine Godement
  resolutions in all three coefficients, filtered sheaf MHC structure,
  and hypercohomology MHS isomorphism;
* Example 3.26: cone of the Hodge pullback and its MHS long exact sequence.

Existence and naturality proofs are explicit `sorry` obligations.
The geometric examples use weight-zero Hodge–De Rham models and fix
the actual constant and holomorphic pullback maps. The Euler
characteristic takes values over the rationalization field.

The rational-specialization module is separately compiled without any sorry.
No unofficial original printed Criterion 3.10 is retained in Chapter 3 §3.1.
-/
