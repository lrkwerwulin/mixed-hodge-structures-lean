import CodexAIGCPetersSteenbrinkCh03Sec01Statements
import CodexAIGCFieldGradedPolarizable
import CodexAIGCRationalizedMixedCategoricalIsomorphisms
import CodexAIGCPetersSteenbrinkCh03Sec01MixedPowers
import CodexAIGCPetersSteenbrinkCh03Sec01OriginalPowers
import CodexAIGCPetersSteenbrinkCh03Sec01GradedExactness
import CodexAIGCPetersSteenbrinkCh03Sec01PureGrothendieck
import CodexAIGCPetersSteenbrinkCh03Sec01PureRealization
import CodexAIGCPetersSteenbrinkCh03Sec01GradedExactness
import CodexAIGCPetersSteenbrinkCh03Sec03TateCompatibility
import CodexAIGCPetersSteenbrinkCh03Sec01RealSubringCriterion
import CodexAIGCPetersSteenbrinkCh03Sec02Statements
import CodexAIGCPetersSteenbrinkCh03Sec02AbelianPages
import CodexAIGCPetersSteenbrinkCh03Sec03Statements
import CodexAIGCPetersSteenbrinkCh03Sec03EulerStatements
import CodexAIGCPetersSteenbrinkCh03Sec03ShortExact
import CodexAIGCPetersSteenbrinkCh03Sec03RetainedEuler
import CodexAIGCPetersSteenbrinkCh03Sec03OrdinaryTensor
import CodexAIGCPetersSteenbrinkCh03Sec03TensorStatements
import CodexAIGCPetersSteenbrinkCh03Sec03SheafTensorStatements
import CodexAIGCPetersSteenbrinkCh03Sec03DirectTensorComparison
import CodexAIGCPetersSteenbrinkCh03Sec03ExternalTensorStatements
import CodexAIGCPetersSteenbrinkCh03Sec03CupProductMorphism
import CodexAIGCPetersSteenbrinkCh03Sec03SourceTensorStatements
import CodexAIGCPetersSteenbrinkCh03Sec03TensorEuler
import CodexAIGCPetersSteenbrinkCh03Sec04Complete
import CodexAIGCPetersSteenbrinkCh03Sec05Complete
import CodexAIGCPetersSteenbrinkCh03Sec05CarlsonNaturality
import CodexAIGCPetersSteenbrinkCh03Sec05IntegralWeightSectionObstruction
import CodexAIGCVoisinDerivedCompatibility

/-!
# Peters–Steenbrink *Mixed Hodge Structures*, Chapter 3
## Statement interfaces, §§3.1–3.5 (printed pp. 62–85)

One Lean import entrypoint for the book-numbered statement interfaces.
It collects definitions, theorem statements, formulae and examples using
MHSs, bifiltered cochains, spectral sequences, module sheaves, Yoneda
extensions, Tate tensors, décalage and absolute Hodge cohomology.

The following distinctions are enforced:
* **Fresh typecheck** of the complete import tree is not a proof.
* Existing no-sorry mathlib/project developments are reused and, where
  available, independently audited.
* Remaining proofs of general comparison, normalized derived functors,
  complex Lie Jacobians, Beilinson marking and Carlson calculations remain
  `sorry`, and are enumerated in the Chapter03 checkpoint.
* We obey the author's OFFICIAL ERRATA. In particular §3.1 Criterion 3.10
  is directly corrected, and the refuted printed Remark 3.27 is absent
  from the active Lean theorem declarations.
* The imported GM checkpoint30 source is user-verified; two core GM
  extension modules also recompile under this pinned mathlib. The full
  GM derived-Yoneda classifier requires mapping-cone API adaptation to
  import into the current pinned build, and that adapter has an explicit
  proof obligation.
* The sheaf tensors use weight-graded Künneth comparisons and a filtered
  lift on the complex layer. The triangulated Beilinson statement
  includes its arbitrary left-fraction model.
-/
