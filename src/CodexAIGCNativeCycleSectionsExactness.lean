import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! Prepared, unverified: canonical short exact cycle-section sequences
of actual acyclic complexes. Exactness is derived from the actual kernel
and the boundary-to-cycles map, with no chosen splitting. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.AcyclicResolution
open CategoryTheory CategoryTheory.Limits
universe u
variable {A : Type u} [Category A] [Abelian A]

def cycleSections (E : CochainComplex A ℤ) (i : ℤ) : ShortComplex A :=
  ShortComplex.kernelSequence (E.sc (i+1)).toCycles

theorem cycleSections_shortExact (E : CochainComplex A ℤ) (hE : E.Acyclic) (i : ℤ) :
    (cycleSections E i).ShortExact := by
  change (ShortComplex.kernelSequence (E.sc (i+1)).toCycles).ShortExact
  letI : Epi (E.sc (i+1)).toCycles := (hE (i+1)).epi_toCycles
  letI : Epi (ShortComplex.kernelSequence (E.sc (i+1)).toCycles).g :=
    inferInstanceAs (Epi (E.sc (i+1)).toCycles)
  exact { exact := ShortComplex.kernelSequence_exact _ }

/-- The canonical cycle object is zero below the actual support bound. -/
theorem cycles_isZero_below (E : CochainComplex A ℤ) (N i : ℤ)
    [E.IsStrictlyGE N] (hi : i < N) : IsZero (E.cycles i) :=
  IsZero.of_mono (E.iCycles i) (E.isZero_of_isStrictlyGE N i hi)

/-- Kernel identification before the harmless predecessor reindexing. -/
def cycleSectionsKernelIso (E : CochainComplex A ℤ) (i : ℤ) :
    kernel ((E.sc (i+1)).f) ≅ (cycleSections E i).X₁ :=
  kernelIsoOfEq ((E.sc (i+1)).toCycles_i).symm ≪≫
    kernelCompMono (E.sc (i+1)).toCycles (E.sc (i+1)).iCycles

end CodexAIGC.MixedHodge.AcyclicResolution
