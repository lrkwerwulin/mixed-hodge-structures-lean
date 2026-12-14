import CodexAIGCExtendedSmoothSingularSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Actual affine barycentric maps pull smooth neighborhood extensions back.
Faces insert a zero coordinate and degeneracies sum the two identified
coordinates. Their continuous singular simplices are the native delta/sigma
images. Alternating face signs below define only a formal boundary, not an
unproved chain-complex or Stokes statement. -/
noncomputable section
open scoped Manifold ContDiff BigOperators
open TopologicalSpace CategoryTheory
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

def simplexAmbientMap {m n : ℕ} (f : Fin (m+1) → Fin (n+1)) :
    (Fin (m+1) → ℝ) →L[ℝ] (Fin (n+1) → ℝ) :=
  (FunOnFinite.linearMap ℝ ℝ f).toContinuousLinearMap

def ExtendedSimplex.restrictionDomain {m n : ℕ}
    (s : ExtendedSimplex (M := M) I n) (f : Fin (m+1) → Fin (n+1)) :
    Opens (Fin (m+1) → ℝ) :=
  ⟨simplexAmbientMap f ⁻¹' s.neighborhood,
    s.neighborhood.isOpen.preimage (simplexAmbientMap f).continuous⟩

def ExtendedSimplex.restrictionMap {m n : ℕ}
    (s : ExtendedSimplex (M := M) I n) (f : Fin (m+1) → Fin (n+1)) :
    s.restrictionDomain f → s.neighborhood :=
  fun x => ⟨simplexAmbientMap f x,x.2⟩

theorem ExtendedSimplex.restrictionMap_contMDiff {m n : ℕ}
    (s : ExtendedSimplex (M := M) I n) (f : Fin (m+1) → Fin (n+1)) :
    ContMDiff 𝓘(ℝ,Fin (m+1) → ℝ) 𝓘(ℝ,Fin (n+1) → ℝ) ∞
      (s.restrictionMap f) := by
  apply (ContMDiff.subtypeVal_comp_iff s.neighborhood _).mp
  exact (simplexAmbientMap f).contDiff.contMDiff.comp contMDiff_subtype_val

def ExtendedSimplex.restrict {m n : ℕ}
    (s : ExtendedSimplex (M := M) I n) (f : Fin (m+1) → Fin (n+1)) :
    ExtendedSimplex (M := M) I m where
  neighborhood := s.restrictionDomain f
  contains x := s.contains (stdSimplex.map f x)
  extension := s.extension ∘ s.restrictionMap f
  smooth := s.smooth.comp (s.restrictionMap_contMDiff f)

theorem ExtendedSimplex.restrict_continuousSimplex {m n : ℕ}
    (s : ExtendedSimplex (M := M) I n) (f : Fin (m+1) → Fin (n+1)) :
    (s.restrict f).continuousSimplex =
      s.continuousSimplex.comp ⟨stdSimplex.map f,stdSimplex.continuous_map f⟩ := by
  ext x
  rfl

theorem ExtendedSimplex.restrict_singularSimplex {m n : ℕ}
    (s : ExtendedSimplex (M := M) I n)
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    (s.restrict f).singularSimplex =
      (TopCat.toSSet.obj (TopCat.of M)).map f.op s.singularSimplex := by
  exact (congrArg (TopCat.toSSetObjEquiv (TopCat.of M)
    (Opposite.op (SimplexCategory.mk m))).symm
      (s.restrict_continuousSimplex f)).trans
    (TopCat.toSSetObjEquiv_symm_naturality (X := TopCat.of M)
      f s.continuousSimplex).symm

def ExtendedSimplex.face {n : ℕ} (s : ExtendedSimplex (M := M) I (n+1))
    (i : Fin (n+2)) : ExtendedSimplex (M := M) I n := s.restrict i.succAbove

def ExtendedSimplex.degeneracy {n : ℕ} (s : ExtendedSimplex (M := M) I n)
    (i : Fin (n+1)) : ExtendedSimplex (M := M) I (n+1) := s.restrict i.predAbove

def ExtendedSimplex.alternatingFaces {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+1)) :
    (ExtendedSimplex (M := M) I n) →₀ ℝ := by
  classical
  exact ∑ i : Fin (n+2), (-1 : ℝ) ^ (i : ℕ) • Finsupp.single (s.face i) 1

end CodexAIGC.MixedHodge.SmoothSingular
