import CodexAIGCPetersSteenbrinkCh02AnalyticInternalHom
import CodexAIGCPetersSteenbrinkCh02AnalyticModuleFunctors
import CodexAIGCPetersSteenbrinkCh02DeRhamFiltration

/-! The actual local construction of the analytic dualizing complex
and the two forms of duality in 2.45. Absolute shifts are used for a
finite map between spaces of possibly different dimensions. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Ch04 NativeModuleSheaves

namespace ComplexRingedSpace

variable (A : ComplexRingedSpace)

abbrev ModuleComplex := CochainComplex.Plus A.Modules

def singletonModule (M : A.Modules) : A.ModuleComplex :=
  ⟨(HomologicalComplex.single A.Modules (.up ℤ) 0).obj M, ⟨0, by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M i (by omega)⟩⟩

def shiftModuleComplex (D : A.ModuleComplex) (n : ℤ) : A.ModuleComplex :=
  ⟨D.obj⟦n⟧, by sorry⟩

def toComplexCoefficients (D : A.ModuleComplex) : CochainComplex.Plus (ModuleSheaf ℂ A.space) :=
  ⟨(A.forgetToComplexModules.mapHomologicalComplex (.up ℤ)).obj D.obj, by
    obtain ⟨n, hn⟩ := D.property
    letI := hn
    exact ⟨n, inferInstance⟩⟩

abbrev analyticCohomology (F : A.Modules) (q : ℤ) :=
  hypercohomology ℂ A.space (A.toComplexCoefficients (A.singletonModule F)) q

end ComplexRingedSpace

private def mapModuleComplex {A B : ComplexRingedSpace}
    (F : A.Modules ⥤ B.Modules) [F.Additive] (D : A.ModuleComplex) : B.ModuleComplex :=
  ⟨(F.mapHomologicalComplex (.up ℤ)).obj D.obj, by
    obtain ⟨n, hn⟩ := D.property
    letI := hn
    exact ⟨n, inferInstance⟩⟩

private def absoluteLocalReference {X : PureDimensionalAnalyticSpace} {U : Opens X.space}
    (E : LocalAnalyticEmbedding X.toComplexRingedSpace U) :
    (manifoldRinged E.ambient).ModuleComplex :=
  let M := manifoldRinged E.ambient
  let A := X.toComplexRingedSpace.restrictOpen U
  let O := (analyticModulePushforward E.inclusion E.ringMap).obj (SheafOfModules.unit A.ringSheaf)
  let Ω := holomorphicModuleForms E.ambient E.ambient.dimension
  M.internalDerivedHom O (M.shiftModuleComplex (M.singletonModule Ω) E.ambient.dimension)

private def pushedLocalModel {X : PureDimensionalAnalyticSpace} {U : Opens X.space}
    (E : LocalAnalyticEmbedding X.toComplexRingedSpace U) (D : X.toComplexRingedSpace.ModuleComplex) :
    (manifoldRinged E.ambient).ModuleComplex :=
  mapModuleComplex (analyticModulePushforward E.inclusion E.ringMap)
    (mapModuleComplex (X.toComplexRingedSpace.restrictModulesToOpen U) D)

/-- The local model of the absolute dualizing complex is
RHom(i_*O_U, Ω^N[N]) on the actual local ambient manifold. -/
structure AnalyticDualizingComplex (X : PureDimensionalAnalyticSpace) where
  absolute : X.toComplexRingedSpace.ModuleComplex
  local_calibration : ∀ (U : Opens X.space) (E : LocalAnalyticEmbedding X.toComplexRingedSpace U),
    let Q := (CochainComplex.Plus.quasiIso (manifoldRinged E.ambient).Modules).Q
    Nonempty (Q.obj (pushedLocalModel E absolute) ≅ Q.obj (absoluteLocalReference E))

/-- The book's dimension-relative normalization of the same complex. -/
def AnalyticDualizingComplex.normalized {X : PureDimensionalAnalyticSpace}
    (D : AnalyticDualizingComplex X) : X.toComplexRingedSpace.ModuleComplex :=
  X.toComplexRingedSpace.shiftModuleComplex D.absolute (-(X.dimension : ℤ))

/-- The dualizing complexes are chosen simultaneously. Local comparison
alone does not specify the gluing of a global dualizing object. -/
structure AnalyticDualityRealization where
  dualizing : ∀ X : PureDimensionalAnalyticSpace, AnalyticDualizingComplex X
  serre : ∀ (X : PureDimensionalAnalyticSpace) [CompactSpace X.space]
    (F : X.toComplexRingedSpace.Modules), X.toComplexRingedSpace.IsCoherent F → ∀ q : ℤ,
      Nonempty (Module.Dual ℂ (X.toComplexRingedSpace.analyticCohomology F q) ≃ₗ[ℂ]
        X.toComplexRingedSpace.analyticGlobalExt F (dualizing X).normalized ((X.dimension : ℤ)-q))
  finite : ∀ (X Y : PureDimensionalAnalyticSpace)
    (f : FiniteAnalyticMap Y.toComplexRingedSpace X.toComplexRingedSpace)
    (F : Y.toComplexRingedSpace.Modules), Y.toComplexRingedSpace.IsCoherent F → ∀ i : ℤ,
      let p := analyticModulePushforward f.map f.structureMap
      Nonempty (p.obj
        (Y.toComplexRingedSpace.analyticLocalExt F (dualizing Y).absolute i) ≅
        X.toComplexRingedSpace.analyticLocalExt (p.obj F) (dualizing X).absolute i)

/-- Theorem 2.45, with the dimension-relative shift for Serre duality
and the common absolute normalization for finite maps. -/
theorem theorem_2_45 : Nonempty AnalyticDualityRealization := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
