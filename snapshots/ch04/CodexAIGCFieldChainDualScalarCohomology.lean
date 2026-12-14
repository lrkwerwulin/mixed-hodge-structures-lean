import CodexAIGCFieldDualCohomology
import CodexAIGCNativeDualScalarExtension
import CodexAIGCFlatComparisonExtension

/-! The actual dual cochain scalar map induces an isomorphism whenever
the original homology of the chain complex in that degree is finite. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory HomologicalComplex Opposite

namespace CodexAIGC.FieldChainDualScalarCohomology

open MixedHodge MixedHodge.NativeSingularCochains NativeDualScalarExtension

variable (R S : Type) [Field R] [Field S] [Algebra R S]

local instance extension_preservesHomology : (extension R S).PreservesHomology := by
  letI : Module.Free R S := Module.Free.of_divisionRing R S
  letI : Module.Flat R S := Module.Flat.of_free
  exact Comparison.extendScalars_preservesHomology (algebraMap R S)
    (RingHom.flat_algebraMap_iff.mpr inferInstance)

def scalarTransformation :
    moduleDualFunctor R ⋙ extension R S ⟶ (extension R S).op ⋙ moduleDualFunctor S where
  app V := mate R S (unop V)
  naturality := by
    intro V W f
    exact NativeDualScalarExtension.naturality R S f.unop

def map (C : ChainComplex (ModuleCat R) ℕ) :
    ((moduleDualFunctor R ⋙ extension R S).mapHomologicalComplex (.up ℕ)).obj C.op ⟶
    ((((extension R S).op ⋙ moduleDualFunctor S).mapHomologicalComplex (.up ℕ)).obj C.op) :=
  (NatTrans.mapHomologicalComplex (scalarTransformation R S) (.up ℕ)).app C.op

theorem homologyMap_isIso (C : ChainComplex (ModuleCat R) ℕ) (n : ℕ)
    [Module.Finite R (C.homology n)] :
    IsIso (homologyMap (map R S C) n) := by
  let F := moduleDualFunctor R ⋙ extension R S
  let G := (extension R S).op ⋙ moduleDualFunctor S
  let T := C.op.sc n
  let τ := scalarTransformation R S
  let v : ModuleCat R := unop T.homology
  let e : C.homology n ≅ v := (C.homologyOp n).unop
  letI : Module.Finite R v := Module.Finite.equiv e.toLinearEquiv
  letI : Module.Free R v := Module.Free.of_divisionRing R v
  letI : IsIso (τ.app T.homology) := by
    change IsIso (mate R S v)
    exact mate_isIso R S v
  letI : ((extension R S).op).PreservesHomology := by
    apply Functor.preservesHomology_of_map_exact
    intro A hA
    exact (hA.unop.map (extension R S)).op
  letI : F.PreservesHomology := by
    apply Functor.preservesHomology_of_map_exact
    intro A hA
    exact (hA.map (moduleDualFunctor R)).map (extension R S)
  letI : G.PreservesHomology := by
    apply Functor.preservesHomology_of_map_exact
    intro A hA
    exact (hA.map (extension R S).op).map (moduleDualFunctor S)
  have h := ShortComplex.homologyMap_mapNatTrans (F := F) (G := G) T τ
  change homologyMap (map R S C) n =
    (T.mapHomologyIso F).hom ≫ τ.app T.homology ≫ (T.mapHomologyIso G).inv at h
  rw [h]
  infer_instance

theorem homologyMap_isIso_of_dual_finite (C : ChainComplex (ModuleCat R) ℕ) (n : ℕ)
    [Module.Finite R ((dualChainCochainComplex C).homology n)] :
    IsIso (homologyMap (map R S C) n) := by
  letI : Module.Finite R (C.homology n) := FieldDualCohomology.homology_finite R C n
  exact homologyMap_isIso R S C n

end CodexAIGC.FieldChainDualScalarCohomology

#print axioms CodexAIGC.FieldChainDualScalarCohomology.homologyMap_isIso
#print axioms CodexAIGC.FieldChainDualScalarCohomology.homologyMap_isIso_of_dual_finite
