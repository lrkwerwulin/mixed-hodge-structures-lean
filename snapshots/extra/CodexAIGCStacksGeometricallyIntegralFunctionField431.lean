import CodexAIGCStacksGeometricallyIntegralBaseChange
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
Unfrozen source draft of the actual function-field geometric-integrality producer.
The affine section action, actual germ to the generic stalk, and fraction localization are explicit.
This is not the original genericResidueFieldIsDomainTensor scalar-comparison consumer or0559.
No Lean/scanner/native execution or independent acceptance is asserted.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace CodexAIGC.Stacks.GIFunctionField431

/-- A nonempty open subscheme of a geometrically integral scheme over a field is geometrically
integral over that same field. The reducedness assertion uses actual pullback association. -/
theorem geometricallyIntegral_comp_open_over_field
    {k : Type u} [Field k] {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Spec (.of k)) [GeometricallyIntegral f] [Nonempty U] :
    GeometricallyIntegral (j ≫ f) := by
  have : Surjective (j ≫ f) :=
    ⟨fun s ↦ ⟨Classical.choice inferInstance, Subsingleton.elim _ _⟩⟩
  have : GeometricallyIrreducible (j ≫ f) := inferInstance
  have : GeometricallyReduced (j ≫ f) := by
    refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ q ↦ ?_⟩
    have : IsReduced (pullback f q) :=
      GeometricallyReduced.geometrically_isReduced _ _ _ (.of_hasPullback f q)
    have : IsReduced (pullback j (pullback.fst f q)) :=
      isReduced_of_isOpenImmersion (pullback.snd j (pullback.fst f q))
    exact isReduced_of_isOpenImmersion (pullbackRightPullbackFstIso f q j).inv
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible (j ≫ f)

/-- The actual section algebra of a nonempty affine open is geometrically integral, for the
action induced by the original morphism and the original affine-open appLE. -/
theorem geometricallyIntegral_affineSections
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [GeometricallyIntegral f] (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    letI : Algebra k Γ(X, U) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra
    CodexAIGC.Stacks.IsGeometricallyIntegral k Γ(X, U) := by
  letI : Algebra k Γ(X, U) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra
  have : Nonempty (Spec Γ(X, U)) :=
    ⟨hU.isoSpec.hom (Classical.choice inferInstance)⟩
  have he : Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U))) = hU.fromSpec ≫ f := by
    change Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)) = _
    rw [Spec.map_comp]
    simpa only [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] using
      (IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU (by simp))
  change GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U))))
  rw [he]
  exact geometricallyIntegral_comp_open_over_field hU.fromSpec f

/-- Localizing the actual geometrically integral algebra to its actual fraction ring preserves
the domain condition after every field extension. The mapped denominators are proved nonzero. -/
theorem isDomain_tensor_fractionRing_of_geometricallyIntegral
    (k A F : Type u) [Field k] [CommRing A] [CommRing F]
    [Algebra k A] [Algebra k F] [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]
    (hA : CodexAIGC.Stacks.IsGeometricallyIntegral k A)
    (K : Type u) [Field K] [Algebra k K] : IsDomain (F ⊗[k] K) := by
  have : IsDomain A := CodexAIGC.Stacks.isDomain_of_geometricallyIntegral k A hA
  have : IsDomain (A ⊗[k] K) :=
    (CodexAIGC.Stacks.isGeometricallyIntegral_iff_isDomain_tensorProduct k A).mp hA K
  let ψ : A ⊗[k] K →ₐ[k] F ⊗[k] K :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A F) (AlgHom.id k K)
  letI : Algebra (A ⊗[k] K) (F ⊗[k] K) := ψ.toRingHom.toAlgebra
  have : IsScalarTower A (A ⊗[k] K) (F ⊗[k] K) :=
    IsScalarTower.of_algebraMap_eq' (by
      ext a
      simp [ψ, RingHom.algebraMap_toAlgebra])
  let M : Submonoid (A ⊗[k] K) :=
    Algebra.algebraMapSubmonoid (A ⊗[k] K) (nonZeroDivisors A)
  have hcomm : (algebraMap (A ⊗[k] K) (F ⊗[k] K)).comp
      Algebra.TensorProduct.includeRight.toRingHom =
        Algebra.TensorProduct.includeRight.toRingHom := by
    ext x
    simp [ψ, RingHom.algebraMap_toAlgebra]
  have : IsLocalization M (F ⊗[k] K) :=
    IsLocalization.tensorProduct_tensorProduct k K (nonZeroDivisors A) F hcomm
  have hinj : Function.Injective (algebraMap A (A ⊗[k] K)) :=
    Algebra.TensorProduct.includeLeft_injective (algebraMap k K).injective
  have hM : M ≤ nonZeroDivisors (A ⊗[k] K) := by
    rintro _ ⟨a, ha, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro he
    exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) (hinj (by simpa using he))
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (F ⊗[k] K) hM

private theorem affineSections_functionField_scalarTower
    (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of k)) (U : X.Opens) [Nonempty U] :
    letI : Algebra k Γ(X, U) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra
    letI : Algebra k X.functionField :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
        X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.toAlgebra
    IsScalarTower k Γ(X, U) X.functionField := by
  letI : Algebra k Γ(X, U) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra
  letI : Algebra k X.functionField :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
      X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.toAlgebra
  have hξU : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  apply IsScalarTower.of_algebraMap_eq'
  refine RingHom.ext fun a ↦ ?_
  change X.presheaf.germ ⊤ (genericPoint X) (by simp)
      ((f.appTop).hom ((Scheme.ΓSpecIso (.of k)).inv.hom a)) =
    X.presheaf.germ U (genericPoint X) hξU
      (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
        ((f.appTop).hom ((Scheme.ΓSpecIso (.of k)).inv.hom a)))
  exact (X.presheaf.germ_res_apply (homOfLE (show U ≤ ⊤ from le_top))
    (genericPoint X) hξU _).symm

/-- The actual function field of a geometrically integral scheme over k remains a domain
after every field extension. Integrality and a nonempty actual affine chart are produced here. -/
theorem isDomain_functionField_tensor
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [GeometricallyIntegral f] :
    letI : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
    letI : Algebra k X.functionField :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
        X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.toAlgebra
    ∀ (K : Type u) [Field K] [Algebra k K], IsDomain (X.functionField ⊗[k] K) := by
  letI : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  letI : Algebra k X.functionField :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
      X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.toAlgebra
  intro K _ _
  let U : X.affineOpens :=
    ⟨(X.affineCover.f (X.affineCover.idx (genericPoint X))).opensRange,
      isAffineOpen_opensRange _⟩
  have : Nonempty U.1 := ⟨⟨genericPoint X, X.affineCover.covers (genericPoint X)⟩⟩
  letI : Algebra k Γ(X, U.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.1 (by simp)).hom.toAlgebra
  have : IsScalarTower k Γ(X, U.1) X.functionField :=
    affineSections_functionField_scalarTower k f U.1
  have : IsFractionRing Γ(X, U.1) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U.1 U.2
  exact isDomain_tensor_fractionRing_of_geometricallyIntegral
    k Γ(X, U.1) X.functionField (geometricallyIntegral_affineSections k f U.1 U.2) K

end CodexAIGC.Stacks.GIFunctionField431

#print axioms CodexAIGC.Stacks.GIFunctionField431.geometricallyIntegral_comp_open_over_field
#print axioms CodexAIGC.Stacks.GIFunctionField431.geometricallyIntegral_affineSections
#print axioms CodexAIGC.Stacks.GIFunctionField431.isDomain_tensor_fractionRing_of_geometricallyIntegral
#print axioms CodexAIGC.Stacks.GIFunctionField431.isDomain_functionField_tensor
