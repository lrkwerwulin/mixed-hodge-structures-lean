import CodexAIGCPresentedGrothendieckGroup
import CodexAIGCFieldPureGrothendieckPolynomial

/-! The Grothendieck group of actual mixed Hodge structures over any
real coefficient field and its canonical map to the full pure-Hodge K0.
No inverse comparison or descent of all real weights is assumed. -/
noncomputable section
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
variable (K : Type*) [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

abbrev FieldMixedGrothendieckGroup :=
  PresentedGrothendieckGroup (FieldMixedHodgeCat.{u} K) FieldMixedHodgeCat.ShortExactData

namespace FieldMixedGrothendieckGroup
abbrev objectClass (X : FieldMixedHodgeCat.{u} K) : FieldMixedGrothendieckGroup.{u} K :=
  PresentedGrothendieckGroup.objectClass _ FieldMixedHodgeCat.ShortExactData X

theorem objectClass_iso {X Y : FieldMixedHodgeCat.{u} K} (e : X ≅ Y) :
    objectClass K X = objectClass K Y :=
  PresentedGrothendieckGroup.objectClass_iso _ _ e

theorem objectClass_shortExact {X Y Z : FieldMixedHodgeCat.{u} K}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : FieldMixedHodgeCat.ShortExactData f g) :
    objectClass K Y = objectClass K X + objectClass K Z :=
  PresentedGrothendieckGroup.objectClass_shortExact _ _ f g h

def pureClassInvariant : PresentedGrothendieckGroup.AdditiveInvariant
    (FieldMixedHodgeCat.{u} K) FieldMixedHodgeCat.ShortExactData
    (CoefficientPureGrothendieckGroup.{u} K) where
  value := FieldMixedHodgeCat.pureGrothendieckClass
  iso := FieldMixedHodgeCat.pureGrothendieckClass_iso
  shortExact := FieldMixedHodgeCat.pureGrothendieckClass_shortExact

def pureClassHom : FieldMixedGrothendieckGroup.{u} K →+
    CoefficientPureGrothendieckGroup.{u} K :=
  PresentedGrothendieckGroup.lift _ _ (pureClassInvariant K)

@[simp] theorem pureClassHom_objectClass (X : FieldMixedHodgeCat.{u} K) :
    pureClassHom K (objectClass K X) = FieldMixedHodgeCat.pureGrothendieckClass X :=
  PresentedGrothendieckGroup.lift_objectClass _ _ _ X

def hodgePolynomialHom : FieldMixedGrothendieckGroup.{u} K →+
    AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  (CoefficientPureGrothendieckGroup.hodgePolynomialHom K).comp (pureClassHom K)

@[simp] theorem hodgePolynomialHom_objectClass (X : FieldMixedHodgeCat.{u} K) :
    hodgePolynomialHom K (objectClass K X) = X.hodge.hodgeEulerPolynomial := by
  rw [hodgePolynomialHom, AddMonoidHom.comp_apply, pureClassHom_objectClass]
  exact FieldMixedHodgeCat.pureGrothendieckClass_hodgePolynomial X

end FieldMixedGrothendieckGroup
end CodexAIGC.MixedHodge
