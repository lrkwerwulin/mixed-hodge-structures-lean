import CodexAIGCNativeSheafCoefficientComplexFunctors
import Mathlib.CategoryTheory.Adjunction.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory

namespace CodexAIGC.ScalarMateUnit

open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients

variable {R S : Type} [CommRing R] [CommRing S] (T : TopCat) (f : R →+* S)

/-- The actual unit and counit recover the original comparison on the
unextended source. This specifies the map on scalar-extension generators. -/
theorem unit_mate
    {K : CochainComplex (ModuleSheaf R T) ℤ}
    {L : CochainComplex (ModuleSheaf S T) ℤ}
    (a : K ⟶ (restrictComplex T f).obj L) :
    complexUnit T f K ≫ (restrictComplex T f).map
      ((extendComplex T f).map a ≫ complexCounit T f L) = a := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (adjunction T f).unit.app (K.X n) ≫ (restrict T f).map
    ((extend T f).map (a.f n) ≫ (adjunction T f).counit.app (L.X n)) = a.f n
  exact ((adjunction T f).homEquiv (K.X n) (L.X n)).apply_symm_apply (a.f n)

/-- The same normalization for a specified actual factor through a weight
subcomplex; no quasi-isomorphism hypothesis is involved. -/
theorem unit_factor
    {K : CochainComplex (ModuleSheaf R T) ℤ}
    {L Q : CochainComplex (ModuleSheaf S T) ℤ}
    (a : K ⟶ (restrictComplex T f).obj L)
    (b : (extendComplex T f).obj K ⟶ Q) (i : Q ⟶ L)
    (h : b ≫ i = (extendComplex T f).map a ≫ complexCounit T f L) :
    complexUnit T f K ≫ (restrictComplex T f).map b ≫ (restrictComplex T f).map i = a := by
  rw [← (restrictComplex T f).map_comp, h]
  exact unit_mate T f a

end CodexAIGC.ScalarMateUnit

#print axioms CodexAIGC.ScalarMateUnit.unit_mate
#print axioms CodexAIGC.ScalarMateUnit.unit_factor
