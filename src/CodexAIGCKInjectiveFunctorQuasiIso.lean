import Mathlib.Algebra.Homology.DerivedCategory.KInjective

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex
namespace CodexAIGC.KInjectiveFunctorQuasiIso
variable {A B : Type*} [Category A] [Abelian A] [Category B] [Abelian B]

theorem map (F : A ⥤ B) [F.Additive] {K L : CochainComplex A ℤ}
    [K.IsKInjective] [L.IsKInjective] (f : K ⟶ L) [QuasiIso f] :
    QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map f) := by
  obtain ⟨e,rfl⟩ := (CochainComplex.IsKInjective.quasiIso_iff f).mp inferInstance
  exact inferInstanceAs (QuasiIso (F.mapHomotopyEquiv e).hom)

end CodexAIGC.KInjectiveFunctorQuasiIso
