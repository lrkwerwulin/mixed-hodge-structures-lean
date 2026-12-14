import CodexAIGCStacksSmoothFieldGeometricNormal431
import CodexAIGCStacksNormalConnected431
import Mathlib.AlgebraicGeometry.Noetherian

/-!
SPDX-License-Identifier: Apache-2.0
Source-only unfrozen draft of the remaining original connected-smooth integral theorem.
The complete original head and proof are retained from fixed-c496 NormalConnectedIntegral.
Its field-normal producer originates in AmpleSmoothIrreducible; the connected-smooth
declaration itself is in Properties/NormalConnectedIntegral. The already reviewed field-normal
and normal-connected statements are imported, without adding normality or Noetherian premises.
No native, kernel, source-packet review, full0559/057K or chapter acceptance is asserted.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits
universe u
namespace AlgebraicGeometry

/-- **A connected scheme smooth over a field is integral.** -/
theorem isIntegral_of_smooth_of_connectedSpace {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] [ConnectedSpace X] : IsIntegral X :=
  have := isNormal_of_smooth_over_field f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  isIntegral_of_isNormal_of_connectedSpace X

end AlgebraicGeometry

#print axioms AlgebraicGeometry.isIntegral_of_smooth_of_connectedSpace
