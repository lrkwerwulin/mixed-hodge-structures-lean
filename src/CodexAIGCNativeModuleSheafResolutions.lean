import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.Sheaves.Sheaf

/-! Actual sheafification, Grothendieck structure and injective resolutions
for native module-valued sheaves. None of these outputs is an assumption. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopologicalSpace
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

abbrev ModuleSheaf :=
  CategoryTheory.Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)

instance nativeHasSheafify : HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{u} R) :=
  inferInstance

instance nativeGrothendieck : IsGrothendieckAbelian.{u} (ModuleSheaf R X) :=
  inferInstance

instance nativeEnoughInjectives : EnoughInjectives (ModuleSheaf R X) :=
  inferInstance

def nativeInjectiveResolution (S : ModuleSheaf R X) : InjectiveResolution S :=
  InjectiveResolution.of S

end CodexAIGC.MixedHodge.NativeModuleSheaves
