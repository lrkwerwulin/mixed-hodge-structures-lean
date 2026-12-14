import CodexAIGCConstantModuleStalkNormalization
import CodexAIGCClosedPushforwardStalkwise
import Mathlib.LinearAlgebra.Dimension.Finite

/-! SOURCE CANDIDATE, NOT NATIVE-CHECKED.
Actual constant-module direct-image stalks for a closed embedding. Image
points use the original normalized constantModuleStalkIso and the actual
stalkPushforward isomorphism; outside points use the existing empty-preimage
zero-stalk theorem. This is an object/rank calculation, not a Phi comparison.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite

namespace CodexAIGC.ClosedConstantStalkRank
open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
open ConstantModuleStalkNormalization
attribute [local instance] Classical.propDecidable

variable (K : Type) [Field K] {A X : TopCat.{0}} (i : A ⟶ X)

abbrev pushedStalk (M : ModuleCat K) (x : X) :=
  moduleSheafStalk K
    ((TopCat.Sheaf.pushforward (ModuleCat K) i).obj (constantModuleSheaf K A M)) x

def imageStalkIso (hi : IsClosedEmbedding i.hom) (M : ModuleCat K) (a : A) :
    pushedStalk K i M (i a) ≅ M := by
  let B := constantModuleSheaf K A M
  letI : IsIso (TopCat.Presheaf.stalkPushforward (ModuleCat K) i B.obj a) :=
    TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
      (ModuleCat K) (f := i) hi.isInducing B.obj a
  exact asIso (TopCat.Presheaf.stalkPushforward (ModuleCat K) i B.obj a) ≪≫
    constantModuleStalkIso K A M a

theorem zero_off_range (hi : IsClosedEmbedding i.hom) (M : ModuleCat K)
    (x : X) (hx : x ∉ Set.range i.hom) : IsZero (pushedStalk K i M x) := by
  let B := constantModuleSheaf K A M
  have hB : IsZero (B.obj.obj (op ⊥)) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    exact (TopCat.Sheaf.isTerminalOfEmpty B).hom_ext _ _
  exact ClosedPushforwardStalkwise.zero_off_range i hi B.obj hB x hx

theorem pushed_finite (hi : IsClosedEmbedding i.hom) (M : ModuleCat K)
    [Module.Finite K M] (x : X) : Module.Finite K (pushedStalk K i M x) := by
  by_cases hx : x ∈ Set.range i.hom
  · obtain ⟨a, rfl⟩ := hx
    let e := (imageStalkIso K i hi M a).toLinearEquiv.symm
    exact Module.Finite.of_surjective e.toLinearMap e.surjective
  · letI : Subsingleton (pushedStalk K i M x) :=
      ModuleCat.subsingleton_of_isZero (zero_off_range K i hi M x hx)
    exact Module.Finite.of_surjective (0 : K →ₗ[K] pushedStalk K i M x)
      (fun m => ⟨0, Subsingleton.elim _ _⟩)

theorem pushed_finrank (hi : IsClosedEmbedding i.hom) (M : ModuleCat K)
    (x : X) : Module.finrank K (pushedStalk K i M x) =
      if x ∈ Set.range i.hom then Module.finrank K M else 0 := by
  by_cases hx : x ∈ Set.range i.hom
  · obtain ⟨a, rfl⟩ := hx
    rw [if_pos (Set.mem_range_self a)]
    exact (imageStalkIso K i hi M a).toLinearEquiv.finrank_eq
  · rw [if_neg hx]
    letI : Subsingleton (pushedStalk K i M x) :=
      ModuleCat.subsingleton_of_isZero (zero_off_range K i hi M x hx)
    exact Module.finrank_zero_of_subsingleton

theorem constant_finite (hi : IsClosedEmbedding i.hom) (x : X) :
    Module.Finite K (moduleSheafStalk K
      ((TopCat.Sheaf.pushforward (ModuleCat K) i).obj (constantSheaf K A)) x) :=
  pushed_finite K i hi (ModuleCat.of K K) x

theorem constant_finrank (hi : IsClosedEmbedding i.hom) (x : X) :
    Module.finrank K (moduleSheafStalk K
      ((TopCat.Sheaf.pushforward (ModuleCat K) i).obj (constantSheaf K A)) x) =
      if x ∈ Set.range i.hom then 1 else 0 := by
  change Module.finrank K (pushedStalk K i (ModuleCat.of K K) x) = _
  rw [pushed_finrank K i hi (ModuleCat.of K K) x, Module.finrank_self]

end CodexAIGC.ClosedConstantStalkRank

#print axioms CodexAIGC.ClosedConstantStalkRank.imageStalkIso
#print axioms CodexAIGC.ClosedConstantStalkRank.zero_off_range
#print axioms CodexAIGC.ClosedConstantStalkRank.pushed_finite
#print axioms CodexAIGC.ClosedConstantStalkRank.pushed_finrank
#print axioms CodexAIGC.ClosedConstantStalkRank.constant_finite
#print axioms CodexAIGC.ClosedConstantStalkRank.constant_finrank
