import CodexAIGCNativeScalarExtensionTensor
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
universe u v w
namespace CodexAIGC.MixedHodge.NativeScalarExtension
open CategoryTheory
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- Scalar extension with its actual canonical algebra tensor carrier. -/
def actualTensorFunctor : ModuleCat.{w} R ⥤ ModuleCat.{max v w} S where
  obj M := ModuleCat.of S (S ⊗[R] M)
  map f := ModuleCat.ofHom (f.hom.baseChange S)
  map_id M := by
    apply ModuleCat.hom_ext
    exact LinearMap.baseChange_id
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact LinearMap.baseChange_comp f.hom g.hom

/-- The native dictionary and actual algebra tensor functor are naturally
isomorphic by the proved generator-level map comparison. -/
def dictionaryNatIso : ModuleCat.extendScalars (algebraMap R S) ≅ actualTensorFunctor :=
  NatIso.ofComponents (fun M => (tensorEquiv M).toModuleIso) (by
    intro M N f
    apply ModuleCat.hom_ext
    ext x
    exact tensorEquiv_naturality f x)
end CodexAIGC.MixedHodge.NativeScalarExtension