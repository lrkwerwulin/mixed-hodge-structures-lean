import CodexAIGCIntegerTateCoefficientRestriction
import CodexAIGCComparisonAppendHom
import CodexAIGCComparisonMapIdentity
import CodexAIGCCoefficientAugmentedPostcompose

/-! Prepared, unverified: full actual integer Tate source comparison,
with raw component diagram to the original comparison. The endpoint square
is the genuine scalar restriction of the S-linear lattice basis map. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
variable {R S : Type} [CommRing R] [CommRing S]
  {f : R →+* S} {X : BoundedCochain (ModuleCat R)}
  {Y : BoundedCochain (ModuleCat S)}

def integerTateSourceComparison (a : SourceLinearCoefficientPseudoMorphism f X Y) (k : ℤ) :
    SourceLinearCoefficientPseudoMorphism f (IntegerTateTensor.bounded R k X)
      (IntegerTateTensor.bounded S k Y) :=
  (a.map (IntegerTateTensor.boundedFunctor R k)
    (fun g hg => IntegerTateTensor.boundedFunctor_quasiIso R k g hg)).postcompose
      (integerTateRestrictionIso f Y k).hom (by
        change QuasiIso ((BoundedCochain.forget (ModuleCat R)).map
          (integerTateRestrictionIso f Y k).hom)
        infer_instance)

def integerTateSourceBasisHom (a : SourceLinearCoefficientPseudoMorphism f X Y) (k : ℤ) :
    PseudoMorphism.Hom (integerTateSourceComparison a k)
      (a.postcompose (𝟙 _) (by
        change QuasiIso (𝟙 ((restrictBoundedCochain f).obj Y).complex)
        infer_instance)) := by
  let τ := (IntegerTateTensor.boundedBasisNatIso R k).hom
  let h0 : PseudoMorphism.Hom
      (a.map (IntegerTateTensor.boundedFunctor R k)
        (fun g hg => IntegerTateTensor.boundedFunctor_quasiIso R k g hg)) a := {
    source := τ.app X
    target := τ.app ((restrictBoundedCochain f).obj Y)
    intermediate := τ.app a.intermediate
    shape_eq := rfl
    first_square := (τ.naturality a.first).symm
    tail := by
      have hh := a.tail.mapNaturalHom (IntegerTateTensor.boundedFunctor R k) (𝟭 _)
        (fun g hg => IntegerTateTensor.boundedFunctor_quasiIso R k g hg)
        (fun g hg => hg) τ
      simpa only [PseudoMorphism.map,Chain.castShape,Chain.map_identity,Functor.id_obj] using hh }
  refine h0.postcompose (integerTateRestrictionIso f Y k).hom
    (by
      change QuasiIso ((BoundedCochain.forget (ModuleCat R)).map
        (integerTateRestrictionIso f Y k).hom)
      infer_instance)
    (𝟙 _) (by
      change QuasiIso (𝟙 ((restrictBoundedCochain f).obj Y).complex)
      infer_instance)
    ((restrictBoundedCochain f).map (IntegerTateTensor.boundedBasisIso S k Y).hom) ?_
  change (IntegerTateTensor.boundedBasisIso R k _).hom ≫ 𝟙 _ = _
  rw [Category.comp_id]
  exact (integerTateRestriction_basis_square f Y k).symm

end CodexAIGC.MixedHodge.Comparison