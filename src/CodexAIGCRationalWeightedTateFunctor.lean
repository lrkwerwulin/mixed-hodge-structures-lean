import CodexAIGCRationalWeightedTateTensor
import CodexAIGCWeightedTatePeriod

/-! Prepared, unverified: genuine functor on literal rational Tate tensor
carriers. It is naturally isomorphic to weight reindexing, and preserves
filtered quasi-isomorphisms through that actual natural isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.RationalTateTensor
open CategoryTheory
variable {K : Type} [Field K] [Algebra ℚ K]

def weightedMap {C D : BoundedWeightedCochain K} (f : C ⟶ D) (k : ℤ) :
    bounded C k ⟶ bounded D k where
  chainMap := ((moduleFunctor K k).mapHomologicalComplex (ComplexShape.up ℤ)).map f.chainMap
  weight_preserves := by
    intro i a
    rintro y ⟨x,hx,rfl⟩
    change basisEquiv K k (D.weighted.complex.X i)
      ((moduleFunctor K k).map (f.chainMap.f i) x) ∈ (D.weighted.weight i).step (a+2*k)
    rw [basisEquiv_naturality]
    exact f.weight_preserves i (a+2*k)
      ⟨basisEquiv K k (C.weighted.complex.X i) x,hx,rfl⟩

def weightedFunctor (k : ℤ) : BoundedWeightedCochain K ⥤ BoundedWeightedCochain K where
  obj C := bounded C k
  map f := weightedMap f k
  map_id C := by
    apply WeightedCochainComplex.Map.ext
    exact ((moduleFunctor K k).mapHomologicalComplex (ComplexShape.up ℤ)).map_id _
  map_comp f g := by
    apply WeightedCochainComplex.Map.ext
    exact ((moduleFunctor K k).mapHomologicalComplex (ComplexShape.up ℤ)).map_comp _ _

def weightedBasisNatIso (k : ℤ) :
    weightedFunctor (K:=K) k ≅ BoundedWeightedCochain.weightReindexFunctor (2*k) :=
  NatIso.ofComponents (fun C => boundedBasisIso C k) (by
    intro C D f
    apply WeightedCochainComplex.Map.ext
    exact (NatIso.mapHomologicalComplex (basisNatIso K k)
      (ComplexShape.up ℤ)).hom.naturality f.chainMap)

theorem weightedFunctor_filteredQuasiIso {C D : BoundedWeightedCochain K}
    (f : C ⟶ D) (hf : BoundedWeightedCochain.filteredQuasiIso f) (k : ℤ) :
    BoundedWeightedCochain.filteredQuasiIso ((weightedFunctor k).map f) := by
  have h := (weightedBasisNatIso (K:=K) k).hom.naturality f
  change (weightedFunctor k).map f ≫ (boundedBasisIso D k).hom =
    (boundedBasisIso C k).hom ≫
      (BoundedWeightedCochain.weightReindexFunctor (2*k)).map f at h
  have he : (weightedFunctor k).map f =
      (boundedBasisIso C k).hom ≫
        (BoundedWeightedCochain.weightReindexFunctor (2*k)).map f ≫
          (boundedBasisIso D k).inv := by
    calc
      _ = ((boundedBasisIso C k).hom ≫
          (BoundedWeightedCochain.weightReindexFunctor (2*k)).map f) ≫
            (boundedBasisIso D k).inv :=
        (Iso.eq_comp_inv (boundedBasisIso D k)).mpr h
      _ = _ := Category.assoc _ _ _
  rw [he]
  intro a
  let J := BoundedWeightedCochain.gradedFunctor a ⋙
    Comparison.BoundedCochain.forget (ModuleCat K)
  change QuasiIso (J.map ((boundedBasisIso C k).hom ≫
    (BoundedWeightedCochain.weightReindexFunctor (2*k)).map f ≫ (boundedBasisIso D k).inv))
  rw [Functor.map_comp,Functor.map_comp]
  have hm := BoundedWeightedCochain.weightReindex_filteredQuasiIso f hf (2*k) a
  change QuasiIso (J.map ((BoundedWeightedCochain.weightReindexFunctor (2*k)).map f)) at hm
  letI := hm
  infer_instance
end CodexAIGC.MixedHodge.RationalTateTensor