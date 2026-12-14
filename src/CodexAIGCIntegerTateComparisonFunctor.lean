import CodexAIGCIntegerBoundedTateTensor

/-! Prepared, unverified: literal integer Tate tensor maps the entire raw
comparison diagram and preserves actual quasi-isomorphisms. -/
noncomputable section
namespace CodexAIGC.MixedHodge.IntegerTateTensor
open CategoryTheory Comparison
variable (R : Type) [CommRing R] (k : ℤ)

def boundedBasisNatIso : boundedFunctor R k ≅ 𝟭 (BoundedCochain (ModuleCat R)) :=
  NatIso.ofComponents (fun C => boundedBasisIso R k C) (by
    intro C D f
    exact (NatIso.mapHomologicalComplex (basisNatIso R k) (ComplexShape.up ℤ)).hom.naturality f)

theorem boundedFunctor_quasiIso {C D : BoundedCochain (ModuleCat R)} (f : C ⟶ D)
    (hf : BoundedCochain.quasiIso (ModuleCat R) f) :
    BoundedCochain.quasiIso (ModuleCat R) ((boundedFunctor R k).map f) := by
  have h := (boundedBasisNatIso R k).hom.naturality f
  change (boundedFunctor R k).map f ≫ (boundedBasisIso R k D).hom =
    (boundedBasisIso R k C).hom ≫ f at h
  have he : (boundedFunctor R k).map f =
      (boundedBasisIso R k C).hom ≫ f ≫ (boundedBasisIso R k D).inv := by
    change ((moduleFunctor R k).mapHomologicalComplex (ComplexShape.up ℤ)).map f =
      (basisChainIso R k C.complex).hom ≫ f ≫ (basisChainIso R k D.complex).inv
    change ((moduleFunctor R k).mapHomologicalComplex (ComplexShape.up ℤ)).map f ≫
      (basisChainIso R k D.complex).hom = (basisChainIso R k C.complex).hom ≫ f at h
    calc
      _ = ((basisChainIso R k C.complex).hom ≫ f) ≫
          (basisChainIso R k D.complex).inv :=
        (Iso.eq_comp_inv (basisChainIso R k D.complex)).mpr h
      _ = _ := Category.assoc _ _ _
  rw [he]
  change QuasiIso ((basisChainIso R k C.complex).hom ≫ f ≫ (basisChainIso R k D.complex).inv)
  letI : QuasiIso (f : C.complex ⟶ D.complex) := hf
  infer_instance

end CodexAIGC.MixedHodge.IntegerTateTensor