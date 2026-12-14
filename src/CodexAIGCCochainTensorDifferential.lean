import CodexAIGCCochainTensorSummands
import CodexAIGCTensorFiltrationMaps
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.CochainTensor
open CategoryTheory HomologicalComplex
variable {K : Type u} [Field K]
/-- The actual total differential, over either Q or C, has its Koszul sign. -/
theorem inclusion_d (C D : CochainComplex (ModuleCat.{u} K) ℤ) (i j n : ℤ) (h : i+j=n) :
    HomologicalComplex.ιTensorObj C D i j n h ≫ (complex C D).d n (n+1) =
      ((MonoidalCategory.curriedTensor (ModuleCat.{u} K)).map (C.d i (i+1))).app (D.X j) ≫
        HomologicalComplex.ιTensorObj C D (i+1) j (n+1) (by omega) +
      i.negOnePow • (((MonoidalCategory.curriedTensor (ModuleCat.{u} K)).obj (C.X i)).map
        (D.d j (j+1)) ≫ HomologicalComplex.ιTensorObj C D i (j+1) (n+1) (by omega)) := by
  rw [HomologicalComplex.mapBifunctor.d_eq,Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁,HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₁_eq C D (MonoidalCategory.curriedTensor (ModuleCat.{u} K))
      (ComplexShape.up ℤ) (show (ComplexShape.up ℤ).Rel i (i+1) from rfl) j (n+1)
      (by change (i+1)+j=n+1; omega),
    HomologicalComplex.mapBifunctor.d₂_eq C D (MonoidalCategory.curriedTensor (ModuleCat.{u} K))
      (ComplexShape.up ℤ) i (show (ComplexShape.up ℤ).Rel j (j+1) from rfl) (n+1)
      (by change i+(j+1)=n+1; omega)]
  simp [ComplexShape.ε₁,ComplexShape.ε₂]

/-- The pointwise tensor differential on a genuine pure tensor summand. -/
theorem inclusion_d_tmul (C D : CochainComplex (ModuleCat.{u} K) ℤ) (i j n : ℤ) (h : i+j=n)
    (x : C.X i) (y : D.X j) :
    ((complex C D).d n (n+1)).hom ((HomologicalComplex.ιTensorObj C D i j n h).hom (x ⊗ₜ[K] y)) =
      (HomologicalComplex.ιTensorObj C D (i+1) j (n+1) (by omega)).hom
        ((C.d i (i+1)).hom x ⊗ₜ[K] y) +
      i.negOnePow • (HomologicalComplex.ιTensorObj C D i (j+1) (n+1) (by omega)).hom
        (x ⊗ₜ[K] (D.d j (j+1)).hom y) := by
  have hh := congrArg (fun f => f.hom (x ⊗ₜ[K] y)) (inclusion_d C D i j n h)
  simpa [ModuleCat.hom_whiskerLeft,ModuleCat.hom_whiskerRight,LinearMap.lTensor_tmul,LinearMap.rTensor_tmul] using! hh
end CodexAIGC.MixedHodge.CochainTensor



