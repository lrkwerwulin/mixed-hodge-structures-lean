import CodexAIGCConstantSheafDisjointProduct
import CodexAIGCOrdinaryPullbackSingleSections
import CodexAIGCStacksClosedModuleExact
import CodexAIGCFiniteSigmaClosedCover

/-! Ordinary cohomology of the actual disjoint union is computed by the
product of the ordinary pullbacks to its clopen pieces. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace HomologicalComplex

namespace CodexAIGC.OrdinaryCohomologyDisjointProduct
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open CoefficientContinuousCore OrdinaryPullbackSingleSections

variable (R : Type) [CommRing R]

private theorem directImage_quasiIso {S T : TopCat} (f : S ⟶ T)
    (hf : IsClosedEmbedding f.hom) : QuasiIso (directImageToDerived R f (constantPlus R S)) := by
  let C := constantPlus R S
  let a := nativeComplexInjectiveReplacementι R S C.obj (nativePlusLowerBound R S C)
  let F := TopCat.Sheaf.pushforward (ModuleCat R) f
  letI : F.Additive := ⟨by intros; rfl⟩
  letI : QuasiIso a := by dsimp [a]; infer_instance
  letI : F.PreservesHomology := ((Functor.exact_tfae F).out 3 2).mp
    (Stacks.ClosedModuleExact.preservesFinite R f hf)
  haveI : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map a) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology a F
  haveI : QuasiIso (directImageComplexMap R f a ≫ (DirectImageCochainFunctor.nativeIso R f _).hom) := by
    rw [DirectImageCochainFunctor.nativeIso_naturality]
    infer_instance
  exact quasiIso_of_comp_right (directImageComplexMap R f a) (DirectImageCochainFunctor.nativeIso R f _).hom

theorem pullbacks_bijective {T : TopCat} {ι : Type} [Finite ι] {S : ι → TopCat}
    (f : ∀ i, S i ⟶ T) (U : ι → Opens T) (hf : ∀ i, IsClosedEmbedding (f i).hom)
    (hr : ∀ i, Set.range (f i).hom = (U i : Set T))
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (hc : (⨆ i, U i) = ⊤) (n : ℤ) :
    Function.Bijective (fun x : ordinaryCohomology R T n => fun i => pullback R (f i) n x) := by
  let H := cohomology R T n
  let G := fun i => (TopCat.Sheaf.pushforward (ModuleCat R) (f i)).obj (constantSheaf R (S i))
  haveI : IsIso (Pi.lift (fun i => sheafUnit R (f i))) :=
    ConstantSheafDisjointProduct.unit_product_iso R f U (fun i => (hf i).isInducing) hr hd hc
  have h : Function.Bijective (fun x : H.obj (constantSheaf R T) => fun i => H.map (sheafUnit R (f i)) x) :=
    (ModuleSheafProductDecomposition.bijective_map_pi_lift_iff R H G
      (fun i => sheafUnit R (f i))).1 (ConcreteCategory.bijective_of_isIso _)
  let E := LinearEquiv.piCongrRight (fun i => (comparison R (f i) (directImage_quasiIso R (f i) (hf i)) n).toLinearEquiv)
  have heq : (fun x : ordinaryCohomology R T n => fun i => pullback R (f i) n x) =
      E ∘ (fun x : H.obj (constantSheaf R T) => fun i => H.map (sheafUnit R (f i)) x) := by
    funext x i
    exact ConcreteCategory.congr_hom (pullback_eq R (f i) (directImage_quasiIso R (f i) (hf i)) n) x
  rw [heq]
  exact E.bijective.comp h

theorem stratum_pullbacks_bijective {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (m : ℕ) (n : ℤ) :
    Function.Bijective (fun x : ordinaryCohomology R (multipleIntersectionModel D m).analytic.space n =>
      fun I : IntersectionIndex D m => pullback R (stratumCoproductInclusion D m I) n x) := by
  let A := multipleIntersectionModel D m
  let e (I : IntersectionIndex D m) := (intersectionModel D I.val).underlying.symm
  let sigmaHomeomorph : (Σ I : IntersectionIndex D m, intersectionSpace D I.val) ≃ₜ
      (Σ I : IntersectionIndex D m, (intersectionModel D I.val).analytic.space) :=
    { toEquiv := Equiv.sigmaCongrRight (fun I => (e I).toEquiv)
      continuous_toFun := continuous_sigma (fun I => continuous_sigmaMk.comp (e I).continuous)
      continuous_invFun := continuous_sigma (fun I => continuous_sigmaMk.comp (e I).symm.continuous) }
  let E := A.underlying.trans sigmaHomeomorph
  have he (I : IntersectionIndex D m) (x : (intersectionModel D I.val).analytic.space) :
      (stratumCoproductInclusion D m I).hom x = E.symm ⟨I,x⟩ := rfl
  apply pullbacks_bijective R _ (FiniteSigmaClosedCover.piece E) _ _
    (FiniteSigmaClosedCover.disjoint E) (FiniteSigmaClosedCover.cover E)
  · intro I
    have h : (stratumCoproductInclusion D m I).hom = fun x => E.symm ⟨I,x⟩ := funext (he I)
    rw [h]
    exact E.symm.isClosedEmbedding.comp IsClosedEmbedding.sigmaMk
  · intro I
    have h : (stratumCoproductInclusion D m I).hom = fun x => E.symm ⟨I,x⟩ := funext (he I)
    rw [h]
    exact FiniteSigmaClosedCover.range_eq E I

end CodexAIGC.OrdinaryCohomologyDisjointProduct
