import CodexAIGCNativeGodementDerivedPushBoundedExact20261130
import CodexAIGCDerivedFilteredPushData20261130

/-!
# The actual associated-graded comparison for filtered spatial Godement pushforward

The weight quotient is a specified short exact diagram of bounded native
sheaf complexes.  The preceding bounded-exactness theorem proves that its
Godement-derived spatial pushforward is still short exact.  Its actual
right arrow is therefore a cokernel, furnishing the canonical comparison
with the associated graded of the existing image filtration.

No `PreservesHomology` instance for the unrestricted derived-pushforward
functor is assumed or installed.  Preservation of arbitrary bounded chain
quasi-isomorphisms remains a separate obligation.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.DerivedFilteredPush

open CodexAIGC.MixedHodge
open NativeModuleSheaves NativeSheafFilteredComplexData ExactFunctorFiltrations
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

variable (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)

/-- The original weight inclusion and its actual cokernel projection. -/
def weightQuotient (C : BoundedFiltered R S) (a : ℤ) : ShortComplex (Complex R S) :=
  ShortComplex.mk (C.weight.gradedInclusion a) (C.weight.gradedProjection a)
    (C.weight.gradedInclusion_projection a)

theorem weightQuotient_shortExact (C : BoundedFiltered R S) (a : ℤ) :
    (weightQuotient R C a).ShortExact := by
  exact {
    exact := ShortComplex.exact_cokernel (C.weight.gradedInclusion a)
    mono_f := by
      change Mono (Subobject.ofLE (C.weight.step (a-1)) (C.weight.step a)
        (C.weight.monotone (by omega)))
      infer_instance
    epi_g := by
      change Epi (cokernel.π (C.weight.gradedInclusion a))
      infer_instance }

/-- All three objects inherit the actual lower bound of the ambient
filtered complex, so the bounded pushforward exactness theorem applies. -/
theorem pushedWeightQuotient_shortExact (C : BoundedFiltered R S) (a : ℤ) :
    ((weightQuotient R C a).map (godementDerivedPushFunctor R f)).ShortExact := by
  obtain ⟨d, hd⟩ := C.boundedBelow
  letI := hd
  letI : (weightQuotient R C a).X₁.IsStrictlyGE d := by
    change (C.weight.step (a-1) : Complex R S).IsStrictlyGE d
    exact subcomplex_isStrictlyGE (C.weight.step (a-1)) d
  letI : (weightQuotient R C a).X₂.IsStrictlyGE d := by
    change (C.weight.step a : Complex R S).IsStrictlyGE d
    exact subcomplex_isStrictlyGE (C.weight.step a) d
  letI : (weightQuotient R C a).X₃.IsStrictlyGE d := by
    change (C.weight.graded a).IsStrictlyGE d
    exact graded_isStrictlyGE C a d
  exact NativeGodement.BoundedDirectImageExactness.map_shortExact R f
    (weightQuotient R C a) (weightQuotient_shortExact R C a) d

/-- The cokernel comparison is obtained from the actual pushed short
exact sequence, rather than an unproved global exactness instance. -/
def gradeCokernelIso (C : BoundedFiltered R S) (a : ℤ) :
    cokernel ((godementDerivedPushFunctor R f).map (C.weight.gradedInclusion a)) ≅
      (godementDerivedPushFunctor R f).obj (C.weight.graded a) :=
  IsColimit.coconePointUniqueUpToIso
    (cokernelIsCokernel ((godementDerivedPushFunctor R f).map (C.weight.gradedInclusion a)))
    (pushedWeightQuotient_shortExact R f C a).gIsCokernel

@[reassoc] theorem gradeCokernelIso_projection (C : BoundedFiltered R S) (a : ℤ) :
    cokernel.π ((godementDerivedPushFunctor R f).map (C.weight.gradedInclusion a)) ≫
        (gradeCokernelIso R f C a).hom =
      (godementDerivedPushFunctor R f).map (C.weight.gradedProjection a) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel ((godementDerivedPushFunctor R f).map (C.weight.gradedInclusion a)))
    (pushedWeightQuotient_shortExact R f C a).gIsCokernel WalkingParallelPair.one

/-- Canonical comparison for the exact original filtration used by
`derivedFilteredPush`. -/
def gradedIso (C : BoundedFiltered R S) (a : ℤ) :
    (derivedFilteredPush R f C).weight.graded a ≅
      (godementDerivedPushFunctor R f).obj (C.weight.graded a) :=
  cokernel.mapIso _ ((godementDerivedPushFunctor R f).map (C.weight.gradedInclusion a))
    (weightStepIso R f C (a-1)) (weightStepIso R f C a)
    (by
      change Subobject.ofLE
          (mappedSubobject (godementDerivedPushFunctor R f) (C.weight.step (a-1)))
          (mappedSubobject (godementDerivedPushFunctor R f) (C.weight.step a))
          (mappedSubobject_monotone _ (C.weight.monotone (by omega))) ≫
            (mappedSubobjectIso (godementDerivedPushFunctor R f) (C.weight.step a)).hom =
        (mappedSubobjectIso (godementDerivedPushFunctor R f) (C.weight.step (a-1))).hom ≫
          (godementDerivedPushFunctor R f).map
            (Subobject.ofLE (C.weight.step (a-1)) (C.weight.step a)
              (C.weight.monotone (by omega)))
      rw [mappedSubobject_inclusion (godementDerivedPushFunctor R f)
        (C.weight.step (a-1)) (C.weight.step a) (C.weight.monotone (by omega))]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]) ≪≫
    gradeCokernelIso R f C a

/-- Specialize the actual cokernel universal-property formula once,
before supplying any filtered-object or spatial functor expression. -/
private theorem cokernelMap_projection (X : TopCat)
    {A B A' B' : Complex R X} (g : A ⟶ B) (g' : A' ⟶ B')
    (u : A ⟶ A') (v : B ⟶ B') (h : g ≫ v = u ≫ g') :
    cokernel.π g ≫ cokernel.map g g' u v h = v ≫ cokernel.π g' := by
  exact cokernel.π_desc _ _ _

/-- Normalization of the associated-graded comparison on the original
weight projection. -/
@[reassoc] theorem gradedIso_projection (C : BoundedFiltered R S) (a : ℤ) :
    (derivedFilteredPush R f C).weight.gradedProjection a ≫ (gradedIso R f C a).hom =
      (weightStepIso R f C a).hom ≫
        (godementDerivedPushFunctor R f).map (C.weight.gradedProjection a) := by
  change cokernel.π ((derivedFilteredPush R f C).weight.gradedInclusion a) ≫
      (gradedIso R f C a).hom = _
  rw [gradedIso, Iso.trans_hom, ← Category.assoc, cokernel.mapIso_hom,
    cokernelMap_projection R T, Category.assoc, gradeCokernelIso_projection R f C a]

/-- The actual cokernel-map square, with the space and both filtered
objects supplied explicitly before elaborating its graded map. -/
private theorem gradedProjection_comp (X : TopCat) (C D : BoundedFiltered R X)
    (u : C ⟶ D) (a : ℤ) :
    C.weight.gradedProjection a ≫ u.gradedMap a =
      u.weightMap a ≫ D.weight.gradedProjection a := by
  exact cokernelMap_projection R X
    (C.weight.gradedInclusion a) (D.weight.gradedInclusion a)
    (u.weightMap (a-1)) (u.weightMap a) (u.gradedInclusion_square a)

/-- The comparison intertwines the specified resolved graded map with
the derived pushforward of the original graded map. -/
theorem gradedIso_naturality {C D : BoundedFiltered R S}
    (u : C ⟶ D) (a : ℤ) :
    (gradedIso R f C a).hom ≫ (godementDerivedPushFunctor R f).map (u.gradedMap a) =
      (map R f u).gradedMap a ≫ (gradedIso R f D a).hom := by
  let F : Complex R S ⥤ Complex R T := godementDerivedPushFunctor R f
  let pC := C.weight.gradedProjection a
  let pD := D.weight.gradedProjection a
  let qC := (derivedFilteredPush R f C).weight.gradedProjection a
  let qD := (derivedFilteredPush R f D).weight.gradedProjection a
  let eC := (gradedIso R f C a).hom
  let eD := (gradedIso R f D a).hom
  let wC := (weightStepIso R f C a).hom
  let wD := (weightStepIso R f D a).hom
  let uW := u.weightMap a
  let uG := u.gradedMap a
  let vW := (map R f u).weightMap a
  let vG := (map R f u).gradedMap a
  have hC : qC ≫ eC = wC ≫ F.map pC := gradedIso_projection R f C a
  have hD : qD ≫ eD = wD ≫ F.map pD := gradedIso_projection R f D a
  have hW : vW ≫ wD = wC ≫ F.map uW := map_weightStep R f u a
  have hp : pC ≫ uG = uW ≫ pD := gradedProjection_comp R S C D u a
  have hq : qC ≫ vG = vW ≫ qD :=
    gradedProjection_comp R T (derivedFilteredPush R f C)
      (derivedFilteredPush R f D) (map R f u) a
  letI : Epi qC := by
    change Epi (cokernel.π ((derivedFilteredPush R f C).weight.gradedInclusion a))
    infer_instance
  change eC ≫ F.map uG = vG ≫ eD
  apply (cancel_epi qC).1
  calc
    qC ≫ (eC ≫ F.map uG) = (qC ≫ eC) ≫ F.map uG :=
      (Category.assoc qC eC (F.map uG)).symm
    _ = (wC ≫ F.map pC) ≫ F.map uG :=
      congrArg (fun k => k ≫ F.map uG) hC
    _ = wC ≫ (F.map pC ≫ F.map uG) :=
      Category.assoc wC (F.map pC) (F.map uG)
    _ = wC ≫ F.map (pC ≫ uG) :=
      congrArg (fun k => wC ≫ k) (F.map_comp pC uG).symm
    _ = wC ≫ F.map (uW ≫ pD) :=
      congrArg (fun k => wC ≫ F.map k) hp
    _ = wC ≫ (F.map uW ≫ F.map pD) :=
      congrArg (fun k => wC ≫ k) (F.map_comp uW pD)
    _ = (wC ≫ F.map uW) ≫ F.map pD :=
      (Category.assoc wC (F.map uW) (F.map pD)).symm
    _ = (vW ≫ wD) ≫ F.map pD :=
      congrArg (fun k => k ≫ F.map pD) hW.symm
    _ = vW ≫ (wD ≫ F.map pD) :=
      Category.assoc vW wD (F.map pD)
    _ = vW ≫ (qD ≫ eD) :=
      congrArg (fun k => vW ≫ k) hD.symm
    _ = (vW ≫ qD) ≫ eD :=
      (Category.assoc vW qD eD).symm
    _ = (qC ≫ vG) ≫ eD :=
      congrArg (fun k => k ≫ eD) hq.symm
    _ = qC ≫ (vG ≫ eD) := Category.assoc qC vG eD

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.DerivedFilteredPush
