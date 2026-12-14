import CodexAIGCNormalizedHodgeEulerSupport
import CodexAIGCMixedCohomology

/-! Local Euler cancellation for an actual square-zero pair in rational MHS. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
namespace MixedHodgeComplexPair

/-- A term is the sum of its incoming boundaries, actual cohomology, and outgoing image.
Both relations are the actual kernel/image and image/cokernel short exact sequences. -/
theorem objectClass_decomposition (C : MixedHodgeComplexPair.{u}) :
    MixedGrothendieckGroup.objectClass C.middle =
      MixedGrothendieckGroup.objectClass (MixedGrothendieckGroup.imageObject (X := C.prev) (Y := C.cycles) C.incoming) +
      MixedGrothendieckGroup.objectClass C.cohomology +
      MixedGrothendieckGroup.objectClass (MixedGrothendieckGroup.imageObject C.dNext) := by
  have hk := MixedGrothendieckGroup.objectClass_kernel_image C.dNext
  have hc := MixedGrothendieckGroup.objectClass_image_cokernel
    (X := C.prev) (Y := C.cycles) C.incoming
  change MixedGrothendieckGroup.objectClass C.middle =
    MixedGrothendieckGroup.objectClass C.cycles +
      MixedGrothendieckGroup.objectClass (MixedGrothendieckGroup.imageObject C.dNext) at hk
  change MixedGrothendieckGroup.objectClass C.cycles =
    MixedGrothendieckGroup.objectClass (MixedGrothendieckGroup.imageObject (X := C.prev) (Y := C.cycles) C.incoming) +
      MixedGrothendieckGroup.objectClass C.cohomology at hc
  rw [hk, hc]

/-- The actual cohomology class is obtained by subtracting the two boundary-image classes. -/
theorem cohomology_objectClass (C : MixedHodgeComplexPair.{u}) :
    MixedGrothendieckGroup.objectClass C.cohomology =
      MixedGrothendieckGroup.objectClass C.middle -
      MixedGrothendieckGroup.objectClass (MixedGrothendieckGroup.imageObject (X := C.prev) (Y := C.cycles) C.incoming) -
      MixedGrothendieckGroup.objectClass (MixedGrothendieckGroup.imageObject C.dNext) := by
  rw [C.objectClass_decomposition]
  abel

/-- Including cycles into the middle term identifies the actual incoming image MHS. -/
def incomingImageMorphism (C : MixedHodgeComplexPair.{u}) :
    MixedGrothendieckGroup.imageObject (X := C.prev) (Y := C.cycles) C.incoming ⟶
      MixedGrothendieckGroup.imageObject C.dPrev := by
  let l : LinearMap.range C.incoming.linear →ₗ[ℚ] LinearMap.range C.dPrev.linear :=
    { toFun := fun x => ⟨x.val.val, by
        obtain ⟨a,ha⟩ := x.property
        exact ⟨a, congrArg Subtype.val ha⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfac : (LinearMap.range C.dPrev.linear).subtype.comp l =
      (LinearMap.ker C.dNext.linear).subtype.comp
        (LinearMap.range C.incoming.linear).subtype := rfl
  refine { linear := l, weight_preserves := ?_, hodge_preserves := ?_ }
  · intro n
    rintro y ⟨x,hx,rfl⟩
    exact hx
  · intro p
    rintro y ⟨x,hx,rfl⟩
    change (LinearMap.range C.dPrev.linear).subtype.baseChange ℂ
      (l.baseChange ℂ x) ∈ C.middle.hodge.hodge.step p
    change (LinearMap.ker C.dNext.linear).subtype.baseChange ℂ
      ((LinearMap.range C.incoming.linear).subtype.baseChange ℂ x) ∈
        C.middle.hodge.hodge.step p at hx
    have hc := congrArg (fun f => f.baseChange ℂ) hfac
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hc
    change ((LinearMap.range C.dPrev.linear).subtype.baseChange ℂ).comp
      (l.baseChange ℂ) x ∈ C.middle.hodge.hodge.step p
    rw [hc]
    exact hx

theorem incomingImageMorphism_bijective (C : MixedHodgeComplexPair.{u}) :
    Function.Bijective C.incomingImageMorphism.linear := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply Subtype.ext
    have hh := congrArg (fun z : LinearMap.range C.dPrev.linear => z.val) h
    change x.val.val = y.val.val at hh
    exact hh
  · intro y
    obtain ⟨a,ha⟩ := y.property
    refine ⟨⟨C.incoming.linear a, ⟨a,rfl⟩⟩, ?_⟩
    exact Subtype.ext ha

def incomingImageIso (C : MixedHodgeComplexPair.{u}) :
    MixedGrothendieckGroup.imageObject (X := C.prev) (Y := C.cycles) C.incoming ≅
      MixedGrothendieckGroup.imageObject C.dPrev :=
  MixedHodgeCat.isoOfBijective C.incomingImageMorphism C.incomingImageMorphism_bijective

/-- Local Euler identity in terms of the two original differentials. -/
theorem cohomology_objectClass_original (C : MixedHodgeComplexPair.{u}) :
    MixedGrothendieckGroup.objectClass C.cohomology =
      MixedGrothendieckGroup.objectClass C.middle -
      MixedGrothendieckGroup.objectClass (MixedGrothendieckGroup.imageObject C.dPrev) -
      MixedGrothendieckGroup.objectClass (MixedGrothendieckGroup.imageObject C.dNext) := by
  rw [C.cohomology_objectClass,
    MixedGrothendieckGroup.objectClass_iso C.incomingImageIso]

end MixedHodgeComplexPair
end CodexAIGC.MixedHodge



