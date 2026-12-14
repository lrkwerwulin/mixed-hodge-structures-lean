import CodexAIGCMixedCohomologyGrothendieck
import CodexAIGCPureCohomology

/-! Actual pure differential-pair relations inside rational mixed-Hodge K0. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory Complexification
namespace PureEuler
variable {A B D : Type u} [AddCommGroup A] [Module ℚ A] [FiniteDimensional ℚ A]
  [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B]
  [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D] {k : ℤ}

def object (H : PureHodgeStructure A k) : MixedHodgeCat.{u} where
  carrier := ModuleCat.of ℚ A
  hodge := H.toMixed

 theorem kernel_image (HA : PureHodgeStructure A k) (HB : PureHodgeStructure B k)
    (f : PureHodgeMorphism HA HB) :
    MixedGrothendieckGroup.objectClass (object HA) =
      MixedGrothendieckGroup.objectClass (object f.kernel) +
      MixedGrothendieckGroup.objectClass (object f.image) := by
  apply MixedGrothendieckGroup.objectClass_shortExact
    (X := object f.kernel) (Y := object HA) (Z := object f.image)
    f.kernelInclusion.toMixed f.imageProjection.toMixed
  refine ⟨Subtype.val_injective, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      exact ⟨⟨x, congrArg Subtype.val hx⟩,rfl⟩
    · rintro ⟨x,rfl⟩
      exact Subtype.ext x.property
  · rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩

 theorem image_cokernel (HA : PureHodgeStructure A k) (HB : PureHodgeStructure B k)
    (f : PureHodgeMorphism HA HB) :
    MixedGrothendieckGroup.objectClass (object HB) =
      MixedGrothendieckGroup.objectClass (object f.image) +
      MixedGrothendieckGroup.objectClass (object f.cokernel) := by
  apply MixedGrothendieckGroup.objectClass_shortExact
    (X := object f.image) (Y := object HB) (Z := object f.cokernel)
    f.imageInclusion.toMixed f.cokernelProjection.toMixed
  refine ⟨Subtype.val_injective, ?_, (LinearMap.range f.linear).mkQ_surjective⟩
  intro y
  constructor
  · intro hy
    exact ⟨⟨y,(Submodule.Quotient.mk_eq_zero _).mp hy⟩,rfl⟩
  · rintro ⟨y,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr y.property

variable (HA : PureHodgeStructure A k) (HB : PureHodgeStructure B k)
  (HD : PureHodgeStructure D k) (f : PureHodgeMorphism HA HB)
  (g : PureHodgeMorphism HB HD) (hfg : g.linear.comp f.linear=0)

def incomingImageMorphism :
    PureHodgeMorphism (pureCohomologyIncoming HA HB HD f g hfg).image f.image := by
  let l : LinearMap.range (pureCohomologyIncoming HA HB HD f g hfg).linear →ₗ[ℚ]
      LinearMap.range f.linear :=
    { toFun := fun x => ⟨x.val.val, by
        obtain ⟨a,ha⟩ := x.property
        exact ⟨a, congrArg Subtype.val ha⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfac : (LinearMap.range f.linear).subtype.comp l =
      (LinearMap.ker g.linear).subtype.comp
        (LinearMap.range (pureCohomologyIncoming HA HB HD f g hfg).linear).subtype := rfl
  refine { linear := l, preserves := ?_ }
  intro p
  rintro y ⟨x,hx,rfl⟩
  change (LinearMap.range f.linear).subtype.baseChange ℂ (l.baseChange ℂ x) ∈ HB.hodge.step p
  change (LinearMap.ker g.linear).subtype.baseChange ℂ
    ((LinearMap.range (pureCohomologyIncoming HA HB HD f g hfg).linear).subtype.baseChange ℂ x)
      ∈ HB.hodge.step p at hx
  have hc := congrArg (fun f => f.baseChange ℂ) hfac
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at hc
  change ((LinearMap.range f.linear).subtype.baseChange ℂ).comp (l.baseChange ℂ) x ∈ HB.hodge.step p
  rw [hc]
  exact hx

def incomingImageIso : object (pureCohomologyIncoming HA HB HD f g hfg).image ≅ object f.image :=
  MixedHodgeCat.isoOfBijective (incomingImageMorphism HA HB HD f g hfg).toMixed (by
    constructor
    · intro x y h
      apply Subtype.ext
      apply Subtype.ext
      have hh := congrArg (fun z : LinearMap.range f.linear => z.val) h
      change x.val.val = y.val.val at hh
      exact hh
    · intro y
      obtain ⟨a,ha⟩ := y.property
      refine ⟨⟨(pureCohomologyIncoming HA HB HD f g hfg).linear a,⟨a,rfl⟩⟩, ?_⟩
      exact Subtype.ext ha)

/-- The actual d1-cohomology class uses the two original pure differential images. -/
theorem cohomology_class :
    MixedGrothendieckGroup.objectClass (object (pureCohomology HA HB HD f g hfg)) =
      MixedGrothendieckGroup.objectClass (object HB) -
      MixedGrothendieckGroup.objectClass (object f.image) -
      MixedGrothendieckGroup.objectClass (object g.image) := by
  have hk := kernel_image HB HD g
  have hc := image_cokernel HA g.kernel (pureCohomologyIncoming HA HB HD f g hfg)
  rw [MixedGrothendieckGroup.objectClass_iso (incomingImageIso HA HB HD f g hfg)] at hc
  change MixedGrothendieckGroup.objectClass (object g.kernel) =
    MixedGrothendieckGroup.objectClass (object f.image) +
    MixedGrothendieckGroup.objectClass (object (pureCohomology HA HB HD f g hfg)) at hc
  rw [hk,hc]
  abel

end PureEuler
end CodexAIGC.MixedHodge
