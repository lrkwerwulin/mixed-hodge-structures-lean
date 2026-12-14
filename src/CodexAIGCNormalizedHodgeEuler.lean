import CodexAIGCMixedGrothendieckWeights
import CodexAIGCHodgeE2Convergence

/-! Finite Euler classes for normalized rational mixed Hodge complexes.
The ordinary Grothendieck group has no infinite summation operation.  Consequently
finite support is explicit; bounded below and finite-dimensional individual
cohomology groups alone do not supply this hypothesis.  This module does not
assert the general sheaf/comparison version of book (III-11). -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
namespace MixedGrothendieckGroup

def kernelObject {X Y : MixedHodgeCat.{u}} (f : X ⟶ Y) : MixedHodgeCat.{u} where
  carrier := ModuleCat.of ℚ (LinearMap.ker f.linear)
  hodge := f.kernel

def imageObject {X Y : MixedHodgeCat.{u}} (f : X ⟶ Y) : MixedHodgeCat.{u} where
  carrier := ModuleCat.of ℚ (LinearMap.range f.linear)
  hodge := f.image

def cokernelObject {X Y : MixedHodgeCat.{u}} (f : X ⟶ Y) : MixedHodgeCat.{u} where
  carrier := ModuleCat.of ℚ (Y.carrier ⧸ LinearMap.range f.linear)
  hodge := f.cokernel

theorem kernel_image_shortExact {X Y : MixedHodgeCat.{u}} (f : X ⟶ Y) :
    MixedHodgeCat.ShortExactData
      (X := kernelObject f) (Y := X) (Z := imageObject f)
      f.kernelInclusion f.imageProjection := by
  refine ⟨Subtype.val_injective, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      refine ⟨⟨x, ?_⟩, rfl⟩
      exact congrArg Subtype.val hx
    · rintro ⟨x,rfl⟩
      exact Subtype.ext x.property
  · rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩

theorem image_cokernel_shortExact {X Y : MixedHodgeCat.{u}} (f : X ⟶ Y) :
    MixedHodgeCat.ShortExactData
      (X := imageObject f) (Y := Y) (Z := cokernelObject f)
      f.imageInclusion f.cokernelProjection := by
  refine ⟨Subtype.val_injective, ?_, (LinearMap.range f.linear).mkQ_surjective⟩
  intro y
  constructor
  · intro hy
    exact ⟨⟨y, (Submodule.Quotient.mk_eq_zero _).mp hy⟩, rfl⟩
  · rintro ⟨y,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr y.property

theorem objectClass_kernel_image {X Y : MixedHodgeCat.{u}} (f : X ⟶ Y) :
    objectClass X = objectClass (kernelObject f) + objectClass (imageObject f) :=
  objectClass_shortExact _ _ (kernel_image_shortExact f)

theorem objectClass_image_cokernel {X Y : MixedHodgeCat.{u}} (f : X ⟶ Y) :
    objectClass Y = objectClass (imageObject f) + objectClass (cokernelObject f) :=
  objectClass_shortExact _ _ (image_cokernel_shortExact f)

/-- The local K0 cancellation identity uses actual induced kernel/image/cokernel MHS. -/
theorem objectClass_kernel_cokernel {X Y : MixedHodgeCat.{u}} (f : X ⟶ Y) :
    objectClass X - objectClass Y =
      objectClass (kernelObject f) - objectClass (cokernelObject f) := by
  rw [objectClass_kernel_image f, objectClass_image_cokernel f]
  abel

end MixedGrothendieckGroup
namespace NormalizedRationalMixedHodgeComplex
variable (H : NormalizedRationalMixedHodgeComplex.{u})

/-- Finite cohomological support is additional to the normalized MHC axioms. -/
structure FiniteCohomologySupport where
  degrees : Finset ℤ
  outside_zero : ∀ n ∉ degrees, Subsingleton (H.filtered.complex.homology n)

/-- Finite support of the actual E1 page, with filtration index and cohomological degree. -/
structure FiniteEOneSupport where
  indices : Finset (ℤ × ℤ)
  outside_zero : ∀ a n, (a,n) ∉ indices → Subsingleton (H.filtered.SpectralPage 1 a n)

/-- The parity sign is an integer, also for negative cohomological degrees. -/
def eulerSign (n : ℤ) : ℤ := if Even n then 1 else -1

/-- Finite Euler class of the actual cohomology mixed Hodge structures. -/
def cohomologyEulerClass (S : H.FiniteCohomologySupport) : MixedGrothendieckGroup.{u} :=
  ∑ n ∈ S.degrees, eulerSign n • MixedGrothendieckGroup.objectClass (H.cohomologyObject n)

/-- E1 consists of the actual pure Hodge structures on graded-complex cohomology. -/
def eOneMixedObject (a n : ℤ) : MixedHodgeCat.{u} where
  carrier := ModuleCat.of ℚ (H.filtered.SpectralPage 1 a n)
  hodge := (H.eOnePure a n).toMixed

/-- The finite weight-graded-complex Euler class, in actual rational MHS K0. -/
def eOneEulerClass (S : H.FiniteEOneSupport) : MixedGrothendieckGroup.{u} :=
  ∑ i ∈ S.indices, eulerSign i.2 • MixedGrothendieckGroup.objectClass (H.eOneMixedObject i.1 i.2)

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge
