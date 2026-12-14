import CodexAIGCRestrictedPolarizations
import CodexAIGCPureAbelian
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! The actual full category of polarizable rational pure Hodge structures and its split monomorphisms. -/
noncomputable section
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory CategoryTheory.Limits

namespace RationalPolarization
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U] {k : ℤ}
  {H : PureHodgeStructure V k} {J : PureHodgeStructure U k}

/-- The actual orthogonal complement maps to the actual quotient by the image. -/
def orthogonalCokernelMap (P : RationalPolarization H) (f : PureHodgeMorphism J H) :
    PureHodgeMorphism (P.orthogonalStructure f.imageInclusion) f.cokernel :=
  f.cokernelProjection.comp (P.orthogonalMorphism f.imageInclusion).kernelInclusion

theorem orthogonalCokernelMap_bijective (P : RationalPolarization H) (f : PureHodgeMorphism J H) :
    Function.Bijective (P.orthogonalCokernelMap f).linear := by
  let K := LinearMap.ker (P.orthogonalMorphism f.imageInclusion).linear
  have h := P.orthogonal_isCompl f.imageInclusion (LinearMap.range f.linear).injective_subtype
  change IsCompl (LinearMap.range (LinearMap.range f.linear).subtype) K at h
  rw [Submodule.range_subtype] at h
  let e := (LinearMap.range f.linear).quotientEquivOfIsCompl K h
  have he : e.symm.toLinearMap=(P.orthogonalCokernelMap f).linear :=
    Submodule.toLinearMap_symm_quotientEquivOfIsCompl h
  rw [← he]
  exact e.symm.bijective

/-- A quotient of a polarizable rational pure structure inherits an actual full polarization. -/
def cokernelPolarization (P : RationalPolarization H) (f : PureHodgeMorphism J H) :
    RationalPolarization f.cokernel :=
  (P.orthogonalPolarization f.imageInclusion).restrict
    ((P.orthogonalCokernelMap f).inverse (P.orthogonalCokernelMap_bijective f))
    (LinearEquiv.ofBijective (P.orthogonalCokernelMap f).linear
      (P.orthogonalCokernelMap_bijective f)).symm.injective

end RationalPolarization
/-- A surjective rational map restricts to a bijection on a genuine complement of its kernel. -/
theorem restrict_ker_complement_bijective {A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] (f : A →ₗ[ℚ] B) (hf : Function.Surjective f)
    (K : Submodule ℚ A) (hK : IsCompl (LinearMap.ker f) K) :
    Function.Bijective (f.comp K.subtype) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hk : (x : A)-(y : A)∈LinearMap.ker f := by
      change f ((x : A)-(y : A))=0
      rw [map_sub]
      exact sub_eq_zero.mpr hxy
    exact Submodule.disjoint_def.mp hK.disjoint _ hk (K.sub_mem x.property y.property)
  · intro y
    obtain ⟨x,hx⟩ := hf y
    have htop : x∈LinearMap.ker f⊔K := by rw [hK.sup_eq_top];trivial
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp htop
    refine ⟨⟨b,hb⟩,?_⟩
    change f b=y
    have ha0 : f a=0 := ha
    rw [← hab,map_add,ha0,zero_add] at hx
    exact hx

namespace RationalPolarization
variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U] {k : ℤ}
  {H : PureHodgeStructure V k} {J : PureHodgeStructure U k}

/-- The actual orthogonal complement of a kernel maps to the actual target. -/
def kernelOrthogonalMap (P : RationalPolarization H) (f : PureHodgeMorphism H J) :
    PureHodgeMorphism (P.orthogonalStructure f.kernelInclusion) J :=
  f.comp (P.orthogonalMorphism f.kernelInclusion).kernelInclusion

theorem kernelOrthogonalMap_bijective (P : RationalPolarization H) (f : PureHodgeMorphism H J)
    (hf : Function.Surjective f.linear) : Function.Bijective (P.kernelOrthogonalMap f).linear := by
  let K := LinearMap.ker (P.orthogonalMorphism f.kernelInclusion).linear
  have h := P.orthogonal_isCompl f.kernelInclusion (LinearMap.ker f.linear).injective_subtype
  change IsCompl (LinearMap.range (LinearMap.ker f.linear).subtype) K at h
  rw [Submodule.range_subtype] at h
  exact restrict_ker_complement_bijective f.linear hf K h

/-- A concrete pure Hodge section of any actual surjective rational Hodge map. -/
def epiSection (P : RationalPolarization H) (f : PureHodgeMorphism H J)
    (hf : Function.Surjective f.linear) : PureHodgeMorphism J H :=
  (P.orthogonalMorphism f.kernelInclusion).kernelInclusion.comp
    ((P.kernelOrthogonalMap f).inverse (P.kernelOrthogonalMap_bijective f hf))

theorem comp_epiSection (P : RationalPolarization H) (f : PureHodgeMorphism H J)
    (hf : Function.Surjective f.linear) : f.comp (P.epiSection f hf)=PureHodgeMorphism.id J := by
  apply pureHodgeMorphism_ext
  apply LinearMap.ext
  intro x
  exact (LinearEquiv.ofBijective (P.kernelOrthogonalMap f).linear
    (P.kernelOrthogonalMap_bijective f hf)).apply_symm_apply x

end RationalPolarization
/-- Polarizability is existence of an actual rational polarization, with every field proved. -/
def isPolarizablePureObject (k : ℤ) : ObjectProperty (PureHodgeCat.{u} k) :=
  fun X => Nonempty (RationalPolarization X.hodge)

/-- The full subcategory retains all pure Hodge morphisms; they need not preserve a chosen form. -/
abbrev PolarizablePureHodgeCat (k : ℤ) := (isPolarizablePureObject.{u} k).FullSubcategory

namespace PolarizablePureHodgeCat
variable {k : ℤ}

/-- The fully faithful inclusion into the actual rational pure Hodge category. -/
def forget : PolarizablePureHodgeCat.{u} k ⥤ PureHodgeCat.{u} k :=
  (isPolarizablePureObject k).ι

/-- A polarization may be chosen for constructing splittings, without changing the morphisms. -/
def polarization (X : PolarizablePureHodgeCat.{u} k) : RationalPolarization X.obj.hodge :=
  Classical.choice X.property

/-- The actual rational kernel remains polarizable by restriction of the source polarization. -/
def kernelObject {X Y : PolarizablePureHodgeCat.{u} k} (f : X ⟶ Y) : PolarizablePureHodgeCat.{u} k where
  obj := PureHodgeCat.kernelObject f.hom
  property := ⟨X.polarization.restrict f.hom.kernelInclusion
    (LinearMap.ker f.hom.linear).injective_subtype⟩

def kernelArrow {X Y : PolarizablePureHodgeCat.{u} k} (f : X ⟶ Y) : kernelObject f ⟶ X :=
  ObjectProperty.homMk (PureHodgeCat.kernelArrow f.hom)

theorem kernelArrow_condition {X Y : PolarizablePureHodgeCat.{u} k} (f : X ⟶ Y) :
    kernelArrow f ≫ f=0 := by
  apply ObjectProperty.hom_ext
  exact PureHodgeCat.kernelArrow_condition f.hom

/-- Categorical monomorphisms are genuinely injective rational linear maps in this full category. -/
theorem linear_injective_of_mono {X Y : PolarizablePureHodgeCat.{u} k} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.hom.linear := by
  have hk : kernelArrow f=0 := by
    apply (cancel_mono f).mp
    rw [kernelArrow_condition,zero_comp]
  have hkl : (PureHodgeCat.kernelArrow f.hom).linear=0 :=
    congrArg (fun g => g.hom.linear) hk
  intro a b hab
  have hsub : a-b∈LinearMap.ker f.hom.linear := by
    change f.hom.linear (a-b)=0
    rw [map_sub,hab,sub_self]
  have heq : a-b=0 := congrArg
    (fun t : (LinearMap.ker f.hom.linear) →ₗ[ℚ] X.obj.carrier => t ⟨a-b,hsub⟩) hkl
  exact sub_eq_zero.mp heq

/-- A concrete Hodge retraction for every actual injective morphism. -/
def retraction {X Y : PolarizablePureHodgeCat.{u} k} (f : X ⟶ Y)
    (hi : Function.Injective f.hom.linear) : Y ⟶ X :=
  ObjectProperty.homMk (Y.polarization.retraction f.hom hi)

theorem retraction_comp {X Y : PolarizablePureHodgeCat.{u} k} (f : X ⟶ Y)
    (hi : Function.Injective f.hom.linear) : f ≫ retraction f hi=𝟙 X := by
  apply ObjectProperty.hom_ext
  exact Y.polarization.retraction_comp f.hom hi

/-- The rational semisimplicity splitting: every actual categorical mono admits a Hodge retraction. -/
def splitMono {X Y : PolarizablePureHodgeCat.{u} k} (f : X ⟶ Y) [Mono f] : SplitMono f where
  retraction := retraction f (linear_injective_of_mono f)
  id := retraction_comp f (linear_injective_of_mono f)

instance {X Y : PolarizablePureHodgeCat.{u} k} (f : X ⟶ Y) [Mono f] : IsSplitMono f where
  exists_splitMono := ⟨splitMono f⟩

/-- The actual cokernel is polarizable, using the polarization transported from its orthogonal representative. -/
def cokernelObject {X Y : PolarizablePureHodgeCat.{u} k} (f : X ⟶ Y) : PolarizablePureHodgeCat.{u} k where
  obj := PureHodgeCat.cokernelObject f.hom
  property := ⟨Y.polarization.cokernelPolarization f.hom⟩

def cokernelArrow {X Y : PolarizablePureHodgeCat.{u} k} (f : X ⟶ Y) : Y ⟶ cokernelObject f :=
  ObjectProperty.homMk (PureHodgeCat.cokernelArrow f.hom)

theorem cokernelArrow_condition {X Y : PolarizablePureHodgeCat.{u} k} (f : X ⟶ Y) :
    f ≫ cokernelArrow f=0 := by
  apply ObjectProperty.hom_ext
  exact PureHodgeCat.cokernelArrow_condition f.hom

/-- Categorical epis in the polarizable full subcategory are genuinely surjective rational maps. -/
theorem linear_surjective_of_epi {X Y : PolarizablePureHodgeCat.{u} k} (f : X ⟶ Y) [Epi f] :
    Function.Surjective f.hom.linear := by
  have hc : cokernelArrow f=0 := by
    apply (cancel_epi f).mp
    rw [cokernelArrow_condition,comp_zero]
  have hcl : (PureHodgeCat.cokernelArrow f.hom).linear=0 :=
    congrArg (fun g => g.hom.linear) hc
  intro y
  have hq : (LinearMap.range f.hom.linear).mkQ y=0 := congrArg
    (fun t : Y.obj.carrier →ₗ[ℚ] (Y.obj.carrier ⧸ LinearMap.range f.hom.linear) => t y) hcl
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.range f.hom.linear)).mp hq
/-- Concrete Hodge section of an actual surjective morphism in the polarizable full category. -/
def epiSection {X Y : PolarizablePureHodgeCat.{u} k} (f : X ⟶ Y)
    (hf : Function.Surjective f.hom.linear) : Y ⟶ X :=
  ObjectProperty.homMk (X.polarization.epiSection f.hom hf)

theorem epiSection_comp {X Y : PolarizablePureHodgeCat.{u} k} (f : X ⟶ Y)
    (hf : Function.Surjective f.hom.linear) : epiSection f hf ≫ f=𝟙 Y := by
  apply ObjectProperty.hom_ext
  exact X.polarization.comp_epiSection f.hom hf

/-- Every actual categorical epi in the rational polarizable category has a Hodge section. -/
def splitEpi {X Y : PolarizablePureHodgeCat.{u} k} (f : X ⟶ Y) [Epi f] : SplitEpi f where
  section_ := epiSection f (linear_surjective_of_epi f)
  id := epiSection_comp f (linear_surjective_of_epi f)

instance {X Y : PolarizablePureHodgeCat.{u} k} (f : X ⟶ Y) [Epi f] : IsSplitEpi f where
  exists_splitEpi := ⟨splitEpi f⟩
end PolarizablePureHodgeCat
end CodexAIGC.MixedHodge