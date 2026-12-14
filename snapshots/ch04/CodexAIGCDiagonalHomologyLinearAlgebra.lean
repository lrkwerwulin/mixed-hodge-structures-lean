import CodexAIGCHomologyCycleClassNormalization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits

namespace CodexAIGC.DiagonalHomologyLinearAlgebra

section Cycles

variable {R : Type} [CommRing R]

def mapCycleLinear {S T : ShortComplex (ModuleCat R)} (φ : S ⟶ T) :
    S.g.hom.ker →ₗ[R] T.g.hom.ker where
  toFun := HomologyCycleClassNormalization.mapCycle φ
  map_add' a b := by
    apply Subtype.ext
    exact map_add φ.τ₂.hom a.val b.val
  map_smul' r a := by
    apply Subtype.ext
    exact map_smul φ.τ₂.hom r a.val

def cyclesEquiv {S T : ShortComplex (ModuleCat R)} (e : S ≅ T) :
    S.g.hom.ker ≃ₗ[R] T.g.hom.ker where
  toLinearMap := mapCycleLinear e.hom
  invFun := mapCycleLinear e.inv
  left_inv a := by
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (congrArg (fun f => f.τ₂) e.hom_inv_id) a.val
  right_inv a := by
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (congrArg (fun f => f.τ₂) e.inv_hom_id) a.val

/-- The actual cycle-class map as a linear morphism. -/
def cycleLinear (S : ShortComplex (ModuleCat R)) :
    ModuleCat.of R S.g.hom.ker ⟶ S.homology :=
  S.moduleCatCyclesIso.inv ≫ S.homologyπ

theorem cycleLinear_apply (S : ShortComplex (ModuleCat R)) (z : S.g.hom.ker) :
    cycleLinear S z = HomologyCycleClassNormalization.cycleClass S z := rfl

theorem cycleLinear_naturality {S T : ShortComplex (ModuleCat R)} (φ : S ⟶ T) :
    (cycleLinear T).hom.comp (mapCycleLinear φ) =
      (ShortComplex.homologyMap φ).hom.comp (cycleLinear S).hom := by
  apply LinearMap.ext
  intro z
  exact (HomologyCycleClassNormalization.cycleClass_naturality φ z).symm

/-- With zero incoming differential, the actual cycle-class map is an
isomorphism, so a homology relation is already a relation of cycles. -/
theorem cycleLinear_bijective (S : ShortComplex (ModuleCat R)) (hf : S.f = 0) :
    Function.Bijective (cycleLinear S) := by
  letI : IsIso S.homologyπ := S.isIso_homologyπ hf
  let e := S.moduleCatCyclesIso.symm ≪≫ asIso S.homologyπ
  exact e.toLinearEquiv.bijective

theorem cycleLinear_eq_zero_iff (S : ShortComplex (ModuleCat R)) (hf : S.f = 0)
    (z : S.g.hom.ker) : cycleLinear S z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    apply (cycleLinear_bijective S hf).injective
    exact hz.trans (map_zero (cycleLinear S).hom).symm
  · intro hz
    rw [hz]
    exact (cycleLinear S).hom.map_zero

end Cycles

section FiniteSource

variable {K A V W : Type} [Field K]
  [AddCommGroup A] [Module K A] [Module.Finite K A]
  [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommGroup W] [Module K W]

/-- A verified coefficient basis in the actual image and the actual source
dimension prove bijectivity of the same linear map. No finite-dimensionality
assumption is made on the target. -/
theorem bijective_of_finite_source (f : V →ₗ[K] W) (g : A →ₗ[K] V)
    (hdim : Module.finrank K A = Module.finrank K V)
    (hcomp : Function.Bijective (f.comp g)) : Function.Bijective f := by
  have hg_inj : Function.Injective g := fun x y hxy =>
    hcomp.injective (congrArg f hxy)
  have hg_surj : Function.Surjective g :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hg_inj
  constructor
  · intro x y hxy
    obtain ⟨a,rfl⟩ := hg_surj x
    obtain ⟨b,rfl⟩ := hg_surj y
    exact congrArg g (hcomp.injective hxy)
  · intro w
    obtain ⟨a,ha⟩ := hcomp.surjective w
    exact ⟨g a,ha⟩

end FiniteSource

end CodexAIGC.DiagonalHomologyLinearAlgebra

#print axioms CodexAIGC.DiagonalHomologyLinearAlgebra.cycleLinear_bijective
#print axioms CodexAIGC.DiagonalHomologyLinearAlgebra.cycleLinear_eq_zero_iff
#print axioms CodexAIGC.DiagonalHomologyLinearAlgebra.bijective_of_finite_source
#print axioms CodexAIGC.DiagonalHomologyLinearAlgebra.cyclesEquiv
#print axioms CodexAIGC.DiagonalHomologyLinearAlgebra.cycleLinear_naturality
