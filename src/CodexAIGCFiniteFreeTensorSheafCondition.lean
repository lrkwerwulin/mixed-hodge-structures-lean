import CodexAIGCFiniteFreeTensorBiproduct
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Algebra.BigOperators.Pi

/-! Actual: Finite powers are genuinely self-adjoint, so
finite-free tensoring preserves the sheaf condition. Consequently the
actual sheafification unit is an isomorphism, with no such output assumed. -/
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.FiniteFreeTensorRepresentation
open CategoryTheory CategoryTheory.Limits
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]
local instance : DecidableEq ι := Classical.decEq ι

def powerHomForward (M N : ModuleCat R)
    (g : (powerFunctor (R := R) (ι := ι)).obj M ⟶ N) :
    M ⟶ (powerFunctor (R := R) (ι := ι)).obj N :=
  ModuleCat.ofHom
    { toFun m := fun i => g (Pi.single i m)
      map_add' x y := by ext i; simp [Pi.single_add]
      map_smul' r x := by ext i; simp [Pi.single_smul] }

def powerHomBackward (M N : ModuleCat R)
    (g : M ⟶ (powerFunctor (R := R) (ι := ι)).obj N) :
    (powerFunctor (R := R) (ι := ι)).obj M ⟶ N :=
  ModuleCat.ofHom
    { toFun x := ∑ i, g (x i) i
      map_add' x y := by
        change (∑ i, g (x i + y i) i) = _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        exact congrArg (fun z : ι → N => z i) (map_add g.hom (x i) (y i))
      map_smul' r x := by
        change (∑ i, g (r • x i) i) = _
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        exact congrArg (fun z : ι → N => z i) (map_smul g.hom r (x i)) }

def powerHomEquiv (M N : ModuleCat R) :
    ((powerFunctor (R := R) (ι := ι)).obj M ⟶ N) ≃
      (M ⟶ (powerFunctor (R := R) (ι := ι)).obj N) where
  toFun := powerHomForward M N
  invFun := powerHomBackward M N
  left_inv g := by
    ext x
    change (∑ i, g (Pi.single i (x i))) = g x
    rw [← map_sum]
    congr 1
    change (∑ i, Pi.single i (x i) : ι → M) = x
    ext i
    simp [Pi.single_apply]
  right_inv g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply funext
    intro i
    change (∑ j, g ((Pi.single (M := fun _ : ι => M) i x) j) j) = g x i
    have hz (j : ι) : g (0 : M) j = 0 :=
      congrArg (fun z : ι → N => z j) (map_zero g.hom)
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      rw [Pi.single_eq_of_ne hji, hz]
    · simp

def powerAdjunction : powerFunctor (R := R) (ι := ι) ⊣
    powerFunctor (R := R) (ι := ι) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := powerHomEquiv
      homEquiv_naturality_left_symm := by
        intro M' M N f g
        ext x
        rfl
      homEquiv_naturality_right := by
        intro M N N' f g
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply funext
        intro i
        rfl }

instance powerFunctor_isRightAdjoint :
    (powerFunctor (R := R) (ι := ι)).IsRightAdjoint := powerAdjunction.isRightAdjoint

variable {S : Type} [AddCommGroup S] [Module R S] (b : Module.Basis ι R S)

include b
universe w w'
theorem tensorFunctor_preservesLimits :
    PreservesLimitsOfSize.{w, w'} (tensorFunctor (R := R) (S := S)) :=
  preservesLimits_of_natIso (tensorPowerNatIso b).symm

variable {C : Type} [Category C] (J : GrothendieckTopology C)

lemma tensorPresheaf_isSheaf (P : Cᵒᵖ ⥤ ModuleCat R)
    (hP : Presheaf.IsSheaf J P) :
    Presheaf.IsSheaf J (P ⋙ tensorFunctor (R := R) (S := S)) := by
  letI := tensorFunctor_preservesLimits b
  exact Presheaf.isSheaf_comp_of_isSheaf J P _ hP

lemma tensorPresheaf_toSheafify_isIso [HasWeakSheafify J (ModuleCat R)]
    (P : Cᵒᵖ ⥤ ModuleCat R) (hP : Presheaf.IsSheaf J P) :
    IsIso (toSheafify J (P ⋙ tensorFunctor (R := R) (S := S))) :=
  isIso_toSheafify J (tensorPresheaf_isSheaf b J P hP)

end CodexAIGC.MixedHodge.FiniteFreeTensorRepresentation






