import CodexAIGCNativeChainDualCochains
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-! Native simplicial cochains are exactly scalar assignments to actual
simplices, by the genuine coproduct universal property. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits Opposite
namespace CodexAIGC.MixedHodge.NativeSingularCochains
variable {R : Type} [CommRing R] (S : SSet.{0}) (n : ℕ)

def simplexGenerator (σ : S.obj (op (SimplexCategory.mk n))) :
    (S.chainComplex (ModuleCat.of R R)).X n :=
  (S.ιChainComplex (R := ModuleCat.of R R) σ).hom 1

def assignmentCochain (u : S.obj (op (SimplexCategory.mk n)) → R) :
    Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X n) :=
  (Sigma.desc (fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton R R (u σ)))).hom

@[simp] lemma assignmentCochain_generator
    (u : S.obj (op (SimplexCategory.mk n)) → R)
    (σ : S.obj (op (SimplexCategory.mk n))) :
    assignmentCochain S n u (simplexGenerator S n σ) = u σ := by
  have h := Sigma.ι_desc
    (fun σ => ModuleCat.ofHom (LinearMap.toSpanSingleton R R (u σ))) σ
  have he := congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R R => f.hom 1) h
  simpa only [assignmentCochain,simplexGenerator,SSet.ιChainComplex,
    ModuleCat.hom_comp,LinearMap.comp_apply,ModuleCat.hom_ofHom,
    LinearMap.toSpanSingleton_apply,one_smul] using! he

lemma simplicialCochain_ext
    {φ ψ : Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X n)}
    (h : ∀ σ, φ (simplexGenerator S n σ) = ψ (simplexGenerator S n σ)) : φ = ψ := by
  have he : (ModuleCat.ofHom φ : (S.chainComplex (ModuleCat.of R R)).X n ⟶
      ModuleCat.of R R) = ModuleCat.ofHom ψ := by
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change φ ((S.ιChainComplex (R := ModuleCat.of R R) σ).hom r) =
      ψ ((S.ιChainComplex (R := ModuleCat.of R R) σ).hom r)
    have hr : (S.ιChainComplex (R := ModuleCat.of R R) σ).hom r =
        r • simplexGenerator S n σ := by
      change (S.ιChainComplex (R := ModuleCat.of R R) σ).hom r =
        r • (S.ιChainComplex (R := ModuleCat.of R R) σ).hom 1
      rw [← map_smul]
      simp only [smul_eq_mul,mul_one]
    rw [hr,map_smul,map_smul,h σ]
  exact congrArg ModuleCat.Hom.hom he

def assignmentCochainLinear :
    (S.obj (op (SimplexCategory.mk n)) → R) →ₗ[R]
      Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X n) where
  toFun := assignmentCochain S n
  map_add' u v := by
    apply simplicialCochain_ext S n
    intro σ
    simp only [assignmentCochain_generator,Pi.add_apply,LinearMap.add_apply]
  map_smul' c u := by
    apply simplicialCochain_ext S n
    intro σ
    simp only [assignmentCochain_generator,Pi.smul_apply,LinearMap.smul_apply,
      RingHom.id_apply]

def simplicialCochainAssignmentEquiv :
    Module.Dual R ((S.chainComplex (ModuleCat.of R R)).X n) ≃ₗ[R]
      (S.obj (op (SimplexCategory.mk n)) → R) where
  toFun φ σ := φ (simplexGenerator S n σ)
  invFun := assignmentCochain S n
  left_inv φ := by
    apply simplicialCochain_ext S n
    intro σ
    exact assignmentCochain_generator S n _ σ
  right_inv u := by
    funext σ
    exact assignmentCochain_generator S n u σ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end CodexAIGC.MixedHodge.NativeSingularCochains
