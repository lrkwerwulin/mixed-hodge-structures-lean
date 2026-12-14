import CodexAIGCProjectiveChainDualQuasiIso
import CodexAIGCNativeSplitChainDualExact
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
import Mathlib.CategoryTheory.Abelian.CommSq

/-! Mayer--Vietoris for actual simplicial subcomplexes. The union is the
actual lattice union, and its chain module in each degree is the free module
on its simplices. This supplies the projective quotient needed for the actual
dual short exact cochain sequence over a commutative ring. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial Classical

namespace CodexAIGC.MixedHodge.NativeSingularCochains
variable (R : Type) [CommRing R] {X : SSet.{0}}

def subcomplexChainDegreeRetraction {A B : X.Subcomplex} (h : A ≤ B) (n : ℕ) :
    (B.toSSet.chainComplex (ModuleCat.of R R)).X n ⟶
      (A.toSSet.chainComplex (ModuleCat.of R R)).X n :=
  (B.toSSet.isColimitChainComplexXCofan (ModuleCat.of R R) n).desc
    (Cofan.mk _ (fun σ => if hA : σ.val ∈ A.obj (op (SimplexCategory.mk n)) then
      A.toSSet.ιChainComplex (R := ModuleCat.of R R) ⟨σ.val, hA⟩ else 0))

theorem subcomplexChainDegreeRetraction_generator {A B : X.Subcomplex}
    (h : A ≤ B) (n : ℕ) (σ : B.toSSet.obj (op (SimplexCategory.mk n))) :
    B.toSSet.ιChainComplex (R := ModuleCat.of R R) σ ≫
      subcomplexChainDegreeRetraction R h n =
      if hA : σ.val ∈ A.obj (op (SimplexCategory.mk n)) then
        A.toSSet.ιChainComplex (R := ModuleCat.of R R) ⟨σ.val, hA⟩ else 0 :=
  (B.toSSet.isColimitChainComplexXCofan (ModuleCat.of R R) n).fac _ ⟨σ⟩

theorem subcomplexChainDegreeRetraction_leftInverse {A B : X.Subcomplex}
    (h : A ≤ B) (n : ℕ) :
    (SSet.chainComplexMap (SSet.Subcomplex.homOfLE h) (ModuleCat.of R R)).f n ≫
      subcomplexChainDegreeRetraction R h n = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, SSet.ι_chainComplexMap_f]
  rw [subcomplexChainDegreeRetraction_generator]
  change (if hA : σ.val ∈ A.obj (op (SimplexCategory.mk n)) then
    A.toSSet.ιChainComplex (R := ModuleCat.of R R) ⟨σ.val, hA⟩ else 0) =
      A.toSSet.ιChainComplex (R := ModuleCat.of R R) σ ≫ 𝟙 _
  simp only [dif_pos σ.property, Category.comp_id]
  apply congrArg (fun τ : A.toSSet.obj (op (SimplexCategory.mk n)) =>
    A.toSSet.ιChainComplex (R := ModuleCat.of R R) τ)
  exact Subtype.ext rfl

theorem subcomplexChainHom_mono {A B : X.Subcomplex} (h : A ≤ B) :
    Mono (SSet.chainComplexMap (SSet.Subcomplex.homOfLE h) (ModuleCat.of R R)) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  exact mono_of_mono_fac (subcomplexChainDegreeRetraction_leftInverse R h n)

theorem simplicialChains_preservesPushouts :
    PreservesColimitsOfShape WalkingSpan
      ((SSet.chainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  change PreservesColimitsOfShape WalkingSpan
    ((evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op (SimplexCategory.mk n)) ⋙
      sigmaConst.obj (ModuleCat.of R R))
  infer_instance

def subcomplexChainPushout (A B : X.Subcomplex) :
    IsPushout
      (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))
        (ModuleCat.of R R))
      (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B))
        (ModuleCat.of R R))
      (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B))
        (ModuleCat.of R R))
      (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B))
        (ModuleCat.of R R)) := by
  letI := simplicialChains_preservesPushouts R
  exact Functor.map_isPushout
    ((SSet.chainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R))
    (SSet.Subcomplex.BicartSq.isPushout (show SSet.Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B)
      from ⟨rfl, rfl⟩))

def subcomplexChainMV (A B : X.Subcomplex) :
    ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ) :=
  (subcomplexChainPushout R A B).shortComplex

theorem subcomplexChainMV_shortExact (A B : X.Subcomplex) :
    (subcomplexChainMV R A B).ShortExact := by
  letI := subcomplexChainHom_mono R (inf_le_left : A ⊓ B ≤ A)
  refine {
    exact := (subcomplexChainPushout R A B).exact_shortComplex
    mono_f := ?_
    epi_g := (subcomplexChainPushout R A B).epi_shortComplex_g }
  change Mono (biprod.lift
    (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))
      (ModuleCat.of R R))
    (-SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B))
      (ModuleCat.of R R)))
  exact mono_of_mono_fac (biprod.lift_fst _ _)

theorem subcomplexDualCochainMV_shortExact (A B : X.Subcomplex) :
    ((subcomplexChainMV R A B).op.map (dualChainFunctor R)).ShortExact := by
  letI (n : ℕ) : Projective ((subcomplexChainMV R A B).X₃.X n) :=
    simplicial_chain_degree_projective R (A ⊔ B).toSSet n
  exact dualChain_shortExact_of_degreewise_projective R _
    (subcomplexChainMV_shortExact R A B)

end CodexAIGC.MixedHodge.NativeSingularCochains

#print axioms CodexAIGC.MixedHodge.NativeSingularCochains.subcomplexChainHom_mono
#print axioms CodexAIGC.MixedHodge.NativeSingularCochains.simplicialChains_preservesPushouts
#print axioms CodexAIGC.MixedHodge.NativeSingularCochains.subcomplexChainMV_shortExact
#print axioms CodexAIGC.MixedHodge.NativeSingularCochains.subcomplexDualCochainMV_shortExact
