import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.LinearAlgebra.Span.Basic

/-! Actual native simplicial free chain terms are spanned by the values
at one of their canonical coproduct inclusions. Generation is proved by
the coproduct universal property, without a spanning hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Simplicial
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.NativeSimplicialChainGenerators
variable (X : SSet.{0}) (R : Type) [CommRing R] (n : ℕ)

def generators : Set ((X.chainComplex (ModuleCat.of R R)).X n) :=
  Set.range (fun σ : X _⦋n⦌ =>
    (X.ιChainComplex (R := ModuleCat.of R R) σ) (1 : R))

def generatorSpan : Submodule R ((X.chainComplex (ModuleCat.of R R)).X n) :=
  Submodule.span R (generators X R n)

def generatorLift (σ : X _⦋n⦌) :
    ModuleCat.of R R ⟶ ModuleCat.of R (generatorSpan X R n) :=
  ModuleCat.ofHom
    { toFun := fun r => ⟨(X.ιChainComplex (R := ModuleCat.of R R) σ) r, by
        have h : (X.ιChainComplex (R := ModuleCat.of R R) σ) (1 : R) ∈
            generatorSpan X R n := Submodule.subset_span ⟨σ,rfl⟩
        have he : (X.ιChainComplex (R := ModuleCat.of R R) σ) r =
            r • (X.ιChainComplex (R := ModuleCat.of R R) σ) (1 : R) := by
          simpa only [smul_eq_mul, mul_one] using
            (X.ιChainComplex (R := ModuleCat.of R R) σ).hom.map_smul r (1 : R)
        rw [he]
        exact (generatorSpan X R n).smul_mem r h⟩
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      map_smul' := fun a b => Subtype.ext (map_smul _ a b) }

def spanRetraction : (X.chainComplex (ModuleCat.of R R)).X n ⟶
    ModuleCat.of R (generatorSpan X R n) :=
  (X.isColimitChainComplexXCofan (ModuleCat.of R R) n).desc
    (Cofan.mk _ (generatorLift X R n))

lemma spanRetraction_subtype :
    spanRetraction X R n ≫ ModuleCat.ofHom (generatorSpan X R n).subtype = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro σ
  have hf := (X.isColimitChainComplexXCofan (ModuleCat.of R R) n).fac
    (Cofan.mk _ (generatorLift X R n)) ⟨σ⟩
  have hc := congrArg (fun f => f ≫ ModuleCat.ofHom (generatorSpan X R n).subtype) hf
  have hl : generatorLift X R n σ ≫ ModuleCat.ofHom (generatorSpan X R n).subtype =
      X.ιChainComplex (R := ModuleCat.of R R) σ := by
    ext
    rfl
  simpa only [SSet.chainComplexXCofan, Cofan.mk_ι_app, hl, Category.comp_id,
    Category.assoc, spanRetraction] using hc

lemma generators_span_top : Submodule.span R (generators X R n) = ⊤ := by
  apply top_unique
  intro x hx
  have h := ConcreteCategory.congr_hom (spanRetraction_subtype X R n) x
  have hm := (spanRetraction X R n x).property
  change ((generatorSpan X R n).subtype (spanRetraction X R n x)) = x at h
  exact h ▸ hm

end CodexAIGC.MixedHodge.NativeSimplicialChainGenerators

