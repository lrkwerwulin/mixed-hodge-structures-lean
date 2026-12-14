import CodexAIGCSmallContinuousSingularChains
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.CategoryTheory.Subfunctor.Image

/-! Actual singular simplices landing in an open subspace, their native
simplicial subcomplex, and the union for a binary open cover. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace CodexAIGC.MixedHodge.ContinuousSingular
variable {M : Type} [TopologicalSpace M]

def openSubtypeInclusion (U : Opens M) : TopCat.of U ⟶ TopCat.of M :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

instance openSubtypeInclusion_mono (U : Opens M) : Mono (openSubtypeInclusion U) :=
  ConcreteCategory.mono_of_injective _ Subtype.val_injective

def openSingularSubcomplex (U : Opens M) :
    (TopCat.toSSet.obj (TopCat.of M)).Subcomplex :=
  Subfunctor.range (TopCat.toSSet.map (openSubtypeInclusion U))

def openSingularSubcomplexIso (U : Opens M) :
    TopCat.toSSet.obj (TopCat.of U) ≅ (openSingularSubcomplex U).toSSet :=
  asIso (Subfunctor.toRange (TopCat.toSSet.map (openSubtypeInclusion U)))

theorem mem_openSingularSubcomplex_iff (U : Opens M) (a : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj a) :
    σ ∈ (openSingularSubcomplex U).obj a ↔
      ∀ x, (TopCat.toSSetObjEquiv (TopCat.of M) a σ) x ∈ U := by
  constructor
  · rintro ⟨τ, rfl⟩ x
    exact (TopCat.toSSetObjEquiv (TopCat.of U) a τ x).property
  · intro hσ
    let τ : C(stdSimplex ℝ (Fin (a.unop.len + 1)), U) :=
      ⟨fun x => ⟨(TopCat.toSSetObjEquiv (TopCat.of M) a σ) x, hσ x⟩,
        (TopCat.toSSetObjEquiv (TopCat.of M) a σ).continuous.subtype_mk hσ⟩
    refine ⟨(TopCat.toSSetObjEquiv (TopCat.of U) a).symm τ, ?_⟩
    apply (TopCat.toSSetObjEquiv (TopCat.of M) a).injective
    ext x
    change ((TopCat.toSSetObjEquiv (TopCat.of U) a)
      ((TopCat.toSSetObjEquiv (TopCat.of U) a).symm τ) x).val = _
    rw [Equiv.apply_symm_apply]
    rfl

theorem openSingularSubcomplex_inf (U V : Opens M) :
    openSingularSubcomplex (U ⊓ V) = openSingularSubcomplex U ⊓ openSingularSubcomplex V := by
  ext a σ
  change (σ ∈ (openSingularSubcomplex (U ⊓ V)).obj a) ↔
    (σ ∈ (openSingularSubcomplex U).obj a ∧ σ ∈ (openSingularSubcomplex V).obj a)
  rw [mem_openSingularSubcomplex_iff, mem_openSingularSubcomplex_iff,
    mem_openSingularSubcomplex_iff]
  exact forall_and

def coverSmallSingularSubcomplex {J : Type} (U : J → Opens M) :
    (TopCat.toSSet.obj (TopCat.of M)).Subcomplex where
  obj a := {σ | IsCoverSmall U a σ}
  map f _ hσ := isCoverSmall_map U f hσ

def coverSmallSingularSubcomplexIso {J : Type} (U : J → Opens M) :
    smallContinuousSingularSet U ≅ (coverSmallSingularSubcomplex U).toSSet :=
  Iso.refl _

def binaryOpenFamily (U V : Opens M) : Bool → Opens M := fun b => if b then U else V

theorem binaryCoverSmall_eq_sup (U V : Opens M) :
    coverSmallSingularSubcomplex (binaryOpenFamily U V) =
      openSingularSubcomplex U ⊔ openSingularSubcomplex V := by
  ext a σ
  change IsCoverSmall (binaryOpenFamily U V) a σ ↔
    (σ ∈ (openSingularSubcomplex U).obj a ∨ σ ∈ (openSingularSubcomplex V).obj a)
  rw [mem_openSingularSubcomplex_iff, mem_openSingularSubcomplex_iff]
  constructor
  · rintro ⟨b, hb⟩
    cases b with
    | false => exact Or.inr hb
    | true => exact Or.inl hb
  · rintro (hU | hV)
    · exact ⟨true, hU⟩
    · exact ⟨false, hV⟩

def binaryCoverSmallSingularIso (U V : Opens M) :
    smallContinuousSingularSet (binaryOpenFamily U V) ≅
      (openSingularSubcomplex U ⊔ openSingularSubcomplex V).toSSet :=
  coverSmallSingularSubcomplexIso _ ≪≫
    SSet.Subcomplex.eqToIso (binaryCoverSmall_eq_sup U V)

theorem binaryCoverSmallSingularIso_hom_inclusion (U V : Opens M) :
    (binaryCoverSmallSingularIso U V).hom ≫
      (openSingularSubcomplex U ⊔ openSingularSubcomplex V).ι =
      smallContinuousSingularInclusion (binaryOpenFamily U V) := rfl

end CodexAIGC.MixedHodge.ContinuousSingular

#print axioms CodexAIGC.MixedHodge.ContinuousSingular.openSingularSubcomplexIso
#print axioms CodexAIGC.MixedHodge.ContinuousSingular.mem_openSingularSubcomplex_iff
#print axioms CodexAIGC.MixedHodge.ContinuousSingular.openSingularSubcomplex_inf
#print axioms CodexAIGC.MixedHodge.ContinuousSingular.binaryCoverSmall_eq_sup
#print axioms CodexAIGC.MixedHodge.ContinuousSingular.binaryCoverSmallSingularIso_hom_inclusion
