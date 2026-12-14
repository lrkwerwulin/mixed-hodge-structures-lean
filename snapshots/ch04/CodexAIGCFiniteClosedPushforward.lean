import CodexAIGCModuleSheafProductDecomposition
import CodexAIGCModuleSheafOpenPieces
import CodexAIGCFiniteProductEpi
import Mathlib.CategoryTheory.Abelian.Exact

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
universe u
namespace CodexAIGC.FiniteClosedPushforward
open ModuleSheafOpenPieces
variable (R : Type u) [Ring R] {X Y : TopCat.{u}} (f : X ⟶ Y)
variable {ι : Type} [Finite ι] (U : ι → Opens X)

def comparison (A : TopCat.Sheaf (ModuleCat.{u} R) X) :
    (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).obj A ⟶
      ∏ᶜ (fun i => (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).obj ((piece R (U i)).obj A)) :=
  Pi.lift (fun i => (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map ((toPiece R (U i)).app A))

theorem comparison_iso
    (hdisj : ∀ i j,i ≠ j → Disjoint (U i) (U j)) (hcov : (⨆ i,U i)=⊤)
    (A : TopCat.Sheaf (ModuleCat.{u} R) X) : IsIso (comparison R f U A) := by
  have h : IsIso (Pi.lift (fun i => (toPiece R (U i)).app A)) :=
    ModuleSheafProductDecomposition.clopen_iso R A U hdisj hcov
      (fun i => (piece R (U i)).obj A) (fun i => (toPiece R (U i)).app A)
      (fun i => piece_restrict_bijective R (U i) A)
      (fun i => toPiece_bijective R (U i) A)
  exact @FiniteProductEpi.isIso_lift_map
    (TopCat.Sheaf (ModuleCat.{u} R) X) _ (TopCat.Sheaf (ModuleCat.{u} R) Y) _
    (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f) ι
    A (fun i => (piece R (U i)).obj A) (fun i => (toPiece R (U i)).app A) _ _ _ h

theorem piece_preservesEpi (V : Opens X)
    (hf : IsClosedEmbedding (inclusion V ≫ f).hom) :
    (piece R V ⋙ TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).PreservesEpimorphisms := by
  haveI : PreservesFiniteColimits (restriction R V) := (restriction_preservesFinite R V).2
  haveI : PreservesFiniteColimits
      (TopCat.Sheaf.pushforward (ModuleCat.{u} R) (inclusion V ≫ f)) :=
    (Stacks.ClosedModuleExact.preservesFinite R (inclusion V ≫ f) hf).2
  haveI : PreservesFiniteColimits
      (restriction R V ⋙ TopCat.Sheaf.pushforward (ModuleCat.{u} R) (inclusion V ≫ f)) :=
    comp_preservesFiniteColimits _ _
  exact inferInstanceAs ((restriction R V ⋙
    TopCat.Sheaf.pushforward (ModuleCat.{u} R) (inclusion V ≫ f)).PreservesEpimorphisms)

theorem comparison_naturality {A B : TopCat.Sheaf (ModuleCat.{u} R) X} (a : A ⟶ B) :
    (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map a ≫ comparison R f U B =
      comparison R f U A ≫ CategoryTheory.Limits.Pi.map (fun i =>
        (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map ((piece R (U i)).map a)) := by
  apply Pi.hom_ext
  intro i
  dsimp only [comparison]
  rw [Category.assoc,Pi.lift_π,Category.assoc,Pi.map_π,← Category.assoc,Pi.lift_π,
    ← Functor.map_comp,← Functor.map_comp]
  exact congrArg (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map ((toPiece R (U i)).naturality a)

theorem preservesEpi
    (hdisj : ∀ i j,i ≠ j → Disjoint (U i) (U j)) (hcov : (⨆ i,U i)=⊤)
    (hf : ∀ i,IsClosedEmbedding (inclusion (U i) ≫ f).hom) :
    (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).PreservesEpimorphisms where
  preserves {A B} a _ := by
    haveI : IsIso (comparison R f U A) := comparison_iso R f U hdisj hcov A
    haveI : IsIso (comparison R f U B) := comparison_iso R f U hdisj hcov B
    haveI (i : ι) : (piece R (U i) ⋙
        TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).PreservesEpimorphisms :=
      piece_preservesEpi R f (U i) (hf i)
    haveI (i : ι) : Epi ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map
        ((piece R (U i)).map a)) :=
      inferInstanceAs (Epi ((piece R (U i) ⋙ TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map a))
    haveI : Epi (CategoryTheory.Limits.Pi.map (fun i =>
        (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map ((piece R (U i)).map a))) :=
      FiniteProductEpi.map_epi _ _ _
    haveI : Epi ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map a ≫ comparison R f U B) := by
      rw [comparison_naturality]
      infer_instance
    exact (epi_comp_iff_of_isIso ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).map a)
      (comparison R f U B)).mp inferInstance

theorem preservesHomology
    (hdisj : ∀ i j,i ≠ j → Disjoint (U i) (U j)) (hcov : (⨆ i,U i)=⊤)
    (hf : ∀ i,IsClosedEmbedding (inclusion (U i) ≫ f).hom) :
    (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).PreservesHomology := by
  haveI := preservesEpi R f U hdisj hcov hf
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

end CodexAIGC.FiniteClosedPushforward
