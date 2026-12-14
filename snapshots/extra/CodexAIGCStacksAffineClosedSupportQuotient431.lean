import CodexAIGCStacksModuleSupport431
import CodexAIGCStacksAffineTildePushforward
import CodexAIGCStacksTildeStalkSupport0815
import Mathlib.Algebra.Module.Torsion.Basic
import CodexAIGCStacksFinitePresentationIdealSheaf
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
A finitely generated ideal contained in the annihilator carries the same
module over its actual quotient. This generalizes the old annihilator-only
construction without assuming the original ring is Noetherian.
-/

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CommRingCat
open AlgebraicGeometry.Scheme.Modules hiding pullback
universe u

namespace CodexAIGC.Stacks.AffineModules

/-- A finite module has a finite family of generators for its associated sheaf. -/
theorem isFiniteType_tilde_of_finite {A : CommRingCat.{u}} (M : ModuleCat.{u} A)
    [Module.Finite A M] : (tilde M).IsFiniteType := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := M)
  let P := presentationTilde M (s : Set M) hs _ (Submodule.span_eq _)
  let G := P.generators
  letI : G.IsFiniteType := ⟨inferInstanceAs (Finite (↥s))⟩
  refine ⟨⟨G.localGeneratorsData, ?_⟩⟩
  constructor
  intro U
  change (G.map (SheafOfModules.pushforward (𝟙 ((Spec A).ringCatSheaf.over U)))
    (Iso.refl _)).IsFiniteType
  infer_instance

/-- The same actual module, with scalars descended along an annihilating ideal. -/
def annihilatingQuotientModule {A : CommRingCat.{u}} (M : ModuleCat.{u} A)
    (J : Ideal A) (hJ : J ≤ Module.annihilator A M) : ModuleCat.{u} (of (A ⧸ J)) :=
  let h : Module.IsTorsionBySet A M J := fun {x} {a} =>
    Module.mem_annihilator.mp (hJ a.property) x
  letI : Module (A ⧸ J) M := h.module
  ModuleCat.of (of (A ⧸ J)) M

theorem finite_annihilatingQuotientModule {A : CommRingCat.{u}} (M : ModuleCat.{u} A)
    [Module.Finite A M] (J : Ideal A) (hJ : J ≤ Module.annihilator A M) :
    Module.Finite (A ⧸ J) (annihilatingQuotientModule M J hJ) := by
  let h : Module.IsTorsionBySet A M J := fun {x} {a} =>
    Module.mem_annihilator.mp (hJ a.property) x
  letI : Module (A ⧸ J) M := h.module
  letI : IsScalarTower A (A ⧸ J) M := h.isScalarTower
  exact Module.Finite.of_restrictScalars_finite A (A ⧸ J) M

/-- The actual spectrum of the quotient, mapped into the original spectrum. -/
abbrev quotientImmersion {A : CommRingCat.{u}} (J : Ideal A) :
    Spec (of (A ⧸ J)) ⟶ Spec A :=
  Spec.map (ofHom (Ideal.Quotient.mk J))

theorem finitePresentation_quotientImmersion {A : CommRingCat.{u}} (J : Ideal A)
    (hJ : J.FG) : FinitePresentation (quotientImmersion J) := by
  have hf : (Ideal.Quotient.mk J).FinitePresentation :=
    RingHom.FinitePresentation.of_surjective _ Ideal.Quotient.mk_surjective (by
      rw [Ideal.mk_ker]
      exact hJ)
  refine ⟨?_, inferInstance, inferInstance⟩
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr hf

def pushforward_annihilatingQuotientTildeIso {A : CommRingCat.{u}} (M : ModuleCat.{u} A)
    (J : Ideal A) (hJ : J ≤ Module.annihilator A M) :
    (Scheme.Modules.pushforward (quotientImmersion J)).obj
      (tilde (annihilatingQuotientModule M J hJ)) ≅ tilde M := by
  let B := of (A ⧸ J)
  let φ : A ⟶ B := ofHom (Ideal.Quotient.mk J)
  let N := annihilatingQuotientModule M J hJ
  let E : (ModuleCat.restrictScalars φ.hom).obj N ≃ₗ[A] M :=
    { toEquiv := Equiv.refl (M : Type u)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (pushforwardTildeIso A B φ).app N ≪≫ (tilde.functor A).mapIso E.toModuleIso

theorem mem_range_quotientImmersion_iff {A : CommRingCat.{u}} (J : Ideal A)
    (q : Spec A) : q ∈ Set.range (quotientImmersion J) ↔ J ≤ q.asIdeal := by
  change q ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk J)) ↔ _
  rw [PrimeSpectrum.range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  exact PrimeSpectrum.mem_zeroLocus _ _

theorem mem_tilde_support_iff_annihilator_le {A : CommRingCat.{u}} (M : ModuleCat.{u} A)
    [Module.Finite A M] (q : Spec A) :
    q ∈ SheafOfModules.supp (tilde M) ↔ Module.annihilator A M ≤ q.asIdeal := by
  rw [SheafOfModules.mem_supp_iff_nontrivial_stalk,
    nontrivial_tildeStalk_iff_mem_support M q]
  exact Module.mem_support_iff_of_finite

end CodexAIGC.Stacks.AffineModules

#print axioms CodexAIGC.Stacks.AffineModules.isFiniteType_tilde_of_finite
#print axioms CodexAIGC.Stacks.AffineModules.annihilatingQuotientModule
#print axioms CodexAIGC.Stacks.AffineModules.finite_annihilatingQuotientModule
#print axioms CodexAIGC.Stacks.AffineModules.quotientImmersion
#print axioms CodexAIGC.Stacks.AffineModules.finitePresentation_quotientImmersion
#print axioms CodexAIGC.Stacks.AffineModules.pushforward_annihilatingQuotientTildeIso
#print axioms CodexAIGC.Stacks.AffineModules.mem_range_quotientImmersion_iff
#print axioms CodexAIGC.Stacks.AffineModules.mem_tilde_support_iff_annihilator_le
