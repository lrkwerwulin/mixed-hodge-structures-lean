import CodexAIGCStacksAffineClosedSupportQuotient431
import CodexAIGCStacksSpecFiniteGlobalModule
import CodexAIGCStacksModuleFinityOpenRestriction
import CodexAIGCStacksAffineBaseChangeUnit431
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.Order.CompactlyGenerated.Basic

/-!
Actual057Q for the original affine schemes and original sheaf of modules.
The finitely generated ideal is chosen in the Noetherian fibre algebra;
the original total space and base are not assumed Noetherian. The old
affine tilde pushforward identifies the quotient module with the original
sheaf, avoiding any new essential-image or support-as-hypothesis assumption.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules hiding pullback
open CodexAIGC.Stacks CodexAIGC.Stacks.AffineModules
universe u

namespace CodexAIGC.Stacks.ElementaryDevissage431

private theorem exists_span_le_map_eq {R S : Type*} [CommRing R] [CommRing S]
    [IsNoetherianRing S] (φ : R →+* S) (I : Ideal R) :
    ∃ t : Finset R, Ideal.span (t : Set R) ≤ I ∧
      Ideal.map φ (Ideal.span (t : Set R)) = Ideal.map φ I := by
  classical
  have hc : IsCompactElement (Ideal.map φ I) :=
    (Submodule.fg_iff_compact _).mp (Ideal.fg_of_isNoetherianRing _)
  have hle : Ideal.map φ I ≤ ⨆ x : I, Ideal.span ({φ x.1} : Set S) := by
    rw [show Ideal.map φ I = Ideal.span (φ '' (I : Set R)) by
      rw [← Ideal.map_span φ (I : Set R)]; simp, Ideal.span_le]
    rintro y ⟨x, hx, rfl⟩
    exact Submodule.mem_iSup_of_mem (⟨x, hx⟩ : I) (Ideal.mem_span_singleton_self _)
  obtain ⟨s, hs⟩ := hc.exists_finset_of_le_iSup _ hle
  have hsub : Ideal.span ((s.image Subtype.val : Finset R) : Set R) ≤ I :=
    Ideal.span_le.mpr fun x hx => by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact y.2
  refine ⟨s.image Subtype.val, hsub, le_antisymm (Ideal.map_mono hsub) ?_⟩
  rw [Ideal.map_span]
  calc
    Ideal.map φ I ≤ ⨆ x : I, ⨆ (_ : x ∈ s), Ideal.span ({φ x.1} : Set S) := hs
    _ ≤ Ideal.span (φ '' ((s.image Subtype.val : Finset R) : Set R)) := by
      refine iSup_le fun x => iSup_le fun hx => Ideal.span_le.mpr ?_
      rintro _ rfl
      exact Ideal.subset_span ⟨x.1, Finset.mem_image.mpr ⟨x, hx, rfl⟩, rfl⟩

private theorem le_iff_of_map_includeRight_eq {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (p : PrimeSpectrum A) (I J : Ideal B)
    (h : I.map (Algebra.TensorProduct.includeRight
          (R := A) (A := p.asIdeal.ResidueField) (B := B)).toRingHom =
        J.map (Algebra.TensorProduct.includeRight
          (R := A) (A := p.asIdeal.ResidueField) (B := B)).toRingHom)
    (q : PrimeSpectrum B) (hq : PrimeSpectrum.comap (algebraMap A B) q = p) :
    I ≤ q.asIdeal ↔ J ≤ q.asIdeal := by
  have hQ : ((PrimeSpectrum.preimageEquivFiber A B p ⟨q, hq⟩).asIdeal).comap
      (Algebra.TensorProduct.includeRight
        (R := A) (A := p.asIdeal.ResidueField) (B := B)).toRingHom = q.asIdeal :=
    congrArg (fun r : (PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p}) => r.1.asIdeal)
      ((PrimeSpectrum.preimageEquivFiber A B p).left_inv ⟨q, hq⟩)
  rw [← hQ, ← Ideal.map_le_iff_le_comap, ← Ideal.map_le_iff_le_comap, h]

private theorem range_comp_fiberι {X Z S : Scheme.{u}} (i : Z ⟶ X)
    (f : X ⟶ S) (s : S) :
    Set.range (fun z : (i ≫ f).fiber s => i ((i ≫ f).fiberι s z)) =
      Set.range i ∩ f ⁻¹' {s} := by
  have h : Set.range (fun z : (i ≫ f).fiber s => i ((i ≫ f).fiberι s z)) =
      i '' ((i ≫ f) ⁻¹' {s}) := by
    rw [← Scheme.Hom.range_fiberι, ← Set.range_comp]
    rfl
  rw [h, Set.inter_comm]
  exact Set.image_preimage_eq_inter_range (f := i) (t := f ⁻¹' {s})

/-- Actual finite-presentation closed support on a prescribed fibre, with
the same original module as its direct image; no total-space Noetherian hypothesis. -/
theorem exists_finitePresentation_closedSubscheme_fiber_eq_supp
    {X S : Scheme.{u}} (f : X ⟶ S)
    [IsAffine X] [IsAffine S] [LocallyOfFiniteType f] [QuasiCompact f]
    (F : X.Modules) [F.IsFiniteType] [F.IsQuasicoherent] (s : S) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X) (G : Z.Modules)
      (_ : (Scheme.Modules.pushforward i).obj G ≅ F),
      IsClosedImmersion i ∧ FinitePresentation i ∧ G.IsQuasicoherent ∧ G.IsFiniteType ∧
        Set.range (fun z : (i ≫ f).fiber s => i ((i ≫ f).fiberι s z)) =
          f.fiberι s '' SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj F) := by
  classical
  let A := Γ(X, ⊤)
  let R := Γ(S, ⊤)
  let a := X.isoSpec.inv
  let F' := F.restrict a
  letI : F'.IsQuasicoherent := isQuasicoherent_restrict a F
  letI : F'.IsFiniteType := isFiniteType_restrict a F
  let N := (moduleSpecΓFunctor (R := A)).obj F'
  letI : Module.Finite A N := finite_moduleSpecΓ_of_isFiniteType F'
  letI : IsIso F'.fromTildeΓ := isIso_fromTildeΓ_of_isQuasicoherent F'
  let eN : tilde N ≅ F' := asIso F'.fromTildeΓ
  let _ : Algebra R A := (f.appTop).hom.toAlgebra
  letI : Algebra.FiniteType R A := RingHom.finiteType_algebraMap.mp
    (HasRingHomProperty.appTop (P := @LocallyOfFiniteType) f inferInstance)
  let p : PrimeSpectrum R := S.isoSpec.hom s
  letI : Algebra.FiniteType p.asIdeal.ResidueField (p.asIdeal.Fiber A) :=
    Algebra.FiniteType.baseChange _
  letI : IsNoetherianRing (p.asIdeal.Fiber A) :=
    Algebra.FiniteType.isNoetherianRing p.asIdeal.ResidueField _
  let I₀ : Ideal A := Module.annihilator A N
  obtain ⟨t, htI, hmap⟩ := exists_span_le_map_eq (Algebra.TensorProduct.includeRight
    (R := R) (A := p.asIdeal.ResidueField) (B := A)).toRingHom I₀
  let J : Ideal A := Ideal.span (t : Set A)
  let i₀ := quotientImmersion J
  let i := i₀ ≫ a
  let G := tilde (annihilatingQuotientModule N J htI)
  letI : Module.Finite (A ⧸ J) (annihilatingQuotientModule N J htI) :=
    finite_annihilatingQuotientModule N J htI
  letI : G.IsFiniteType := isFiniteType_tilde_of_finite _
  have hfp₀ : FinitePresentation i₀ := finitePresentation_quotientImmersion J
    (Submodule.fg_span t.finite_toSet)
  letI : LocallyOfFinitePresentation i₀ := hfp₀.1
  let eback : (Scheme.Modules.pushforward a).obj F' ≅ F :=
    (Scheme.Modules.pushforward a).mapIso ((restrictFunctorIsoPullback a).app F) ≪≫
      (asIso ((pullbackPushforwardAdjunction a).unit.app F)).symm
  let e : (Scheme.Modules.pushforward i).obj G ≅ F :=
    ((pushforwardComp i₀ a).app G).symm ≪≫
      (Scheme.Modules.pushforward a).mapIso
        (pushforward_annihilatingQuotientTildeIso N J htI ≪≫ eN) ≪≫ eback
  have hsuppN : SheafOfModules.supp (tilde N) = a ⁻¹' SheafOfModules.supp F := by
    calc
      SheafOfModules.supp (tilde N) = SheafOfModules.supp F' :=
        SheafOfModules.supp_eq_of_iso eN
      _ = SheafOfModules.supp ((Scheme.Modules.pullback a).obj F) :=
        SheafOfModules.supp_eq_of_iso ((restrictFunctorIsoPullback a).app F)
      _ = a ⁻¹' SheafOfModules.supp F := Modules.supp_pullback a F
  have hcomp : a ≫ f ≫ S.isoSpec.hom = Spec.map f.appTop := by
    change X.isoSpec.inv ≫ f ≫ S.isoSpec.hom = Spec.map f.appTop
    rw [← Scheme.isoSpec_hom_naturality f, ← Category.assoc,
      X.isoSpec.inv_hom_id, Category.id_comp]
  have hspec (q : Spec A) (hq : f (a q) = s) :
      q ∈ Set.range i₀ ↔ q ∈ SheafOfModules.supp (tilde N) := by
    rw [mem_range_quotientImmersion_iff, mem_tilde_support_iff_annihilator_le]
    refine le_iff_of_map_includeRight_eq p J I₀ hmap q ?_
    change (Spec.map f.appTop) q = S.isoSpec.hom s
    rw [← hcomp]
    change S.isoSpec.hom (f (a q)) = S.isoSpec.hom s
    rw [hq]
  have hsupport : Set.range i ∩ f ⁻¹' {s} =
      SheafOfModules.supp F ∩ f ⁻¹' {s} := by
    ext x
    constructor
    · rintro ⟨⟨z, rfl⟩, hx⟩
      have hq : i₀ z ∈ SheafOfModules.supp (tilde N) :=
        (hspec (i₀ z) hx).mp ⟨z, rfl⟩
      rw [hsuppN] at hq
      exact ⟨hq, hx⟩
    · rintro ⟨hx, hs⟩
      let q := X.isoSpec.hom x
      have hax : a q = x := by
        change X.isoSpec.inv (X.isoSpec.hom x) = x
        rw [← Scheme.Hom.comp_apply, X.isoSpec.hom_inv_id]
        rfl
      have hq : q ∈ SheafOfModules.supp (tilde N) := by
        rw [hsuppN]
        change a q ∈ SheafOfModules.supp F
        rwa [hax]
      have hqs : f (a q) = s := by rwa [hax]
      obtain ⟨z, hz⟩ := (hspec q hqs).mpr hq
      refine ⟨⟨z, ?_⟩, hs⟩
      change a (i₀ z) = x
      rw [hz, hax]
  refine ⟨Spec (CommRingCat.of (A ⧸ J)), i, G, e, inferInstance,
    ⟨inferInstance, inferInstance, inferInstance⟩, inferInstance, inferInstance, ?_⟩
  rw [range_comp_fiberι, Modules.supp_pullback (f.fiberι s) F,
    Set.image_preimage_eq_inter_range, Scheme.Hom.range_fiberι, hsupport, Set.inter_comm]

end CodexAIGC.Stacks.ElementaryDevissage431

#print axioms CodexAIGC.Stacks.ElementaryDevissage431.exists_finitePresentation_closedSubscheme_fiber_eq_supp
