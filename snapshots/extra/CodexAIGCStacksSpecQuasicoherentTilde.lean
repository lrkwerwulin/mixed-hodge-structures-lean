import CodexAIGCStacksSchemeModulesOverEquivalence
import CodexAIGCStacksSpecModuleStandardOpenPresentation
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-! The affine quasi-coherent comparison of Stacks 01IB in the pinned
chapter environment. We extract the required finite standard-open
cover from the local presentations on the actual site. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules hiding pullback
open PrimeSpectrum

universe u

namespace CodexAIGC.Stacks.AffineModules

private theorem opensMap_final {X Y : Scheme.{u}} (a : X ⟶ Y) : (Opens.map a.base).Final := by
  let U : Discrete PUnit.{1} ⥤ Y.Opens := Functor.fromPUnit ⊤
  let V : Discrete PUnit.{1} ⥤ X.Opens := Functor.fromPUnit ⊤
  letI : U.Final := Functor.final_fromPUnit_of_isTerminal isTerminalTop
  letI : V.Final := Functor.final_fromPUnit_of_isTerminal isTerminalTop
  let e : U ⋙ Opens.map a.base ≅ V := NatIso.ofComponents
    (fun _ => eqToIso (show a ⁻¹ᵁ (⊤ : Y.Opens) = ⊤ by rfl)) (fun _ => Subsingleton.elim _ _)
  letI : (U ⋙ Opens.map a.base).Final := Functor.final_of_natIso e.symm
  exact Functor.final_of_final_comp U (Opens.map a.base)

set_option backward.isDefEq.respectTransparency false in
/-- Open restriction sends the structure module to the structure module. -/
def restrictUnitIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    restrict (SheafOfModules.unit.{u} Y.ringCatSheaf) f ≅ SheafOfModules.unit.{u} X.ringCatSheaf := by
  letI : (Opens.map f.base).Final := opensMap_final f
  let η : (Scheme.Modules.pullback f).obj (SheafOfModules.unit.{u} Y.ringCatSheaf) ⟶
      SheafOfModules.unit.{u} X.ringCatSheaf :=
    SheafOfModules.pullbackObjUnitToUnit (F := Opens.map f.base) f.toRingCatSheafHom
  letI : IsIso η := inferInstanceAs
    (IsIso (SheafOfModules.pullbackObjUnitToUnit (F := Opens.map f.base) f.toRingCatSheafHom))
  exact (restrictFunctorIsoPullback f).app _ ≪≫ asIso η

set_option backward.isDefEq.respectTransparency false in
/-- Every cover of a spectrum has a subordinate finite standard-open cover. -/
theorem exists_finite_standardOpen_subcover {R : CommRingCat.{u}}
    {I : Type u} (W : I → (Spec R).Opens) (cov : (Opens.grothendieckTopology (Spec R)).CoversTop W) :
    ∃ (κ : Type u) (_ : Finite κ) (r : κ → R) (i : κ → I),
      (⨆ x, basicOpen (r x)) = ⊤ ∧ ∀ x, (basicOpen (r x) : (Spec R).Opens) ≤ W (i x) := by
  classical
  have neighbourhood (x : Spec R) : ∃ (i : I) (r : R),
      x ∈ basicOpen r ∧ (basicOpen r : (Spec R).Opens) ≤ W i := by
    obtain ⟨V, v, hv, hxV⟩ := cov (⊤ : (Spec R).Opens) x (Opens.mem_top x)
    obtain ⟨i, ⟨m⟩⟩ := (Sieve.mem_ofObjects_iff _ _).mp hv
    have hxW := leOfHom m hxV
    obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hx, hr⟩ :=
      (isBasis_basic_opens (R := R)).exists_subset_of_mem_open hxW (W i).isOpen
    exact ⟨i, r, hx, hr⟩
  choose i r hx hr using neighbourhood
  obtain ⟨s, hs⟩ := (isCompact_univ (X := PrimeSpectrum R)).elim_finite_subcover
    (fun x => (basicOpen (r x) : Set (PrimeSpectrum R))) (fun x => (basicOpen (r x)).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨s, inferInstance, fun x => r x.1, fun x => i x.1, ?_, fun x => hr x.1⟩
  apply top_le_iff.mp
  intro x _
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨hys, hxy⟩ := Set.mem_iUnion.mp hy
  exact Opens.mem_iSup.mpr ⟨⟨y, hys⟩, hxy⟩

section StandardOpenRestriction

variable {R : CommRingCat.{u}} (V : (Spec R).Opens) (r : R)
  (h : (basicOpen r : (Spec R).Opens) ≤ V)

private def standardOpenTo : Spec (CommRingCat.of (Localization.Away r)) ⟶ V.toScheme :=
  (basicOpenIsoSpecAway r).inv ≫ (Spec R).homOfLE h

local instance : IsOpenImmersion (standardOpenTo V r h) := by
  dsimp [standardOpenTo]
  infer_instance

private theorem standardOpenTo_ι :
    standardOpenTo V r h ≫ V.ι = Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) := by
  simp [standardOpenTo, basicOpenIsoSpecAway]

private abbrev standardOpenRestriction :
    SheafOfModules ((Spec R).ringCatSheaf.over V) ⥤ (Spec (CommRingCat.of (Localization.Away r))).Modules :=
  (overEquivalence V).functor ⋙ restrictFunctor (standardOpenTo V r h)

private theorem standardOpenRestriction_preservesColimits :
    PreservesColimitsOfSize.{u, u} (standardOpenRestriction V r h) := by
  letI : PreservesColimitsOfSize.{u, u} (overEquivalence V).functor :=
    (overEquivalence V).toAdjunction.leftAdjoint_preservesColimits
  letI : PreservesColimitsOfSize.{u, u} (restrictFunctor (standardOpenTo V r h)) :=
    (restrictAdjunction (standardOpenTo V r h)).leftAdjoint_preservesColimits
  exact inferInstanceAs (PreservesColimitsOfSize.{u, u}
    ((overEquivalence V).functor ⋙ restrictFunctor (standardOpenTo V r h)))

private def standardOpenRestrictionUnit :
    SheafOfModules.unit.{u} (Spec (CommRingCat.of (Localization.Away r))).ringCatSheaf ≅
      (standardOpenRestriction V r h).obj (SheafOfModules.unit.{u} ((Spec R).ringCatSheaf.over V)) :=
  (restrictUnitIso (standardOpenTo V r h)).symm ≪≫
    (restrictFunctor (standardOpenTo V r h)).mapIso (overEquivalenceUnit V).symm

private def standardOpenRestrictionIso :
    SheafOfModules.overFunctor (Spec R).ringCatSheaf V ⋙ standardOpenRestriction V r h ≅
      restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (overFunctorCompEquivalence V) _ ≪≫
    (restrictFunctorComp (standardOpenTo V r h) V.ι).symm ≪≫
    restrictFunctorCongr (standardOpenTo_ι V r h)

include h in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finite generating sections on a larger open restrict to finite
generating sections over the spectrum of the localization. -/
theorem exists_finite_generatingSections_restrict_standardOpen
    (M : (Spec R).Modules) (q : (M.over V).GeneratingSections) [Finite q.I] :
    ∃ q' : (M.restrict (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))))).GeneratingSections,
      Finite q'.I := by
  let F := standardOpenRestriction V r h
  let η := standardOpenRestrictionUnit V r h
  letI : PreservesColimitsOfSize.{u, u} F := standardOpenRestriction_preservesColimits V r h
  let e := (standardOpenRestrictionIso V r h).app M
  let q' := (q.map F η).ofEpi e.hom
  exact ⟨q', inferInstanceAs (Finite q.I)⟩

end StandardOpenRestriction

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 7000000 in
/-- A quasi-coherent module sheaf on a spectrum is the tilde of its global
sections. The isomorphism is the counit of the original adjunction. -/
theorem isIso_fromTildeΓ_of_isQuasicoherent {R : CommRingCat.{u}}
    (M : (Spec R).Modules) [M.IsQuasicoherent] : IsIso M.fromTildeΓ := by
  obtain ⟨⟨I, W, cov, pres⟩⟩ :=
    SheafOfModules.IsQuasicoherent.nonempty_quasicoherentData (M := M)
  obtain ⟨κ, hκ, r, i, cover, hle⟩ := exists_finite_standardOpen_subcover W cov
  letI := hκ
  refine isIso_fromTildeΓ_of_standardOpenPresentations M r cover (fun x => ?_)
  let F := standardOpenRestriction (W (i x)) (r x) (hle x)
  letI : PreservesColimitsOfSize.{u, u} F := standardOpenRestriction_preservesColimits (W (i x)) (r x) (hle x)
  let η := standardOpenRestrictionUnit (W (i x)) (r x) (hle x)
  let e := (standardOpenRestrictionIso (W (i x)) (r x) (hle x)).app M
  exact ⟨SheafOfModules.Presentation.ofIsIso.{u, u, u} e.hom ((pres (i x)).map F η)⟩

end CodexAIGC.Stacks.AffineModules

#print axioms CodexAIGC.Stacks.AffineModules.restrictUnitIso
#print axioms CodexAIGC.Stacks.AffineModules.exists_finite_standardOpen_subcover
#print axioms CodexAIGC.Stacks.AffineModules.exists_finite_generatingSections_restrict_standardOpen
#print axioms CodexAIGC.Stacks.AffineModules.isIso_fromTildeΓ_of_isQuasicoherent

