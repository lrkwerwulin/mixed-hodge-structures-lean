import CodexAIGCStacksSpecQuasicoherentTilde

/-! Quasi-coherence and finite type restrict along the actual open
immersions used in the affine charts of 0811. -/

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

universe u

namespace CodexAIGC.Stacks.AffineModules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]

omit [IsOpenImmersion f] in
private theorem preimage_coversTop {I : Type u} (U : I → Y.Opens)
    (hU : (Opens.grothendieckTopology Y).CoversTop U) :
    (Opens.grothendieckTopology X).CoversTop (fun i => f ⁻¹ᵁ (U i)) := by
  intro W x hx
  obtain ⟨V, v, hv, hxV⟩ := hU (⊤ : Y.Opens) (f x) (Opens.mem_top _)
  obtain ⟨i, ⟨a⟩⟩ := (Sieve.mem_ofObjects_iff _ _).mp hv
  have h : x ∈ f ⁻¹ᵁ (U i) := leOfHom a hxV
  exact ⟨W ⊓ f ⁻¹ᵁ (U i), homOfLE inf_le_left,
    (Sieve.mem_ofObjects_iff _ _).mpr ⟨i, ⟨homOfLE inf_le_right⟩⟩, hx, h⟩

private abbrev restrictOverFunctor (U : Y.Opens) :
    SheafOfModules (Y.ringCatSheaf.over U) ⥤ SheafOfModules (X.ringCatSheaf.over (f ⁻¹ᵁ U)) :=
  (overEquivalence U).functor ⋙ restrictFunctor (f ∣_ U) ⋙ (overEquivalence (f ⁻¹ᵁ U)).inverse

private theorem restrictOverFunctor_preservesColimits (U : Y.Opens) :
    PreservesColimitsOfSize.{u, u} (restrictOverFunctor f U) := by
  letI : PreservesColimitsOfSize.{u, u} (overEquivalence U).functor :=
    (overEquivalence U).toAdjunction.leftAdjoint_preservesColimits
  letI : PreservesColimitsOfSize.{u, u} (restrictFunctor (f ∣_ U)) :=
    (restrictAdjunction (f ∣_ U)).leftAdjoint_preservesColimits
  letI : PreservesColimitsOfSize.{u, u} (overEquivalence (f ⁻¹ᵁ U)).inverse :=
    (overEquivalence (f ⁻¹ᵁ U)).symm.toAdjunction.leftAdjoint_preservesColimits
  exact inferInstanceAs (PreservesColimitsOfSize.{u, u}
    ((overEquivalence U).functor ⋙ restrictFunctor (f ∣_ U) ⋙
      (overEquivalence (f ⁻¹ᵁ U)).inverse))

private def restrictOverUnit (U : Y.Opens) :
    SheafOfModules.unit.{u} (X.ringCatSheaf.over (f ⁻¹ᵁ U)) ≅
      (restrictOverFunctor f U).obj (SheafOfModules.unit.{u} (Y.ringCatSheaf.over U)) :=
  let V := f ⁻¹ᵁ U
  let g := f ∣_ U
  let E := overEquivalence V
  E.unitIso.app _ ≪≫ E.inverse.mapIso (overEquivalenceUnit V ≪≫
    (restrictUnitIso g).symm ≪≫ (restrictFunctor g).mapIso (overEquivalenceUnit U).symm)

private def restrictOverIso (U : Y.Opens) (M : Y.Modules) :
    (restrictOverFunctor f U).obj (M.over U) ≅ (M.restrict f).over (f ⁻¹ᵁ U) :=
  let V := f ⁻¹ᵁ U
  let g := f ∣_ U
  let E := overEquivalence V
  E.inverse.mapIso ((restrictFunctor g).mapIso ((overFunctorCompEquivalence U).app M) ≪≫
    ((restrictFunctorComp g U.ι).app M).symm ≪≫
    (restrictFunctorCongr (morphismRestrict_ι f U)).app M ≪≫
    (restrictFunctorComp V.ι f).app M ≪≫
    ((overFunctorCompEquivalence V).app (M.restrict f)).symm) ≪≫
    (E.unitIso.app ((M.restrict f).over V)).symm

/-- Open restriction of a quasi-coherent module remains quasi-coherent. -/
theorem isQuasicoherent_restrict (M : Y.Modules) [M.IsQuasicoherent] :
    (M.restrict f).IsQuasicoherent := by
  obtain ⟨⟨I, U, hU, P⟩⟩ := SheafOfModules.IsQuasicoherent.nonempty_quasicoherentData (M := M)
  let Q : SheafOfModules.QuasicoherentData.{u, u, u, u} (M.restrict f) := {
    I := I
    X := fun i => f ⁻¹ᵁ (U i)
    coversTop := preimage_coversTop f U hU
    presentation := fun i => by
      let F := restrictOverFunctor f (U i)
      letI : PreservesColimitsOfSize.{u, u} F := restrictOverFunctor_preservesColimits f (U i)
      exact SheafOfModules.Presentation.ofIsIso.{u, u, u} (restrictOverIso f (U i) M).hom
        ((P i).map F (restrictOverUnit f (U i))) }
  exact Q.isQuasicoherent

/-- Open restriction of a finite-type module remains of finite type. -/
theorem isFiniteType_restrict (M : Y.Modules) [M.IsFiniteType] :
    (M.restrict f).IsFiniteType := by
  obtain ⟨P, hP⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  let G (i : P.I) : ((M.restrict f).over (f ⁻¹ᵁ (P.X i))).GeneratingSections := by
    let U := P.X i
    let F := restrictOverFunctor f U
    letI : PreservesColimitsOfSize.{u, u} F := restrictOverFunctor_preservesColimits f U
    exact ((P.generators i).map F (restrictOverUnit f U)).ofEpi (restrictOverIso f U M).hom
  let Q : (M.restrict f).LocalGeneratorsData := {
    I := P.I
    X := fun i => f ⁻¹ᵁ (P.X i)
    coversTop := preimage_coversTop f P.X P.coversTop
    generators := G }
  letI : P.IsFiniteType := hP
  have hQ : Q.IsFiniteType := by
    constructor
    intro i
    have hgen : (P.generators i).IsFiniteType :=
      SheafOfModules.LocalGeneratorsData.IsFiniteType.isFiniteType (p := P) i
    have hfin : Finite (Q.generators i).I := by
      change Finite (P.generators i).I
      exact hgen.finite
    exact SheafOfModules.GeneratingSections.IsFiniteType.mk.{u, u, u}
      (σ := Q.generators i) hfin
  exact SheafOfModules.IsFiniteType.mk.{u, u, u} (M := M.restrict f) ⟨Q, hQ⟩

end CodexAIGC.Stacks.AffineModules

#print axioms CodexAIGC.Stacks.AffineModules.isQuasicoherent_restrict
#print axioms CodexAIGC.Stacks.AffineModules.isFiniteType_restrict

