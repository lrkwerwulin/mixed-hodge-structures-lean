import CodexAIGCStacksAffineFiniteModuleSupportBaseChange0815
import CodexAIGCStacksSpecFiniteGlobalModule
import CodexAIGCStacksModuleFinityOpenRestriction
import CodexAIGCStacksTildeStalkSupport0815

/-! The support of the actual pullback of a finite-type quasi-coherent
module is the inverse image of its stalk support. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CommRingCat TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct
universe u

namespace CodexAIGC.Stacks.AffineModules

private theorem stalk_nontrivial_iff_of_moduleIso {X : Scheme.{u}} {F G : X.Modules}
    (e : F ≅ G) (x : X) : Nontrivial (F.presheaf.stalk x) ↔ Nontrivial (G.presheaf.stalk x) := by
  let s := (toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso e
  exact s.addCommGroupIsoToAddEquiv.toEquiv.nontrivial_congr

set_option maxHeartbeats 16500000 in
/-- Support of a finite-type quasi-coherent module commutes with
pullback along every scheme morphism. -/
theorem nontrivial_pullback_stalk_iff
    {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules) [F.IsFiniteType] [F.IsQuasicoherent]
    (y : Y) :
    Nontrivial (((Scheme.Modules.pullback f).obj F).presheaf.stalk y) ↔
      Nontrivial (F.presheaf.stalk (f.base y)) := by
  let G := (Scheme.Modules.pullback f).obj F
  obtain ⟨U, hU, hUy, _⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤)
    (x := f.base y) (by trivial)
  obtain ⟨V, hV, hVy, hVU⟩ :=
    exists_isAffineOpen_mem_and_subset (X := Y) (U := f ⁻¹ᵁ U) (x := y) hUy
  let A := Γ(X, U)
  let B := Γ(Y, V)
  let a : Spec A ⟶ X := hU.fromSpec
  let b : Spec B ⟶ Y := hV.fromSpec
  have ha : Set.range a.base = (U : Set X) := by
    rw [← Scheme.Hom.coe_opensRange, hU.opensRange_fromSpec]
  have hb : Set.range b.base = (V : Set Y) := by
    rw [← Scheme.Hom.coe_opensRange, hV.opensRange_fromSpec]
  have hRange : Set.range (b ≫ f).base ⊆ Set.range a.base := by
    rw [ha]
    rintro _ ⟨z, rfl⟩
    apply hVU
    exact (congrArg (fun W : Set Y => b.base z ∈ W) hb).mp ⟨z, rfl⟩
  let p := IsOpenImmersion.lift a (b ≫ f) hRange
  have hp : p ≫ a = b ≫ f := IsOpenImmersion.lift_fac _ _ hRange
  let φ : A ⟶ B := Spec.preimage p
  letI : Algebra A B := φ.hom.toAlgebra
  have hφ : Spec.map φ = p := Spec.map_preimage p
  let F₀ := F.restrict a
  letI : F₀.IsQuasicoherent := isQuasicoherent_restrict a F
  letI : F₀.IsFiniteType := isFiniteType_restrict a F
  let M := (moduleSpecΓFunctor (R := A)).obj F₀
  letI : Module.Finite A M := finite_moduleSpecΓ_of_isFiniteType F₀
  letI : IsIso F₀.fromTildeΓ := isIso_fromTildeΓ_of_isQuasicoherent F₀
  let e : tilde M ≅ F₀ := asIso F₀.fromTildeΓ
  let N := ModuleCat.of B (B ⊗[A] M)
  let E : G.restrict b ≅ tilde N :=
    (restrictFunctorIsoPullback b).app G ≪≫
      (pullbackComp b f).app F ≪≫ (pullbackCongr hp.symm).app F ≪≫
      ((pullbackComp p a).app F).symm ≪≫
      (Scheme.Modules.pullback p).mapIso (((restrictFunctorIsoPullback a).app F).symm ≪≫ e.symm) ≪≫
      (pullbackCongr hφ.symm).app (tilde M) ≪≫ (pullbackTildeIso A B φ).app M ≪≫
      (tilde.functor B).mapIso (extendScalarsAlgebraMapIsoTensor (A := B) M)
  have hLift : y ∈ Set.range b.base := by rw [hb]; exact hVy
  obtain ⟨z, hz⟩ := hLift
  let x := (Spec.map φ).base z
  have hax : a.base x = f.base y := by
    have hh : Spec.map φ ≫ a = b ≫ f := by rw [hφ, hp]
    exact (congrArg (fun k : Spec B ⟶ X => k.base z) hh).trans (congrArg f.base hz)
  have h₁ : Nontrivial (G.presheaf.stalk y) ↔ Nontrivial ((G.restrict b).presheaf.stalk z) := by
    rw [← hz]
    exact ((restrictStalkNatIso b z).app G).addCommGroupIsoToAddEquiv.toEquiv.nontrivial_congr.symm
  have h₂ : Nontrivial ((F.restrict a).presheaf.stalk x) ↔ Nontrivial (F.presheaf.stalk (f.base y)) := by
    rw [← hax]
    exact ((restrictStalkNatIso a x).app F).addCommGroupIsoToAddEquiv.toEquiv.nontrivial_congr
  have h₃ : z ∈ Module.support B N ↔ x ∈ Module.support A M :=
    mem_support_baseChange_iff_of_finite z
  exact h₁.trans ((stalk_nontrivial_iff_of_moduleIso E z).trans
    ((nontrivial_tildeStalk_iff_mem_support N z).trans
      (h₃.trans ((nontrivial_tildeStalk_iff_mem_support M x).symm.trans
        ((stalk_nontrivial_iff_of_moduleIso e x).trans h₂)))))

end CodexAIGC.Stacks.AffineModules

#print axioms CodexAIGC.Stacks.AffineModules.nontrivial_pullback_stalk_iff

