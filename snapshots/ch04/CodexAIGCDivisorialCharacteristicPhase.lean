import CodexAIGCDivisorialPhaseUnitLifts
import CodexAIGCContinuousCircleSheafSequence
import Mathlib.Topology.Sheaves.Stalks

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.DivisorialCharacteristicPhase

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
  MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
  DivisorialPhaseSections Algebra.GrothendieckGroup

local notation "𝕋" => AddCircle (1 : ℝ)

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private abbrev pushedQuotient :=
  (TopCat.Sheaf.pushforward (ModuleCat ℤ) D.inclusion).map
    (ContinuousFunctionsModule.map (TopCat.of D.openComplement) ContinuousCircleQuotient.quotient)

def circleCokernel : ModuleSheaf ℤ X.space := cokernel (pushedQuotient D)

def circleProjection : circleDirectImage D ⟶ circleCokernel D := cokernel.π (pushedQuotient D)

private theorem unit_projected_zero {V : Opens X.space} (m : (HolomorphicFunction X V)ˣ) :
    ((circleProjection D).hom.app (op V))
      (phaseSection D V ((divisorialUnitsInclusion D).hom.app (op V) m)) = 0 := by
  let t := phaseSection D V ((divisorialUnitsInclusion D).hom.app (op V) m)
  let C := circleDirectImage D
  let Q := circleCokernel D
  let p := circleProjection D
  apply TopCat.Presheaf.section_ext Q V
  intro x hx
  obtain ⟨W, h, hxW, g, hg⟩ := DivisorialPhaseUnitLifts.locally_lift D m x hx
  let r := homOfLE h
  have hres : C.obj.map r.op t = ((pushedQuotient D).hom.app (op W)) g := by
    apply ContinuousMap.ext
    intro y
    exact (hg y).symm
  have hn := ConcreteCategory.congr_hom (p.hom.naturality r.op) t
  have hp : Q.obj.map r.op (p.hom.app (op V) t) = 0 := by
    change p.hom.app (op W) (C.obj.map r.op t) = Q.obj.map r.op (p.hom.app (op V) t) at hn
    rw [← hn, hres]
    have he := NatTrans.congr_app (congrArg (fun f => f.hom)
      (cokernel.condition (pushedQuotient D))) (op W)
    exact ConcreteCategory.congr_hom he g
  let a := p.hom.app (op V) t
  let germW := TopCat.Presheaf.germ Q.obj W x hxW
  calc
    _ = germW (Q.obj.map r.op a) :=
      (TopCat.Presheaf.germ_res_apply Q.obj r x hxW a).symm
    _ = germW 0 := congrArg germW hp
    _ = 0 := germW.hom.map_zero
    _ = _ := (TopCat.Presheaf.germ Q.obj V x hx).hom.map_zero.symm

private theorem group_ext {M A : Type} [CommMonoid M] [AddCommGroup A] [Module ℤ A]
    (u v : Additive (Algebra.GrothendieckGroup M) →ₗ[ℤ] A)
    (h : ∀ a : M, u (Additive.ofMul (of a)) = v (Additive.ofMul (of a))) : u = v := by
  have he : u.toAddMonoidHom.toMultiplicative = v.toAddMonoidHom.toMultiplicative := by
    apply (lift (M := M) (G := Multiplicative A)).symm.injective
    apply MonoidHom.ext
    intro a
    exact congrArg Multiplicative.ofAdd (h a)
  apply LinearMap.ext
  intro a
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun he (Additive.toMul a))

private def unitsMap :=
  Functor.whiskerRight (divisorialUnitsInclusion D).hom monoidGroupCompletionFunctor

def raw :
    groupCompletionPresheaf (divisorialMonoidSheaf D) ⟶ (circleCokernel D).obj :=
  DivisorialPhaseSections.presheaf D ≫ (circleProjection D).hom

theorem raw_units_zero : unitsMap D ≫ raw D = 0 := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  let M := (HolomorphicFunction X V.unop)ˣ
  let B := (circleCokernel D).obj.obj V
  change ((raw D).app V).hom.comp ((unitsMap D).app V).hom =
    (0 : Additive (Algebra.GrothendieckGroup M) →ₗ[ℤ] B)
  refine group_ext (M := M) (A := ↥B) _ _ ?_
  intro m
  let I := (divisorialUnitsInclusion D).hom.app V
  let φ := (of : divisorialSubmonoid D V.unop →*
      Algebra.GrothendieckGroup (divisorialSubmonoid D V.unop)).comp I.hom
  have hφ : lift φ (of m) = φ m := DFunLike.congr_fun (lift.symm_apply_apply φ) m
  change ((circleProjection D).hom.app V)
    (completedPhase D V.unop (Additive.ofMul (lift φ (of m)))) = 0
  rw [hφ]
  change ((circleProjection D).hom.app V)
    (completedPhase D V.unop (Additive.ofMul (of (I m)))) = 0
  rw [completedPhase_of]
  exact unit_projected_zero D m

private def projectedPhase : groupCompletionSheaf (divisorialMonoidSheaf D) ⟶ circleCokernel D :=
  (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℤ)).map (raw D) ≫
    (sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℤ)).counit.app (circleCokernel D)

private theorem projected_units_zero :
    groupCompletionMap (divisorialUnitsInclusion D) ≫ projectedPhase D = 0 := by
  let J := Opens.grothendieckTopology X.space
  let F := presheafToSheaf J (ModuleCat ℤ)
  let c := (sheafificationAdjunction J (ModuleCat ℤ)).counit.app (circleCokernel D)
  change F.map (unitsMap D) ≫ F.map (raw D) ≫ c = 0
  rw [← Category.assoc, ← Functor.map_comp, raw_units_zero, Functor.map_zero, zero_comp]

/-- The actual divisorial characteristic maps to the pushed circle sheaf
modulo the pushed real sections. -/
def characteristic : divisorialCharacteristic D ⟶ circleCokernel D :=
  cokernel.desc (groupCompletionMap (divisorialUnitsInclusion D))
    (projectedPhase D) (projected_units_zero D)

#print axioms characteristic

end CodexAIGC.DivisorialCharacteristicPhase
