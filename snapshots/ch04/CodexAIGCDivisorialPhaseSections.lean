import CodexAIGCComplexContinuousPhase
import CodexAIGCContinuousFunctionsModule
import CodexAIGCPeriodicHolomorphicConstants
import CodexAIGCCh04DivisorialLogCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.DivisorialPhaseSections

open CategoryTheory TopologicalSpace Opposite
  MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04

local notation "𝕋" => AddCircle (1 : ℝ)

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

abbrev over (V : Opens X.space) := Opens.comap D.inclusion.hom V

private def intoOpen (V : Opens X.space) (y : over D V) : V :=
  ⟨D.inclusion y.val, y.property⟩

private theorem intoOpen_continuous (V : Opens X.space) : Continuous (intoOpen D V) :=
  (D.inclusion.hom.continuous.comp continuous_subtype_val).subtype_mk _

private theorem nonzero (V : Opens X.space) (m : divisorialSubmonoid D V) (y : over D V) :
    m.val.val (intoOpen D V y) ≠ 0 :=
  m.property (intoOpen D V y) y.val.property

/-- The circle-valued phase is assigned on the actual inverse image of the
base open under the SNC complement inclusion. -/
def phaseSection (V : Opens X.space) (m : divisorialSubmonoid D V) : C(over D V, 𝕋) := by
  let f : over D V → ℂ := fun y => m.val.val (intoOpen D V y)
  let g : over D V → {z : ℂ // z ≠ 0} := fun y => ⟨f y, nonzero D V m y⟩
  have hf : Continuous f := (PeriodicHolomorphicConstants.continuous m.val).comp (intoOpen_continuous D V)
  have hg : Continuous g := hf.subtype_mk _
  exact ⟨fun y => ComplexContinuousPhase.phase (g y).val (g y).property,
    ComplexContinuousPhase.continuous_phase.comp hg⟩

def monoidPhase (V : Opens X.space) :
    divisorialSubmonoid D V →* Multiplicative C(over D V, 𝕋) where
  toFun m := Multiplicative.ofAdd (phaseSection D V m)
  map_one' := ContinuousMap.ext (fun _ => ComplexContinuousPhase.phase_one)
  map_mul' a b := ContinuousMap.ext (fun y =>
    ComplexContinuousPhase.phase_mul _ _ (nonzero D V a y) (nonzero D V b y))

def completedPhase (V : Opens X.space) : DivisorialGroupRaw D V →ₗ[ℤ] C(over D V, 𝕋) :=
  (Algebra.GrothendieckGroup.lift (monoidPhase D V)).toAdditive.toIntLinearMap

theorem completedPhase_of (V : Opens X.space) (m : divisorialSubmonoid D V) :
    completedPhase D V (Additive.ofMul (Algebra.GrothendieckGroup.of m)) = phaseSection D V m :=
  congrArg Multiplicative.toAdd (DFunLike.congr_fun
    (Algebra.GrothendieckGroup.lift.symm_apply_apply (monoidPhase D V)) m)

private theorem group_ext {M A : Type} [CommMonoid M] [AddCommGroup A]
    (u v : Additive (Algebra.GrothendieckGroup M) →ₗ[ℤ] A)
    (h : ∀ m : M, u (Additive.ofMul (Algebra.GrothendieckGroup.of m)) =
      v (Additive.ofMul (Algebra.GrothendieckGroup.of m))) : u = v := by
  have he : u.toAddMonoidHom.toMultiplicative = v.toAddMonoidHom.toMultiplicative := by
    apply (Algebra.GrothendieckGroup.lift (M := M) (G := Multiplicative A)).symm.injective
    apply MonoidHom.ext
    intro m
    exact congrArg Multiplicative.ofAdd (h m)
  apply LinearMap.ext
  intro a
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun he (Additive.toMul a))

abbrev circleDirectImage := (TopCat.Sheaf.pushforward (ModuleCat ℤ) D.inclusion).obj
  (ContinuousFunctionsModule.sheaf (TopCat.of D.openComplement) 𝕋)

/-- Group completion of the phases respects the original restriction maps. -/
def presheaf : groupCompletionPresheaf (divisorialMonoidSheaf D) ⟶ (circleDirectImage D).obj where
  app V := ModuleCat.ofHom (completedPhase D V.unop)
  naturality := by
    intro V W f
    let h : W.unop ≤ V.unop := leOfHom f.unop
    have hf : f = (homOfLE h).op := Subsingleton.elim _ _
    rw [hf]
    let r := ((circleDirectImage D).obj.map (homOfLE h).op).hom
    apply ModuleCat.hom_ext
    change (completedPhase D W.unop).comp (DivisorialOrderRestriction.groupMap D h) =
      r.comp (completedPhase D V.unop)
    apply group_ext
    intro m
    change completedPhase D W.unop (DivisorialOrderRestriction.groupMap D h
        (Additive.ofMul (Algebra.GrothendieckGroup.of m))) =
      r (completedPhase D V.unop (Additive.ofMul (Algebra.GrothendieckGroup.of m)))
    rw [DivisorialOrderRestriction.groupMap_of D h, completedPhase_of, completedPhase_of]
    apply ContinuousMap.ext
    intro y
    rfl

/-- The section map descends through the actual group-completion sheafification. -/
def sheaf : groupCompletionSheaf (divisorialMonoidSheaf D) ⟶ circleDirectImage D :=
  ((sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℤ)).homEquiv
    (groupCompletionPresheaf (divisorialMonoidSheaf D)) (circleDirectImage D)).symm
    (presheaf D)

#print axioms sheaf
#print axioms completedPhase
#print axioms completedPhase_of

end CodexAIGC.DivisorialPhaseSections
