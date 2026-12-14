import CodexAIGCPetersSteenbrinkCh04Sec05Weights
import CodexAIGCPetersSteenbrinkCh04Leray

/-! IV.5.3: arbitrary smooth compactification in the fixed-part theorem,
actual fiber cohomology and monodromy, and degeneration for any morphism
between smooth projective varieties with one-dimensional base. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves

/-- A genuine smooth projective fiber, with its scheme-theoretic Cartesian
description and the matching topological fiber. No cohomology claim is a field. -/
structure SmoothProjectiveFiber {V U : SmoothVariety}
    (f : VarietyMorphism V U) (s : U.analytic.space) where
  fiber : ProjectiveVariety
  inclusion : VarietyMorphism fiber.variety V
  schemeIso : fiber.variety.scheme ≅ pullback f.algebraic (U.points s).val
  over : schemeIso.hom ≫ pullback.snd f.algebraic (U.points s).val = fiber.variety.toBase
  inclusion_algebraic : inclusion.algebraic =
    schemeIso.hom ≫ pullback.fst f.algebraic (U.points s).val
  analyticEquiv : fiber.variety.analytic.space ≃ₜ topologicalFiber f.analyticMap s
  inclusion_analytic : ∀ x, inclusion.analyticMap x=(analyticEquiv x).val

/-- The inclusion of the actual fiber is the base change of the closed complex point. -/
theorem smoothProjectiveFiber_inclusion_closed {V U : SmoothVariety}
    {f : VarietyMorphism V U} {s : U.analytic.space} (F : SmoothProjectiveFiber f s) :
    AlgebraicGeometry.IsClosedImmersion F.inclusion.algebraic := by
  letI : AlgebraicGeometry.IsSeparated U.toBase := U.separated
  let p := (U.points s).val
  haveI : AlgebraicGeometry.IsClosedImmersion (p ≫ U.toBase) := by
    rw [(U.points s).property]
    infer_instance
  letI : AlgebraicGeometry.IsClosedImmersion p := AlgebraicGeometry.IsClosedImmersion.of_comp p U.toBase
  rw [F.inclusion_algebraic]
  change AlgebraicGeometry.IsClosedImmersion (F.schemeIso.hom ≫ pullback.fst f.algebraic p)
  infer_instance

theorem exists_smoothProjectiveFiber {V U : SmoothVariety}
    (f : VarietyMorphism V U) (P : SmoothProjectiveMorphism f) (s : U.analytic.space) :
    Nonempty (SmoothProjectiveFiber f s) := by sorry

theorem smoothProjective_directImage_locallyConstant {V U : SmoothVariety}
    (f : VarietyMorphism V U) (P : SmoothProjectiveMorphism f) (k : ℤ) :
    IsLocallyConstantRational (localDirectImageCohomologySheaf ℚ f.analyticMap k) := by sorry

def familyMonodromy {V U : SmoothVariety}
    (f : VarietyMorphism V U) (P : SmoothProjectiveMorphism f) (k : ℤ) :=
  localSystemTransport (localDirectImageCohomologySheaf ℚ f.analyticMap k)
    (smoothProjective_directImage_locallyConstant f P k)

def fiberStalkMap {V U : SmoothVariety} (f : VarietyMorphism V U)
    (s : U.analytic.space) (F : SmoothProjectiveFiber f s) (k : ℤ) :
    moduleSheafStalk ℚ (localDirectImageCohomologySheaf ℚ f.analyticMap k) s ⟶
      ordinaryCohomology ℚ F.fiber.variety.analytic.space k :=
  stalkFiberComparison ℚ f.analyticMap s k ≫
    (homeomorphismCohomologyIso ℚ (S := F.fiber.variety.analytic.space)
      (T := topologicalFiber f.analyticMap s) F.analyticEquiv k).hom

def familyEvaluation {V U : SmoothVariety} (f : VarietyMorphism V U)
    (s : U.analytic.space) (F : SmoothProjectiveFiber f s) (k : ℤ) :
    (localDirectImageCohomologySheaf ℚ f.analyticMap k).obj.obj (op ⊤) ⟶
      ordinaryCohomology ℚ F.fiber.variety.analytic.space k :=
  TopCat.Presheaf.germ (localDirectImageCohomologySheaf ℚ f.analyticMap k).obj
    ⊤ s (by simp) ≫ fiberStalkMap f s F k

theorem familyEvaluation_edge {V U : SmoothVariety} (f : VarietyMorphism V U)
    (s : U.analytic.space) (F : SmoothProjectiveFiber f s) (k : ℤ) :
    lerayEdge ℚ f.analyticMap k ≫ familyEvaluation f s F k =
      ordinaryContinuousPullback ℚ F.inclusion.analyticMap k := by
  let e := preimageTopHomeomorphism f.analyticMap
  let j := fiberToOpenPreimage f.analyticMap s ⊤ (by simp)
  let p : TopCat.of (Opens.comap f.analyticMap.hom ⊤) ⟶ V.analytic.space :=
    TopCat.ofHom ⟨e.symm, e.symm.continuous⟩
  let i : F.fiber.variety.analytic.space ⟶ topologicalFiber f.analyticMap s :=
    TopCat.ofHom ⟨F.analyticEquiv, F.analyticEquiv.continuous⟩
  have hstalk :
      (localDirectImageCohomologyUnit ℚ f.analyticMap k).app (op ⊤) ≫
          TopCat.Presheaf.germ (localDirectImageCohomologySheaf ℚ f.analyticMap k).obj
            ⊤ s (by simp) ≫ stalkFiberComparison ℚ f.analyticMap s k =
        ordinaryContinuousPullback ℚ j k := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact (Classical.choose_spec (exists_stalkFiberComparison ℚ f.analyticMap s k)).1
      ⊤ (by simp) a
  have hexpand :
      lerayEdge ℚ f.analyticMap k ≫ familyEvaluation f s F k =
        (homeomorphismCohomologyIso ℚ e k).inv ≫
          ((localDirectImageCohomologyUnit ℚ f.analyticMap k).app (op ⊤) ≫
            TopCat.Presheaf.germ (localDirectImageCohomologySheaf ℚ f.analyticMap k).obj
              ⊤ s (by simp) ≫ stalkFiberComparison ℚ f.analyticMap s k) ≫
          (homeomorphismCohomologyIso ℚ F.analyticEquiv k).hom := by
    simp only [lerayEdge, familyEvaluation, fiberStalkMap, Category.assoc, e]
  rw [hexpand, hstalk]
  change ordinaryContinuousPullback ℚ p k ≫
      ordinaryContinuousPullback ℚ j k ≫ ordinaryContinuousPullback ℚ i k =
    ordinaryContinuousPullback ℚ F.inclusion.analyticMap k
  rw [← ordinaryContinuousPullback_comp, ← ordinaryContinuousPullback_comp]
  congr 1
  ext x
  exact (F.inclusion_analytic x).symm

def invariantFiberCohomology {V U : SmoothVariety}
    (f : VarietyMorphism V U) (P : SmoothProjectiveMorphism f)
    (s : U.analytic.space) (F : SmoothProjectiveFiber f s) (k : ℤ) :
    Submodule ℚ (ordinaryCohomology ℚ F.fiber.variety.analytic.space k) :=
  (monodromyInvariants (familyMonodromy f P k) s).map (fiberStalkMap f s F k).hom

/-- Theorem 4.23. The input compactification is arbitrary smooth and proper,
and no fixed-part surjectivity is assumed in the definition of the family. -/
theorem theorem_4_23 {V U : SmoothVariety} (Q : QuasiProjectiveSmooth U)
    (f : VarietyMorphism V U) (P : SmoothProjectiveMorphism f)
    (C : SmoothCompactification V) (k : ℤ) :
    Function.Surjective
      ((ordinaryContinuousPullback ℚ C.inclusion.analyticMap k ≫
        lerayEdge ℚ f.analyticMap k).hom) := by sorry

/-- Equivalent invariant-cycle formulation on a path connected base. The
extra connectivity is used only to identify global sections with invariants
at one fiber, not in the main surjectivity assertion. -/
theorem theorem_4_23_invariants {V U : SmoothVariety}
    [PathConnectedSpace U.analytic.space] [LocPathConnectedSpace U.analytic.space]
    (Q : QuasiProjectiveSmooth U) (f : VarietyMorphism V U)
    (P : SmoothProjectiveMorphism f) (C : SmoothCompactification V)
    (s : U.analytic.space) (F : SmoothProjectiveFiber f s) (k : ℤ) :
    LinearMap.range
      ((ordinaryContinuousPullback ℚ C.inclusion.analyticMap k ≫
        ordinaryContinuousPullback ℚ F.inclusion.analyticMap k).hom) =
      invariantFiberCohomology f P s F k := by
  let P' := familyMonodromy f P k
  have hbij := globalSectionsToInvariants_bijective
    (smoothProjective_directImage_locallyConstant f P k) P' s
  have heval (a : ordinaryCohomology ℚ C.ambient.analytic.space k) :
      (familyEvaluation f s F k)
          ((ordinaryContinuousPullback ℚ C.inclusion.analyticMap k ≫
            lerayEdge ℚ f.analyticMap k) a) =
        (ordinaryContinuousPullback ℚ C.inclusion.analyticMap k ≫
          ordinaryContinuousPullback ℚ F.inclusion.analyticMap k) a := by
    change ((ordinaryContinuousPullback ℚ C.inclusion.analyticMap k ≫
      lerayEdge ℚ f.analyticMap k) ≫ familyEvaluation f s F k) a = _
    rw [Category.assoc, familyEvaluation_edge]
  ext z
  change z ∈ LinearMap.range _ ↔ z ∈ (monodromyInvariants P' s).map (fiberStalkMap f s F k).hom
  rw [LinearMap.mem_range, Submodule.mem_map]
  constructor
  · rintro ⟨a, rfl⟩
    let b := (ordinaryContinuousPullback ℚ C.inclusion.analyticMap k ≫
      lerayEdge ℚ f.analyticMap k) a
    let v := globalSectionsToInvariants P' s b
    refine ⟨v.val, v.property, ?_⟩
    change (familyEvaluation f s F k) b = _
    exact heval a
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨b, hb⟩ := hbij.2 ⟨v, hv⟩
    obtain ⟨a, ha⟩ := theorem_4_23 Q f P C k b
    refine ⟨a, (heval a).symm.trans ?_⟩
    change (ordinaryContinuousPullback ℚ C.inclusion.analyticMap k ≫
      lerayEdge ℚ f.analyticMap k) a = b at ha
    rw [ha]
    change (fiberStalkMap f s F k).hom ((globalSectionsToInvariants P' s b).val) = _
    rw [hb]

/-- Fixed classes form a pure Hodge structure, on the actual global-section
module. Both restriction from the compactification and evaluation in every
smooth projective fiber are the specified ordinary maps. -/
theorem fixedPart_pure_hodge {V U : SmoothVariety} (Q : QuasiProjectiveSmooth U)
    (f : VarietyMorphism V U) (P : SmoothProjectiveMorphism f)
    (C : SmoothCompactification V) (k : ℤ) :
    ∃ H : FieldMixedHodgeCat ℚ,
    ∃ h : H.carrier=(localDirectImageCohomologySheaf ℚ f.analyticMap k).obj.obj (op ⊤),
      MHSHasPureWeight H.hodge k ∧
      (∃ a : varietyMHSCat C.ambient k ⟶ H,
        ModuleCat.ofHom a.linear ≫ eqToHom h =
          ordinaryContinuousPullback ℚ C.inclusion.analyticMap k ≫
            lerayEdge ℚ f.analyticMap k) ∧
      (∀ (s : U.analytic.space) (F : SmoothProjectiveFiber f s),
        ∃ a : H ⟶ varietyMHSCat F.fiber.variety k,
          ModuleCat.ofHom a.linear = eqToHom h ≫ familyEvaluation f s F k) := by sorry

theorem morphism_between_projective {X S : ProjectiveVariety}
    (f : VarietyMorphism X.variety S.variety) : Nonempty (ProjectiveMorphism f) := by
  let A := standardProjectiveVariety X.embedding.dimension
  let i := X.embedding.map
  have h : i.algebraic ≫ A.toBase = f.algebraic ≫ S.variety.toBase := i.over.trans f.over.symm
  let e := pullback.lift i.algebraic f.algebraic h
  letI : AlgebraicGeometry.IsSeparated S.variety.toBase := S.variety.separated
  letI : AlgebraicGeometry.IsClosedImmersion (e ≫ pullback.fst A.toBase S.variety.toBase) := by
    dsimp only [e]
    rw [pullback.lift_fst]
    exact X.embedding.closed
  refine ⟨⟨X.embedding.dimension, e, ?_, ?_⟩⟩
  · exact AlgebraicGeometry.IsClosedImmersion.of_comp e (pullback.fst A.toBase S.variety.toBase)
  · exact pullback.lift_snd _ _ _

/-- Theorem 4.24: f may have singular fibers. -/
theorem theorem_4_24 (X S : ProjectiveVariety)
    (hS : S.variety.analytic.dimension=1) (f : VarietyMorphism X.variety S.variety) :
    (∀ k : ℤ, Function.Surjective (lerayEdge ℚ f.analyticMap k).hom) ∧
      LerayDegeneratesE2 f.analyticMap := by sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
