import CodexAIGCRingCochainCoefficient
import CodexAIGCContinuousCochainSheafAugmentation
import CodexAIGCNativeSheafCoefficientComplexFunctors
import CodexAIGCPetersSteenbrinkCh04CoefficientCohomology

/-! The actual singular cochain coefficient map lifts through sheafification.
Its normalization at the constant augmentation uses the original Chapter IV
constant-coefficient map. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.RingCochainCoefficient

open CategoryTheory HomologicalComplex Opposite TopologicalSpace
open MixedHodge.ContinuousSingular MixedHodge.NativeSingularCochains
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
variable (M : Type) [TopologicalSpace M]

private abbrev T := TopCat.of M

local instance : (restrict (T M) f).PreservesZeroMorphisms := by
  letI : (restrict (T M) f).Additive := restrict_additive (T M) f
  infer_instance

private abbrev Q (A : Type) [CommRing A] :=
  continuousCochainPresheafComplex A M

private abbrev L (A : Type) [CommRing A] :=
  continuousCochainSheafComplex A M

private abbrev resP :=
  (Functor.whiskeringRight (Opens (T M))ᵒᵖ (ModuleCat S) (ModuleCat R)).obj (restriction f)

def presheafDegree (n : ℕ) : (Q M R).X n ⟶ (resP f M).obj ((Q M S).X n) where
  app U := ((singular f).app ((Opens.toTopCat (T M)).op.obj U)).f n
  naturality := by
    intro U V g
    exact congrArg (fun h => h.f n)
      ((singular f).naturality ((Opens.toTopCat (T M)).op.map g))

theorem presheafDegree_comm (i j : ℕ) :
    presheafDegree f M i ≫ (resP f M).map ((Q M S).d i j) =
      (Q M R).d i j ≫ presheafDegree f M j := by
  apply NatTrans.ext
  funext U
  exact ((singular f).app ((Opens.toTopCat (T M)).op.obj U)).comm i j

private abbrev a (A : Type) [CommRing A] :=
  sheafificationAdjunction (Opens.grothendieckTopology (T M)) (ModuleCat A)

private def η (A : Type) [CommRing A] (n : ℕ) :
    (Q M A).X n ⟶ ((L M A).X n).obj :=
  (a M A).unit.app ((Q M A).X n)

private theorem eta_d (A : Type) [CommRing A] (i j : ℕ) :
    (Q M A).d i j ≫ η M A j =
      η M A i ≫ ((L M A).d i j).hom :=
  (a M A).unit.naturality ((Q M A).d i j)

private theorem eq_of_unit_comp
    (P : TopCat.Presheaf (ModuleCat R) (T M)) (A : ModuleSheaf R (T M))
    {v w : (presheafToSheaf (Opens.grothendieckTopology (T M)) (ModuleCat R)).obj P ⟶ A}
    (h : (a M R).unit.app P ≫ v.hom = (a M R).unit.app P ≫ w.hom) : v = w :=
  ((a M R).homEquiv P A).injective (by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    exact h)

def sheafDegree (n : ℕ) :
    (L M R).X n ⟶ (restrict (T M) f).obj ((L M S).X n) :=
  ((a M R).homEquiv ((Q M R).X n) ((restrict (T M) f).obj ((L M S).X n))).symm
    (presheafDegree f M n ≫ (resP f M).map (η M S n))

theorem sheafDegree_unit (n : ℕ) :
    η M R n ≫ (sheafDegree f M n).hom =
      presheafDegree f M n ≫ (resP f M).map (η M S n) := by
  have h := ((a M R).homEquiv ((Q M R).X n)
    ((restrict (T M) f).obj ((L M S).X n))).apply_symm_apply
      (presheafDegree f M n ≫ (resP f M).map (η M S n))
  rw [Adjunction.homEquiv_unit] at h
  exact h

def sheafMap : L M R ⟶ ((restrict (T M) f).mapHomologicalComplex (.up ℕ)).obj (L M S) :=
  CochainComplex.ofHom (sheafDegree f M) (by
    intro n
    apply eq_of_unit_comp M ((Q M R).X n)
    change η M R n ≫
        ((sheafDegree f M n).hom ≫ (resP f M).map ((L M S).d n (n+1)).hom) =
      η M R n ≫ (((L M R).d n (n+1)).hom ≫ (sheafDegree f M (n+1)).hom)
    rw [← Category.assoc, sheafDegree_unit, Category.assoc, ← Functor.map_comp, ← eta_d]
    simp only [Functor.map_comp, ← Category.assoc]
    rw [presheafDegree_comm, Category.assoc, ← sheafDegree_unit, ← Category.assoc, eta_d])

private def constantPresheafMap :
    (Functor.const (Opens (T M))ᵒᵖ).obj (ModuleCat.of R R) ⟶
      (resP f M).obj ((Functor.const (Opens (T M))ᵒᵖ).obj (ModuleCat.of S S)) where
  app _ := ModuleCat.ofHom (X := ModuleCat.of R R)
    (Y := (restriction f).obj (ModuleCat.of S S)) {
    toFun := fun r => f r
    map_add' := map_add f
    map_smul' := fun r x => map_mul f r x }
  naturality := by
    intro U V g
    simp

private theorem constantCoefficient_unit :
    constantSectionUnit R (T M) ≫ (constantCoefficient (T M) f).hom =
      constantPresheafMap f M ≫ (resP f M).map (constantSectionUnit S (T M)) := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change ((constantCoefficient (T M) f).hom.app U).hom
      (((constantSectionUnit R (T M)).app U).hom r) =
    ((constantSectionUnit S (T M)).app U).hom (f r)
  exact (Classical.choose_spec (exists_constantCoefficient (T M) f)).1 U.unop r

private lemma constant_eval (A : Type) [CommRing A] (Y : TopCat.{0})
    (x : (TopCat.toSSet.obj Y).obj (op (SimplexCategory.mk 0))) (r : A) :
    (show Module.Dual A (((continuousChainFunctor A).obj Y).X 0) from
      continuousConstantZeroCochain A Y r) (simplexGenerator (TopCat.toSSet.obj Y) 0 x) = r := by
  have hx := ConcreteCategory.congr_hom (continuousChainAugmentation_generator A Y x) (1 : A)
  change (continuousChainAugmentation A Y).hom (simplexGenerator (TopCat.toSSet.obj Y) 0 x) = 1 at hx
  change (r • (continuousChainAugmentation A Y).hom) _ = r
  rw [LinearMap.smul_apply, hx, smul_eq_mul, mul_one]

private theorem presheafConstant_square :
    continuousConstantPresheafAugmentation R (M := M) ≫ presheafDegree f M 0 =
      constantPresheafMap f M ≫ (resP f M).map (continuousConstantPresheafAugmentation S) := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  let Y := TopCat.of (U.unop : Opens M)
  apply simplicialCochain_ext (TopCat.toSSet.obj Y) 0
  intro x
  change asTargetDual f (TopCat.toSSet.obj Y) 0
      ((atDegree f (TopCat.toSSet.obj Y) 0).hom (continuousConstantZeroCochain R Y r))
        (simplexGenerator (TopCat.toSSet.obj Y) 0 x) =
    (show Module.Dual S (((continuousChainFunctor S).obj Y).X 0) from
      continuousConstantZeroCochain S Y (f r)) (simplexGenerator (TopCat.toSSet.obj Y) 0 x)
  rw [atDegree_on_simplex]
  exact (congrArg f (constant_eval R Y x r)).trans (constant_eval S Y x (f r)).symm

private theorem eta_constant (A : Type) [CommRing A] :
    constantSectionUnit A (T M) ≫ (continuousConstantSheafAugmentationZero A M).hom =
      continuousConstantPresheafAugmentation A ≫ η M A 0 :=
  ((a M A).unit.naturality (continuousConstantPresheafAugmentation A)).symm

/-- The actual augmentation by constants commutes with coefficient change. -/
theorem constantSheaf_square :
    continuousConstantSheafAugmentationZero R M ≫ sheafDegree f M 0 =
      constantCoefficient (T M) f ≫ (restrict (T M) f).map
        (continuousConstantSheafAugmentationZero S M) := by
  apply eq_of_unit_comp M ((Functor.const (Opens (T M))ᵒᵖ).obj (ModuleCat.of R R))
  change constantSectionUnit R (T M) ≫
      ((continuousConstantSheafAugmentationZero R M).hom ≫ (sheafDegree f M 0).hom) =
    constantSectionUnit R (T M) ≫
      ((constantCoefficient (T M) f).hom ≫
        (resP f M).map (continuousConstantSheafAugmentationZero S M).hom)
  let aR := continuousConstantPresheafAugmentation R (M := M)
  let aS := continuousConstantPresheafAugmentation S (M := M)
  let v := (sheafDegree f M 0).hom
  let V := resP f M
  let c := constantPresheafMap f M
  calc
    _ = aR ≫ η M R 0 ≫ v := by
      rw [← Category.assoc, eta_constant, Category.assoc]
    _ = aR ≫ (presheafDegree f M 0 ≫ V.map (η M S 0)) :=
      congrArg (fun z => aR ≫ z) (sheafDegree_unit f M 0)
    _ = c ≫ V.map (aS ≫ η M S 0) := by
      rw [← Category.assoc, presheafConstant_square, Category.assoc, ← Functor.map_comp]
    _ = c ≫ V.map (constantSectionUnit S (T M) ≫
        (continuousConstantSheafAugmentationZero S M).hom) :=
      congrArg (fun z => c ≫ V.map z) (eta_constant M S).symm
    _ = _ := by rw [Functor.map_comp, ← Category.assoc, ← constantCoefficient_unit,
      Category.assoc]

end CodexAIGC.RingCochainCoefficient

#print axioms CodexAIGC.RingCochainCoefficient.sheafMap
#print axioms CodexAIGC.RingCochainCoefficient.constantSheaf_square


#print axioms CodexAIGC.RingCochainCoefficient.presheafDegree_comm

#print axioms CodexAIGC.RingCochainCoefficient.sheafDegree_unit
