import CodexAIGCContinuousClosedZeroCoefficient

/-! Degree-zero constant-germ kernel data is derived by shrinking genuine
representatives. This is the missing kernel step for constant-sheaf resolution. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
variable (R : Type) [CommRing R] {M : Type} [TopologicalSpace M]

abbrev continuousConstantCoefficientPresheaf : TopCat.Presheaf (ModuleCat.{0} R) (TopCat.of M) :=
  (Functor.const (Opens M)ᵒᵖ).obj (ModuleCat.of R R)

 def continuousConstantStalkMap (x : M) :
    (continuousConstantCoefficientPresheaf R (M := M)).stalk x ⟶
      (continuousCochainDegreePresheaf R (M := M) 0).stalk x :=
  (TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat R) x).map
    (continuousConstantPresheafAugmentation R)

lemma continuousConstantStalkMap_germ (U : Opens M) (x : M) (hx : x ∈ U) (r : R) :
    continuousConstantStalkMap R x
      ((continuousConstantCoefficientPresheaf R (M := M)).germ U x hx r) =
      (continuousCochainDegreePresheaf R 0).germ U x hx
        (continuousConstantZeroCochain R (TopCat.of U) r) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply (X := TopCat.of M) U x hx
    (continuousConstantPresheafAugmentation R) r

lemma continuousConstantStalkMap_range_kernel (hLC : LocallyContractibleSpace M) (x : M)
    (a : (continuousCochainDegreePresheaf R (M := M) 0).stalk x)
    (ha : continuousCochainStalkDifferential R 0 x a = 0) :
    ∃ b : (continuousConstantCoefficientPresheaf R (M := M)).stalk x,
      continuousConstantStalkMap R x b = a := by
  obtain ⟨U,hxU,φ,hφ⟩ := (continuousCochainDegreePresheaf R 0).exists_germ_eq a
  have hz : (continuousCochainDegreePresheaf R 1).germ U x hxU
      ((((continuousOpenCochainPresheaf R M).obj (op U)).d 0 1) φ) =
      (continuousCochainDegreePresheaf R 1).germ U x hxU 0 := by
    rw [←continuousCochainStalkDifferential_germ,hφ,ha,map_zero]
  obtain ⟨W,hxW,iWU,jWU,heq⟩ :=
    (continuousCochainDegreePresheaf R 1).germ_eq x hxU hxU _ _ hz
  let c := (continuousOpenCochainPresheaf R M).map iWU.op
  let φW := (c.f 0) φ
  have hW : (((continuousOpenCochainPresheaf R M).obj (op W)).d 0 1) φW = 0 := by
    have h := ConcreteCategory.congr_hom (c.comm 0 1) φ
    have he : (c.f 1) ((((continuousOpenCochainPresheaf R M).obj (op U)).d 0 1) φ) = 0 := by
      change (c.f 1) ((((continuousOpenCochainPresheaf R M).obj (op U)).d 0 1) φ) =
        (((continuousOpenCochainPresheaf R M).map jWU.op).f 1) 0 at heq
      simpa only [map_zero] using heq
    change (((continuousOpenCochainPresheaf R M).obj (op W)).d 0 1) ((c.f 0) φ) =
      (c.f 1) ((((continuousOpenCochainPresheaf R M).obj (op U)).d 0 1) φ) at h
    exact h.trans he
  obtain ⟨V,hVU,hxV,r,hr⟩ := locallyContractible_closed_zero_cochain_coefficient R hLC W x hxW φW hW
  refine ⟨(continuousConstantCoefficientPresheaf R (M := M)).germ V x hxV r,?_⟩
  rw [continuousConstantStalkMap_germ,←hr]
  calc
    _ = (continuousCochainDegreePresheaf R 0).germ W x hxW φW :=
      (continuousCochainDegreePresheaf R 0).germ_res_apply (homOfLE hVU) x hxV φW
    _ = (continuousCochainDegreePresheaf R 0).germ U x hxU φ :=
      (continuousCochainDegreePresheaf R 0).germ_res_apply iWU x hxW φ
    _ = a := hφ

lemma continuousConstantZeroCochain_injective (X : TopCat.{0}) (x : X) :
    Function.Injective (continuousConstantZeroCochain R X) := by
  intro r s hrs
  let σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk 0)) :=
    (TopCat.toSSetObjEquiv X _).symm (ContinuousMap.const _ x)
  have he := ConcreteCategory.congr_hom (continuousChainAugmentation_generator R X σ) (1 : R)
  have h := LinearMap.congr_fun hrs (((TopCat.toSSet.obj X).ιChainComplex
    (R := ModuleCat.of R R) σ) 1)
  change r • (continuousChainAugmentation R X) _ = s • (continuousChainAugmentation R X) _ at h
  change (continuousChainAugmentation R X)
    (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of R R) σ) 1) = 1 at he
  simpa only [he,smul_eq_mul,mul_one] using h

lemma continuousConstantStalkMap_injective (x : M) :
    Function.Injective (continuousConstantStalkMap R x) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro b hb
  change continuousConstantStalkMap R x b = 0 at hb
  obtain ⟨U,hxU,r,hr⟩ := (continuousConstantCoefficientPresheaf R (M := M)).exists_germ_eq b
  have hz : (continuousCochainDegreePresheaf R 0).germ U x hxU
      (continuousConstantZeroCochain R (TopCat.of U) r) =
      (continuousCochainDegreePresheaf R 0).germ U x hxU 0 := by
    rw [←continuousConstantStalkMap_germ,hr]
    simpa only [map_zero] using hb
  obtain ⟨W,hxW,iWU,jWU,heq⟩ :=
    (continuousCochainDegreePresheaf R 0).germ_eq x hxU hxU _ _ hz
  have hzero : continuousConstantZeroCochain R (TopCat.of W) r = 0 := by
    change (((continuousCochainFunctor R).map
      (TopCat.ofHom (ContinuousMap.inclusion (leOfHom iWU))).op).f 0)
        (continuousConstantZeroCochain R (TopCat.of U) r) =
      (((continuousCochainFunctor R).map
        (TopCat.ofHom (ContinuousMap.inclusion (leOfHom jWU))).op).f 0) 0 at heq
    rw [map_zero] at heq
    exact (continuousConstantZeroCochain_pullback R
      (TopCat.ofHom (ContinuousMap.inclusion (leOfHom iWU))) r).symm.trans heq
  have hr0 : r = 0 := continuousConstantZeroCochain_injective R (TopCat.of W) ⟨x,hxW⟩
    (hzero.trans (map_zero _).symm)
  change b = 0
  rw [←hr,hr0,map_zero]
end CodexAIGC.MixedHodge.ContinuousSingular

