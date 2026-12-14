import CodexAIGCContinuousLocallyContractibleCochains
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-! Actual positive exactness of continuous cochain germs, using native
filtered-colimit representatives and the constructed local primitives. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
variable (R : Type) [CommRing R] {M : Type} [TopologicalSpace M]

local instance continuousModuleForget₂_filteredColimits :
    PreservesFilteredColimitsOfSize.{0,0} (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}) where
  preserves_filtered_colimits _ _ _ :=
    { preservesColimit := fun {F} =>
        preservesColimit_of_preserves_colimit_cocone
          (ModuleCat.FilteredColimits.colimitCoconeIsColimit F)
          (AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit
            (F ⋙ forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})) }

local instance continuousModuleForget_filteredColimits :
    PreservesFilteredColimitsOfSize.{0,0} (forget (ModuleCat.{0} R)) :=
  Limits.comp_preservesFilteredColimits
    (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}) (forget AddCommGrpCat.{0})

 def continuousCochainDegreePresheaf (n : ℕ) : TopCat.Presheaf (ModuleCat.{0} R) (TopCat.of M) :=
  continuousOpenCochainPresheaf R M ⋙ HomologicalComplex.eval _ _ n

def continuousCochainPresheafDifferential (n : ℕ) :
    continuousCochainDegreePresheaf R (M := M) n ⟶
      continuousCochainDegreePresheaf R (M := M) (n+1) where
  app U := ((continuousOpenCochainPresheaf R M).obj U).d n (n+1)
  naturality _ _ f := ((continuousOpenCochainPresheaf R M).map f).comm n (n+1)

 def continuousCochainStalkDifferential (n : ℕ) (x : M) :
    (continuousCochainDegreePresheaf R (M := M) n).stalk x ⟶
      (continuousCochainDegreePresheaf R (M := M) (n+1)).stalk x :=
  (TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat R) x).map
    (continuousCochainPresheafDifferential R n)

lemma continuousCochainStalkDifferential_germ (n : ℕ) (U : Opens M) (x : M) (hx : x ∈ U)
    (φ : ((continuousOpenCochainPresheaf R M).obj (op U)).X n) :
    continuousCochainStalkDifferential R n x
      ((continuousCochainDegreePresheaf R n).germ U x hx φ) =
      (continuousCochainDegreePresheaf R (n+1)).germ U x hx
        ((((continuousOpenCochainPresheaf R M).obj (op U)).d n (n+1)) φ) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply (X := TopCat.of M) U x hx
    (continuousCochainPresheafDifferential R n) φ

lemma continuousCochainStalk_closed_has_primitive (hLC : LocallyContractibleSpace M)
    (n : ℕ) (x : M) (a : (continuousCochainDegreePresheaf R (M := M) (n+1)).stalk x)
    (ha : continuousCochainStalkDifferential R (n+1) x a = 0) :
    ∃ b : (continuousCochainDegreePresheaf R (M := M) n).stalk x,
      continuousCochainStalkDifferential R n x b = a := by
  obtain ⟨U,hxU,φ,hφ⟩ := (continuousCochainDegreePresheaf R (n+1)).exists_germ_eq a
  have hz : (continuousCochainDegreePresheaf R (n+2)).germ U x hxU
      ((((continuousOpenCochainPresheaf R M).obj (op U)).d (n+1) (n+2)) φ) =
      (continuousCochainDegreePresheaf R (n+2)).germ U x hxU 0 := by
    rw [←continuousCochainStalkDifferential_germ,hφ,ha,map_zero]
  obtain ⟨W,hxW,iWU,jWU,heq⟩ :=
    (continuousCochainDegreePresheaf R (n+2)).germ_eq x hxU hxU _ _ hz
  let c := (continuousOpenCochainPresheaf R M).map iWU.op
  let φW := (c.f (n+1)) φ
  have hW : (((continuousOpenCochainPresheaf R M).obj (op W)).d (n+1) (n+2)) φW = 0 := by
    have h := ConcreteCategory.congr_hom (c.comm (n+1) (n+2)) φ
    have he : (c.f (n+2))
      ((((continuousOpenCochainPresheaf R M).obj (op U)).d (n+1) (n+2)) φ) = 0 := by
      change (c.f (n+2))
        ((((continuousOpenCochainPresheaf R M).obj (op U)).d (n+1) (n+2)) φ) =
        (((continuousOpenCochainPresheaf R M).map jWU.op).f (n+2)) 0 at heq
      simpa only [map_zero] using heq
    change (((continuousOpenCochainPresheaf R M).obj (op W)).d (n+1) (n+2))
      ((c.f (n+1)) φ) = (c.f (n+2))
        ((((continuousOpenCochainPresheaf R M).obj (op U)).d (n+1) (n+2)) φ) at h
    exact h.trans he
  obtain ⟨V,hVU,hxV,β,hβ⟩ := locallyContractible_positive_cocycle_locally_exact R hLC W x hxW n φW hW
  refine ⟨(continuousCochainDegreePresheaf R n).germ V x hxV β,?_⟩
  rw [continuousCochainStalkDifferential_germ,hβ]
  calc
    _ = (continuousCochainDegreePresheaf R (n+1)).germ W x hxW φW :=
      (continuousCochainDegreePresheaf R (n+1)).germ_res_apply (homOfLE hVU) x hxV φW
    _ = (continuousCochainDegreePresheaf R (n+1)).germ U x hxU φ :=
      (continuousCochainDegreePresheaf R (n+1)).germ_res_apply iWU x hxW φ
    _ = a := hφ
end CodexAIGC.MixedHodge.ContinuousSingular


