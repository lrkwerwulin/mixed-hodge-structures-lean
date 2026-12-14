import CodexAIGCSec02ResidueWeightSheafCover
import Mathlib.Topology.Sheaves.LocallySurjective

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace CodexAIGC.Sec02ResidueWeightSheafSections

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open MixedHodge.NativeSheafFilteredComplexData

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

abbrev WeightTerm (m : ℤ) (n : ℤ) :=
  (logWeightSubcomplex D m : Complex ℂ X.space).X n

abbrev Cover (p : ℕ) (m : ℤ) :=
  logWeightSheaf D p m ⟶ WeightTerm D m (p : ℤ)

def CoverLaw {p : ℕ} {m : ℤ} (c : Cover D p m) : Prop :=
  c ≫ (logWeightSubcomplex D m).arrow.f (p : ℤ) =
    logWeightSheafInclusion D p m ≫ (logarithmicTermIso D p).inv

def entry {p : ℕ} {m : ℤ} (c : Cover D p m) (V : Opens X.space)
    (a : logWeightSubmodule D V p m) : (WeightTerm D m (p : ℤ)).obj.obj (op V) :=
  (c.hom.app (op V)).hom
    (((toSheafify (Opens.grothendieckTopology X.space) (logWeightPresheaf D p m)).app (op V)).hom a)

private theorem weightUnit_image {p : ℕ} {m : ℤ} (V : Opens X.space)
    (a : logWeightSubmodule D V p m) :
    ((logWeightSheafInclusion D p m).hom.app (op V)).hom
      (((toSheafify (Opens.grothendieckTopology X.space) (logWeightPresheaf D p m)).app
        (op V)).hom a) = ((logSectionUnit D p).app (op V)).hom a.val := by
  let k : logWeightPresheaf D p m ⟶ logFormPresheaf D p :=
    { app := fun U => ModuleCat.ofHom (logWeightSubmodule D U.unop p m).subtype
      naturality := by
        intro U W f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro b
        rfl }
  let adj := sheafificationAdjunction (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  exact congrArg (fun u => (u.app (op V)).hom a) (adj.unit.naturality k).symm

theorem entry_image {p : ℕ} {m : ℤ} (c : Cover D p m) (hc : CoverLaw D c)
    (V : Opens X.space) (a : logWeightSubmodule D V p m) :
    (((logWeightSubcomplex D m).arrow.f (p : ℤ)).hom.app (op V)).hom (entry D c V a) =
      ((logarithmicTermIso D p).inv.hom.app (op V)).hom
        (((logSectionUnit D p).app (op V)).hom a.val) := by
  let t := ((toSheafify (Opens.grothendieckTopology X.space) (logWeightPresheaf D p m)).app
    (op V)).hom a
  have h := congrArg (fun f => (f.hom.app (op V)).hom t) hc
  change _ = ((logarithmicTermIso D p).inv.hom.app (op V)).hom
    (((logWeightSheafInclusion D p m).hom.app (op V)).hom t) at h
  exact h.trans (congrArg _ (weightUnit_image D V a))

theorem exists_cover (p : ℕ) (m : ℤ) : ∃ c : Cover D p m, Epi c ∧ CoverLaw D c :=
  Sec02ResidueWeightSheafCover.exists_epi_cover D m p

/-- Each section of the original weight term is locally the image of an
actual weighted logarithmic section. -/
theorem locally_entry {p : ℕ} {m : ℤ} (c : Cover D p m) [Epi c]
    (V : Opens X.space) (b : (WeightTerm D m (p : ℤ)).obj.obj (op V))
    (x : X.space) (hx : x ∈ V) :
    ∃ (U : Opens X.space) (hUV : U ≤ V), x ∈ U ∧
      ∃ a : logWeightSubmodule D U p m, entry D c U a =
        (((WeightTerm D m (p : ℤ)).obj.map (homOfLE hUV).op)).hom b := by
  let P := logWeightPresheaf D p m
  let J := Opens.grothendieckTopology X.space
  let u := toSheafify J P
  haveI : Presheaf.IsLocallySurjective J c.hom :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi c).mpr inferInstance
  haveI : Presheaf.IsLocallySurjective J u := inferInstance
  have hsurj : Presheaf.IsLocallySurjective J (u ≫ c.hom) := inferInstance
  obtain ⟨U, hUV, ⟨a, ha⟩, hxU⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff (u ≫ c.hom)).mp hsurj V b x hx
  exact ⟨U, hUV, hxU, a, ha⟩

theorem entry_lower {p m : ℕ}
    (c : Cover D p (m : ℤ)) (hc : CoverLaw D c)
    (c₀ : Cover D p ((m : ℤ) - 1)) (hc₀ : CoverLaw D c₀)
    (V : Opens X.space) (a : logWeightSubmodule D V p m)
    (ha : LogWeightMembership D V p ((m : ℤ) - 1) a.val) :
    ((((logWeight D).gradedInclusion m).f (p : ℤ)).hom.app (op V)).hom
      (entry D c₀ V ⟨a.val, ha⟩) = entry D c V a := by
  let i := (logWeightSubcomplex D m).arrow.f (p : ℤ)
  let F := sheafToPresheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
  haveI : Mono i := inferInstance
  have hm : Mono (F.map i) := inferInstance
  apply (ModuleCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app (F.map i)).mp hm (op V))
  let g := (logWeight D).gradedInclusion (m : ℤ)
  have hg : g ≫ (logWeightSubcomplex D m).arrow = (logWeightSubcomplex D ((m : ℤ) - 1)).arrow :=
    Subobject.ofLE_arrow _
  have h := congrArg (fun f : (logWeightSubcomplex D ((m : ℤ) - 1) : Complex ℂ X.space) ⟶
    logarithmicDeRham D => ((f.f (p : ℤ)).hom.app (op V)).hom (entry D c₀ V ⟨a.val, ha⟩)) hg
  exact h.trans ((entry_image D c₀ hc₀ V ⟨a.val, ha⟩).trans (entry_image D c hc V a).symm)

#print axioms entry_image
#print axioms locally_entry
#print axioms entry_lower

end CodexAIGC.Sec02ResidueWeightSheafSections
