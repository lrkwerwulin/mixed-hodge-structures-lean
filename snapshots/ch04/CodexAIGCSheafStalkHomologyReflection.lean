import CodexAIGCSheafFilteredQuasiIsoDetection
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.SheafStalkHomologyReflection

open MixedHodge MixedHodge.NativeModuleSheaves
variable {R : Type} [CommRing R] {T : TopCat} {ι : Type} {c : ComplexShape ι}

/-- A stalkwise proof for the actual induced homology map reflects to the
original sheaf map; all conjugating isomorphisms are canonical. -/
theorem isIso_of_stalks {K L : HomologicalComplex (ModuleSheaf R T) c}
    (f : K ⟶ L) (n : ι)
    (h : ∀ x : T, IsIso (homologyMap
      (((SheafFilteredQuasiIsoDetection.stalk R T x).mapHomologicalComplex c).map f) n)) :
    IsIso (homologyMap f n) := by
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso (homologyMap f n)).2
  intro x
  let F := SheafFilteredQuasiIsoDetection.stalk R T x
  let H := F.mapHomologicalComplex c
  let eK := mappedCohomologyIso F K n
  let eL := mappedCohomologyIso F L n
  change IsIso (F.map (homologyMap f n))
  letI : IsIso (homologyMap (H.map f) n) := h x
  have he : F.map (homologyMap f n) =
      eK.inv ≫ homologyMap (H.map f) n ≫ eL.hom := by
    apply (cancel_epi eK.hom).mp
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact (mappedCohomologyIso_naturality F f n).symm
  rw [he]
  infer_instance

end CodexAIGC.SheafStalkHomologyReflection

#print axioms CodexAIGC.SheafStalkHomologyReflection.isIso_of_stalks
