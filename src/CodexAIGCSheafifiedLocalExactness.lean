import CodexAIGCSheafPullbackStalk
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Algebra.Homology.ShortComplex.Abelian

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace CodexAIGC.SheafifiedLocalExactness
variable (R : Type) [CommRing R] (T : TopCat.{0})

def sheafify : ((Opens T)ᵒᵖ ⥤ ModuleCat.{0} R) ⥤ TopCat.Sheaf (ModuleCat.{0} R) T :=
  presheafToSheaf (Opens.grothendieckTopology T) (ModuleCat R)

instance finiteLimits : PreservesFiniteLimits (sheafify R T) := by
  letI : PreservesFiniteLimits (plusPlusSheaf (Opens.grothendieckTopology T) (ModuleCat R)) := by
    apply preservesFiniteLimits_presheafToSheaf
  exact preservesFiniteLimits_of_natIso
    (plusPlusSheafIsoPresheafToSheaf (Opens.grothendieckTopology T) (ModuleCat R))

instance additive : (sheafify R T).Additive :=
  Functor.additive_of_preserves_binary_products _

theorem kernel_comparison_i {P Q : (Opens T)ᵒᵖ ⥤ ModuleCat.{0} R} (d : P ⟶ Q) :
    (PreservesKernel.iso (sheafify R T) d).hom ≫ kernel.ι ((sheafify R T).map d) =
      (sheafify R T).map (kernel.ι d) := by
  let F := sheafify R T
  let e := PreservesKernel.iso F d
  have h := congrArg (fun u => e.hom ≫ u) (PreservesKernel.iso_inv_ι F d)
  change e.hom ≫ (e.inv ≫ F.map (kernel.ι d)) = e.hom ≫ kernel.ι (F.map d) at h
  have h' : F.map (kernel.ι d) = e.hom ≫ kernel.ι (F.map d) := by
    simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] using h
  exact h'.symm

theorem kernel_lift_comparison {A P Q : (Opens T)ᵒᵖ ⥤ ModuleCat.{0} R}
    (u : A ⟶ P) (d : P ⟶ Q) (hu : u ≫ d = 0) :
    (sheafify R T).map (kernel.lift d u hu) ≫ (PreservesKernel.iso (sheafify R T) d).hom =
      kernel.lift ((sheafify R T).map d) ((sheafify R T).map u) (by
        rw [← (sheafify R T).map_comp, hu, (sheafify R T).map_zero]) := by
  apply (cancel_mono (kernel.ι ((sheafify R T).map d))).mp
  rw [Category.assoc, kernel_comparison_i, ← (sheafify R T).map_comp,
    kernel.lift_ι, kernel.lift_ι]

theorem exact_of_local_preimages {A P Q : (Opens T)ᵒᵖ ⥤ ModuleCat.{0} R}
    (u : A ⟶ P) (d : P ⟶ Q) (hu : u ≫ d = 0)
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology T) (kernel.lift d u hu)] :
    (ShortComplex.mk ((sheafify R T).map u) ((sheafify R T).map d) (by
      rw [← (sheafify R T).map_comp, hu, (sheafify R T).map_zero])).Exact := by
  let F := sheafify R T
  let k := kernel.lift d u hu
  letI : Sheaf.IsLocallySurjective (F.map k) :=
    (Presheaf.isLocallySurjective_presheafToSheaf_map_iff (Opens.grothendieckTopology T) k).mpr inferInstance
  letI : Epi (F.map k) := Sheaf.epi_of_isLocallySurjective _
  apply (ShortComplex.exact_iff_epi_kernel_lift _).mpr
  rw [← kernel_lift_comparison R T u d hu]
  infer_instance

def kernel_of_local_bijectivity {A P Q : (Opens T)ᵒᵖ ⥤ ModuleCat.{0} R}
    (u : A ⟶ P) (d : P ⟶ Q) (hu : u ≫ d = 0)
    [Presheaf.IsLocallyInjective (Opens.grothendieckTopology T) (kernel.lift d u hu)]
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology T) (kernel.lift d u hu)] :
    IsLimit (KernelFork.ofι ((sheafify R T).map u) (by
      rw [← (sheafify R T).map_comp, hu, (sheafify R T).map_zero])) := by
  let F := sheafify R T
  let k := kernel.lift d u hu
  letI : IsIso (F.map k) :=
    ((Opens.grothendieckTopology T).W_iff k).mp
      ((Opens.grothendieckTopology T).W_of_isLocallyBijective k)
  let e := asIso (F.map k) ≪≫ PreservesKernel.iso F d
  have he : e.hom ≫ kernel.ι (F.map d) = F.map u := by
    dsimp only [e, Iso.trans_hom, asIso_hom]
    rw [Category.assoc, kernel_comparison_i, ← F.map_comp, kernel.lift_ι]
  letI : Mono (F.map u) := by
    rw [← he]
    infer_instance
  apply KernelFork.IsLimit.ofι'
  intro Z v hv
  refine ⟨kernel.lift (F.map d) v hv ≫ e.inv, ?_⟩
  rw [← he, Category.assoc, Iso.inv_hom_id_assoc, kernel.lift_ι]

end CodexAIGC.SheafifiedLocalExactness
