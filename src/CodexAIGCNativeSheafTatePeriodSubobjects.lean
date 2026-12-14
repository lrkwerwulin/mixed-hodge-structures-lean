import CodexAIGCNativeSheafTatePeriod
import Mathlib.CategoryTheory.Subobject.Basic

/-! Prepared: literal period automorphisms preserve every genuine complex
module subsheaf. This is proved from naturality of the scalar action, not
assumed as filtered compatibility. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.NativeSheafTatePeriod
open CategoryTheory

variable {A : Type*} [Category A]

theorem naturalAutomorphism_subobject (e : 𝟭 A ≅ 𝟭 A) {B : A} (P : Subobject B) :
    (Subobject.map (e.app B).hom).obj P = P := by
  calc
    _ = (Subobject.map (e.app B).hom).obj (Subobject.mk P.arrow) := by rw [Subobject.mk_arrow]
    _ = Subobject.mk (P.arrow ≫ (e.app B).hom) := Subobject.map_mk _ _
    _ = Subobject.mk P.arrow :=
      Subobject.mk_eq_mk_of_comm _ _ (e.app (P : A)) (e.hom.naturality P.arrow).symm
    _ = P := Subobject.mk_arrow P

local instance periodSheafMono (X : TopCat) (k : ℤ) (S : SheafCategory X) :
    Mono ((sheafNatIso X k).app S).hom where
  right_cancellation g h w := by
    have hw := congrArg (fun t => t ≫ ((sheafNatIso X k).app S).inv) w
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hw
theorem sheafIso_subobject (X : TopCat) (k : ℤ) {S : SheafCategory X} (P : Subobject S) :
    (Subobject.map ((sheafNatIso X k).app S).hom).obj P = P :=
  naturalAutomorphism_subobject (sheafNatIso X k) P

end CodexAIGC.MixedHodge.NativeSheafTatePeriod