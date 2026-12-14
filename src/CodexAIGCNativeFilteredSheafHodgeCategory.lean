import CodexAIGCNativeGeneralSheafHodgeMorphisms
import CodexAIGCNativeSheafFilteredMorphismData

/-! Actual: explicitly F-compatible HC morphisms form a
separate category. Forgetting them gives the literal raw 2.32(3) category;
no missing F condition is silently imposed on that frozen raw category. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open CategoryTheory NativeSheafFilteredComplexData
variable (R : Subring ℝ) [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (X : TopCat) (m : ℤ)

structure NativeFilteredSheafHodgeComplex where
  data : NativeGeneralSheafHodgeComplex R X m

namespace NativeFilteredSheafHodgeComplex
variable {R X m}
structure Hom (H G : NativeFilteredSheafHodgeComplex R X m) where
  raw : NativeGeneralSheafHodgeComplex.Hom H.data G.data
  filtered : SingleFilteredMap H.data.native G.data.native
  compatibility : filtered.chainMap = raw.native

namespace Hom
variable {H G J : NativeFilteredSheafHodgeComplex R X m}
def id (H : NativeFilteredSheafHodgeComplex R X m) : Hom H H where
  raw := NativeGeneralSheafHodgeComplex.Hom.id H.data
  filtered := SingleFilteredMap.id H.data.native
  compatibility := rfl
def comp (f : Hom H G) (g : Hom G J) : Hom H J where
  raw := f.raw.comp g.raw
  filtered := f.filtered.comp g.filtered
  compatibility := by
    change f.filtered.chainMap ≫ g.filtered.chainMap = f.raw.native ≫ g.raw.native
    rw [f.compatibility, g.compatibility]
@[ext] theorem ext {f g : Hom H G} (h : f.raw = g.raw) : f = g := by
  have hf : f.filtered = g.filtered := by
    apply SingleFilteredMap.ext
    rw [f.compatibility, g.compatibility, h]
  cases f; cases g; cases h; cases hf; rfl
end Hom

instance : Category (NativeFilteredSheafHodgeComplex R X m) where
  Hom := Hom
  id := Hom.id
  comp f g := f.comp g
  id_comp {H G} f := by
    apply Hom.ext
    exact @Category.id_comp (NativeGeneralSheafHodgeComplex R X m) inferInstance H.data G.data f.raw
  comp_id {H G} f := by
    apply Hom.ext
    exact @Category.comp_id (NativeGeneralSheafHodgeComplex R X m) inferInstance H.data G.data f.raw
  assoc {H G J K} f g h := by
    apply Hom.ext
    exact @Category.assoc (NativeGeneralSheafHodgeComplex R X m) inferInstance
      H.data G.data J.data K.data f.raw g.raw h.raw

def forget : NativeFilteredSheafHodgeComplex R X m ⥤ NativeGeneralSheafHodgeComplex R X m where
  obj H := H.data
  map f := f.raw
  map_id H := by change (Hom.id H).raw = _; rfl
  map_comp _ _ := rfl
end NativeFilteredSheafHodgeComplex
end CodexAIGC.MixedHodge
