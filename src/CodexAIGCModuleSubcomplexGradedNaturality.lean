import CodexAIGCModuleSubcomplexFiltrationMaps
import CodexAIGCModuleSubcomplexGradedQuotientDictionary
import CodexAIGCBoundedWeightedCochain

/-! Prepared, unverified: the actual range-graded projection is natural
for genuine layer arrows. Categorical quotient naturality is then forced
by the cokernel universal property, without a quotient square input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations
open CategoryTheory CategoryTheory.Limits HomologicalComplex
variable {K : Type} [Field K] {C D : CochainComplex (ModuleCat K) ℤ}
  (W : ℤ → Subobject C) (Z : ℤ → Subobject D) (hW : Monotone W) (hZ : Monotone Z)
  (bW : ∀ i : ℤ, ∃ a b : ℤ, IsZero ((W a : CochainComplex (ModuleCat K) ℤ).X i) ∧
    IsIso ((W b).arrow.f i))
  (bZ : ∀ i : ℤ, ∃ a b : ℤ, IsZero ((Z a : CochainComplex (ModuleCat K) ℤ).X i) ∧
    IsIso ((Z b).arrow.f i))
  (g : C ⟶ D) (layers : ∀ a, (W a : CochainComplex (ModuleCat K) ℤ) ⟶ Z a)
  (comm : ∀ a, layers a ≫ (Z a).arrow = (W a).arrow ≫ g)

def rangeWeightedMap : WeightedCochainComplex.Map (weighted W hW bW) (weighted Z hZ bZ) where
  chainMap := g
  weight_preserves i a := termRange_map_le_of_arrow_square (W a) (Z a) g (layers a) (comm a) i

lemma rangeWeightGradedProjection_naturality (a : ℤ) :
    rangeWeightGradedProjection W hW bW a ≫
      (rangeWeightedMap W Z hW hZ bW bZ g layers comm).weightGradedMap a =
    layers a ≫ rangeWeightGradedProjection Z hZ bZ a := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change gradedClass (termRange (Z a) i) (termRange (Z (a-1)) i)
      ⟨(g.f i).hom (((W a).arrow.f i).hom x), _⟩ =
    gradedClass (termRange (Z a) i) (termRange (Z (a-1)) i)
      ⟨((Z a).arrow.f i).hom ((layers a).f i |>.hom <| x), _⟩
  congr 1
  apply Subtype.ext
  exact (congrArg (fun m => (m.f i).hom x) (comm a)).symm

include g comm in
lemma rangeWeightedMap_layer_square (a : ℤ) :
    Subobject.ofLE (W (a-1)) (W a) (hW (by omega)) ≫ layers a =
      layers (a-1) ≫ Subobject.ofLE (Z (a-1)) (Z a) (hZ (by omega)) := by
  apply (cancel_mono (Z a).arrow).mp
  rw [Category.assoc, comm a, ← Category.assoc, Subobject.ofLE_arrow,
    Category.assoc, Subobject.ofLE_arrow, comm (a-1)]

def rangeCategoricalGradedMap (a : ℤ) :
    cokernel (Subobject.ofLE (W (a-1)) (W a) (hW (by omega))) ⟶
      cokernel (Subobject.ofLE (Z (a-1)) (Z a) (hZ (by omega))) :=
  cokernel.map _ _ (layers (a-1)) (layers a)
    (rangeWeightedMap_layer_square W Z hW hZ g layers comm a)

lemma categoricalRangeWeightGradedIso_naturality (a : ℤ) :
    (categoricalRangeWeightGradedIso W hW bW a).hom ≫
      (rangeWeightedMap W Z hW hZ bW bZ g layers comm).weightGradedMap a =
    rangeCategoricalGradedMap W Z hW hZ g layers comm a ≫
      (categoricalRangeWeightGradedIso Z hZ bZ a).hom := by
  apply (cancel_epi (cokernel.π
    (Subobject.ofLE (W (a-1)) (W a) (hW (by omega))))).mp
  rw [← Category.assoc, categoricalRangeWeightGradedIso_projection,
    ← Category.assoc, rangeCategoricalGradedMap, cokernel.map, cokernel.π_desc]
  exact (rangeWeightGradedProjection_naturality W Z hW hZ bW bZ g layers comm a).trans
    ((Category.assoc _ _ _).trans
      (congrArg (fun m => layers a ≫ m)
        (categoricalRangeWeightGradedIso_projection Z hZ bZ a))).symm

end CodexAIGC.MixedHodge.ModuleSubcomplexFiltrations
