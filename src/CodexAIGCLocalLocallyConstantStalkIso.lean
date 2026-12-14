import CodexAIGCLocalLocallyConstantStalkMaps

/-! The native stalk of the actual locally constant real presheaf is the
actual coefficient module. Germs are proved equal on genuine open sets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
universe u
variable {E : Type u} [NormedAddCommGroup E]

lemma locallyConstant_germ_eq_constant (U : Opens E) (x : E) (hx : x ∈ U)
    (f : LocallyConstant U ℝ) :
    (locallyConstantRealPresheaf (E := E)).germ U x hx f =
      (locallyConstantRealPresheaf (E := E)).Γgerm x
        (LocallyConstant.const (⊤ : Opens E) (f ⟨x, hx⟩)) := by
  obtain ⟨V, hVU, hxV, he⟩ := locallyConstant_constant_neighborhood U f x hx
  apply TopCat.Presheaf.germ_ext (locallyConstantRealPresheaf (E := E))
    V hxV (homOfLE hVU) (homOfLE (le_top : V ≤ ⊤))
  change locallyConstantRestriction hVU f = LocallyConstant.const V (f ⟨x, hx⟩)
  exact he

def locallyConstantStalkIso (x : E) :
    (locallyConstantRealPresheaf (E := E)).stalk x ≅ ModuleCat.of ℝ (ULift.{u} ℝ) where
  hom := locallyConstantStalkEvaluation x
  inv := locallyConstantConstantGerm x
  hom_inv_id := by
    apply TopCat.Presheaf.stalk_hom_ext (locallyConstantRealPresheaf (E := E))
    intro U hx
    rw [← Category.assoc, locallyConstantStalkEvaluation_germ]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    let a : LocallyConstant U ℝ := f
    change (locallyConstantRealPresheaf (E := E)).Γgerm x
        (LocallyConstant.const (⊤ : Opens E) (a ⟨x, hx⟩)) =
      (locallyConstantRealPresheaf (E := E)).germ U x hx a
    exact (locallyConstant_germ_eq_constant U x hx a).symm
  inv_hom_id := by
    change ModuleCat.ofHom (locallyConstantCoefficientSection ⊤) ≫
      ((locallyConstantRealPresheaf (E := E)).germ ⊤ x True.intro ≫
        locallyConstantStalkEvaluation x) = 𝟙 _
    rw [locallyConstantStalkEvaluation_germ]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    exact ULift.up_down c

end CodexAIGC.MixedHodge.LocalDifferentialForms
