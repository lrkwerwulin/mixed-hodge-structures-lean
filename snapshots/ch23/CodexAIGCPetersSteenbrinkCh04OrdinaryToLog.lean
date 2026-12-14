import CodexAIGCRegularLogarithmicPole
import CodexAIGCPetersSteenbrinkCh04LogarithmicModels

/-! The cochain inclusion of regular forms into logarithmic forms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves

/-- The inclusion of regular forms in logarithmic forms is the actual subtype
inclusion, transported through sheafification and the canonical degree shifts. -/
def ordinaryToLogSections {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) (p : ℕ) : HolomorphicForm X V p →ₗ[ℂ] LogarithmicForm D V p where
  toFun a := ⟨formRestrict X (show ((V ⊓ D.openComplement : Opens X.space) : Set X.space) ⊆ (V : Set X.space) from Set.inter_subset_left) p a,
    by exact CodexAIGC.RegularLogarithmicPole.logarithmic D V p a⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    exact map_add (formRestrict X Set.inter_subset_left p) a b
  map_smul' := by
    intro r a
    apply Subtype.ext
    exact map_smul (formRestrict X Set.inter_subset_left p) r a

def ordinaryToLog {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) :
    holomorphicDeRham X ⟶ logarithmicDeRham D :=
  (ComplexShape.embeddingUpNat.extendFunctor (ModuleSheaf ℂ X.space)).map
    (CochainComplex.ofHom (fun p =>
      (presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)).map
        { app := fun V => ModuleCat.ofHom (ordinaryToLogSections D V.unop p)
          naturality := by
            intro U V f
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro a
            apply Subtype.ext
            apply Subtype.ext
            funext e z
            change (if z ∈ chartDomain X ((V.unop : Set X.space) ∩ D.openComplement) e then
                (if z ∈ chartDomain X V.unop e then a.val e z else 0) else 0) =
              (if z ∈ chartDomain X ((V.unop : Set X.space) ∩ D.openComplement) e then
                (if z ∈ chartDomain X ((U.unop : Set X.space) ∩ D.openComplement) e
                  then a.val e z else 0) else 0)
            by_cases hz : z ∈ chartDomain X ((V.unop : Set X.space) ∩ D.openComplement) e
            · have hU : z ∈ chartDomain X ((U.unop : Set X.space) ∩ D.openComplement) e :=
                ⟨hz.1,interior_mono (Set.inter_subset_inter_left _ (leOfHom f.unop)) hz.2⟩
              have hUV : z ∈ chartDomain X U.unop e :=
                ⟨hU.1,interior_mono Set.inter_subset_left hU.2⟩
              have hV : z ∈ chartDomain X V.unop e :=
                ⟨hz.1,interior_mono Set.inter_subset_left hz.2⟩
              simp only [if_pos hz,if_pos hU,if_pos hV]
            · simp only [if_neg hz] }) (by
      intro p
      let F := presheafToSheaf (Opens.grothendieckTopology X.space) (ModuleCat ℂ)
      simp only [logarithmicDeRhamNat,holomorphicDeRhamNat,CochainComplex.of_d,
        logDifferential,holomorphicDifferential]
      change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
      rw [← F.map_comp,← F.map_comp]
      congr 1
      apply NatTrans.ext
      funext V
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      apply Subtype.ext
      exact (LinearMap.congr_fun (formDerivative_restrict X
        (show ((V.unop : Set X.space) ∩ D.openComplement) ⊆ V.unop from
          Set.inter_subset_left) p) a)))

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
