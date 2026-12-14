import CodexAIGCNativeGodementStalkQuasiIsoReflection
import CodexAIGCNativeGodementOriginalStalkTotalAugmentation

/-! Actual: genuine sheaf-total quasi-isomorphism reflected
from the actual constructed stalk contractions, without a total-QI premise. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma stalks_reflect_cochain_quasiIso
    {K L : CochainComplex (SheafCategory R X) ℤ} (f : K ⟶ L)
    (h : ∀ x : X, QuasiIso
      (((godementStalkFunctor R X x).mapHomologicalComplex (.up ℤ)).map f)) :
    QuasiIso f := by
  constructor
  intro n
  rw [quasiIsoAt_iff]
  apply stalks_reflect_shortComplex_quasiIso R X
  intro x
  letI := h x
  exact (quasiIsoAt_iff
    (((godementStalkFunctor R X x).mapHomologicalComplex (.up ℤ)).map f) n).mp
      inferInstance

instance totalBicomplexAugmentation_quasiIso
    (K : CochainComplex (SheafCategory R X) ℤ) :
    QuasiIso ((totalBicomplexAugmentation R X).app K) :=
  stalks_reflect_cochain_quasiIso R X _ (fun x =>
    originalTotalAugmentation_stalk_quasiIso R X x K)

end CodexAIGC.MixedHodge.NativeGodement

