import CodexAIGCLocallyNilpotentGeometricInverse
import CodexAIGCChainAndLinearIterates
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-! A genuinely locally nilpotent chain map homotopic to identity gives an
actual contracting homotopy, over any ring. Acyclicity alone is not used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory HomologicalComplex
namespace CodexAIGC.MixedHodge.ChainLocalNilpotence
variable {R : Type} [Ring R] {C : ChainComplex (ModuleCat.{0} R) ℕ}

lemma identity_sub_isIso (S : C ⟶ C)
    (hnil : ∀ n (x : C.X n), ∃ k, ((iterate S k).f n) x = 0) :
    IsIso (𝟙 C - S) := by
  letI (n : ℕ) : IsIso ((𝟙 C - S).f n) := by
    apply (ConcreteCategory.isIso_iff_bijective ((𝟙 C - S).f n)).mpr
    change Function.Bijective ((LinearMap.id : C.X n →ₗ[R] C.X n) - (S.f n).hom)
    apply LocalNilpotentInverse.identity_sub_bijective
    intro x
    obtain ⟨k,hk⟩ := hnil n x
    refine ⟨k,?_⟩
    have hd := congrArg (fun f => f x) (iterate_f_eq_linear_iterate S n k)
    exact hd.symm.trans hk
  exact HomologicalComplex.Hom.isIso_of_components _

noncomputable def contraction_of_homotopy_and_local_nilpotence (S : C ⟶ C)
    (h : Homotopy (𝟙 C) S)
    (hnil : ∀ n (x : C.X n), ∃ k, ((iterate S k).f n) x = 0) :
    Homotopy (𝟙 C) 0 := by
  let F := 𝟙 C - S
  letI : IsIso F := identity_sub_isIso S hnil
  have hF : Homotopy F 0 := by
    simpa only [F,sub_eq_add_neg,add_neg_cancel] using h.add (Homotopy.refl (-S))
  simpa only [IsIso.inv_hom_id,CategoryTheory.Limits.comp_zero] using
    hF.compLeft (inv F)

end CodexAIGC.MixedHodge.ChainLocalNilpotence



