import CodexAIGCNativeSplitChainDualExact
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Noetherian.Basic

/-! Finite-generation consequences of actual short exact cochain sequences.
The positive-degree input is the native connecting map in the homology
sequence. The zero-degree input uses injectivity at the first nonnegative
degree. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
open HomologicalComplex HomologicalComplex.HomologySequence

namespace CodexAIGC.MixedHodge.NativeSingularCochains
variable (R : Type) [CommRing R]

theorem moduleFinite_moduleCat_biprod (A B : ModuleCat.{0} R)
    [Module.Finite R A] [Module.Finite R B] :
    Module.Finite R (A ⊞ B : ModuleCat.{0} R) := by
  letI : Module.Finite R (ModuleCat.of R (A × B)) := by
    change Module.Finite R (A × B)
    infer_instance
  exact Module.Finite.equiv (ModuleCat.biprodIsoProd A B).symm.toLinearEquiv

theorem moduleFinite_homology_biprod (C D : CochainComplex (ModuleCat.{0} R) ℕ)
    (n : ℕ) [Module.Finite R (C.homology n)] [Module.Finite R (D.homology n)] :
    Module.Finite R ((C ⊞ D : CochainComplex (ModuleCat.{0} R) ℕ).homology n) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℕ) n
  letI : H.Additive := by
    change (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℕ) n).Additive
    infer_instance
  letI : PreservesFiniteBiproducts H := Functor.preservesFiniteBiproductsOfAdditive H
  letI : PreservesBinaryBiproduct C D H :=
    preservesBinaryBiproduct_of_preservesBiproduct H C D
  change Module.Finite R (H.obj (C ⊞ D : CochainComplex (ModuleCat.{0} R) ℕ))
  letI : Module.Finite R (H.obj C) := by
    change Module.Finite R (C.homology n)
    infer_instance
  letI : Module.Finite R (H.obj D) := by
    change Module.Finite R (D.homology n)
    infer_instance
  letI : Module.Finite R (H.obj C ⊞ H.obj D : ModuleCat.{0} R) :=
    moduleFinite_moduleCat_biprod R _ _
  exact Module.Finite.equiv (H.mapBiprod C D).symm.toLinearEquiv

theorem moduleFinite_dualChain_biprod_homology
    (C D : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    [Module.Finite R ((dualChainCochainComplex C).homology n)]
    [Module.Finite R ((dualChainCochainComplex D).homology n)] :
    Module.Finite R
      ((dualChainCochainComplex (C ⊞ D : ChainComplex (ModuleCat.{0} R) ℕ)).homology n) := by
  let F := dualChainFunctor R
  letI : F.Additive := by
    change (dualChainFunctor R).Additive
    infer_instance
  letI : PreservesFiniteBiproducts F := Functor.preservesFiniteBiproductsOfAdditive F
  letI : PreservesBinaryBiproduct (Opposite.op C) (Opposite.op D) F :=
    preservesBinaryBiproduct_of_preservesBiproduct F (Opposite.op C) (Opposite.op D)
  let e : dualChainCochainComplex (C ⊞ D : ChainComplex (ModuleCat.{0} R) ℕ) ≅
      dualChainCochainComplex C ⊞ dualChainCochainComplex D :=
    F.mapIso (biprod.opIso C D) ≪≫ F.mapBiprod (Opposite.op C) (Opposite.op D)
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℕ) n
  letI : Module.Finite R (H.obj (dualChainCochainComplex C ⊞ dualChainCochainComplex D)) := by
    change Module.Finite R
      ((dualChainCochainComplex C ⊞ dualChainCochainComplex D :
        CochainComplex (ModuleCat.{0} R) ℕ).homology n)
    exact moduleFinite_homology_biprod R (dualChainCochainComplex C)
      (dualChainCochainComplex D) n
  change Module.Finite R
    (H.obj (dualChainCochainComplex (C ⊞ D : ChainComplex (ModuleCat.{0} R) ℕ)))
  exact Module.Finite.equiv
    (H.mapIso e).symm.toLinearEquiv

section Noetherian
variable [IsNoetherianRing R]

theorem moduleFinite_moduleCat_of_exact {A B C : ModuleCat.{0} R}
    [Module.Finite R A] [Module.Finite R C]
    (f : A ⟶ B) (g : B ⟶ C) (h : Function.Exact f g) :
    Module.Finite R B := by
  let g' := g.hom.rangeRestrict
  letI : Module.Finite R (LinearMap.range g.hom) :=
    Module.Finite.of_injective (LinearMap.range g.hom).subtype Subtype.val_injective
  have hg : Function.Surjective g' := LinearMap.surjective_rangeRestrict g.hom
  have hex : Function.Exact f.hom g' := by
    intro x
    have hz : g' x = 0 ↔ g x = 0 :=
      ⟨fun hzero => congrArg Subtype.val hzero, fun hzero => Subtype.ext hzero⟩
    exact hz.trans (h x)
  exact Module.Finite.of_exact hex hg

theorem moduleFinite_cochain_shortExact_zero
    (S : ShortComplex (CochainComplex (ModuleCat.{0} R) ℕ)) (hS : S.ShortExact)
    [Module.Finite R (S.X₂.homology 0)] : Module.Finite R (S.X₁.homology 0) := by
  letI : Mono S.f := hS.mono_f
  letI : Mono (HomologicalComplex.homologyMap S.f 0) :=
    HomologicalComplex.mono_homologyMap_of_mono_of_not_rel S.f 0 (by simp)
  exact Module.Finite.of_injective (HomologicalComplex.homologyMap S.f 0).hom
    ((ModuleCat.mono_iff_injective _).mp inferInstance)

theorem moduleFinite_cochain_shortExact_succ
    (S : ShortComplex (CochainComplex (ModuleCat.{0} R) ℕ)) (hS : S.ShortExact) (n : ℕ)
    [Module.Finite R (S.X₃.homology n)] [Module.Finite R (S.X₂.homology (n+1))] :
    Module.Finite R (S.X₁.homology (n+1)) := by
  let δ := hS.δ n (n+1) (by rfl)
  let f := HomologicalComplex.homologyMap S.f (n+1)
  have hex : Function.Exact δ f :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
      (ShortComplex.mk δ f (hS.δ_comp n (n+1) (by rfl)))).mp
      (hS.homology_exact₁ n (n+1) (by rfl))
  exact moduleFinite_moduleCat_of_exact R δ f hex

end Noetherian
end CodexAIGC.MixedHodge.NativeSingularCochains

#print axioms CodexAIGC.MixedHodge.NativeSingularCochains.moduleFinite_homology_biprod
#print axioms CodexAIGC.MixedHodge.NativeSingularCochains.moduleFinite_dualChain_biprod_homology
#print axioms CodexAIGC.MixedHodge.NativeSingularCochains.moduleFinite_cochain_shortExact_zero
#print axioms CodexAIGC.MixedHodge.NativeSingularCochains.moduleFinite_cochain_shortExact_succ
