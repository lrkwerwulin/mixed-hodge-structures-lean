import CodexAIGCNativeChainDualHomotopy
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! The actual algebraic dual of a degreewise split short exact chain
sequence is short exact as a cochain sequence. Projectivity is required only
for the original quotient chain module in each degree. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits Opposite

namespace CodexAIGC.MixedHodge.NativeSingularCochains
variable (R : Type) [CommRing R]

def dualChainFunctor : (ChainComplex (ModuleCat.{0} R) ℕ)ᵒᵖ ⥤
    CochainComplex (ModuleCat.{0} R) ℕ where
  obj C := dualChainCochainComplex (unop C)
  map f := dualChainMap f.unop
  map_id _ := dualChainMap_id _
  map_comp _ _ := dualChainMap_comp _ _

instance dualChainFunctor_additive : (dualChainFunctor R).Additive where
  map_add {C D f g} := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    change Module.Dual R ((unop C).X n) at φ
    apply LinearMap.ext
    intro x
    exact map_add φ _ _

theorem moduleDual_shortExact_of_splitting
    (S : ShortComplex (ModuleCat.{0} R)) (s : S.Splitting) :
    (S.op.map (moduleDualFunctor R)).ShortExact :=
  (s.op.map (moduleDualFunctor R)).shortExact

theorem dualChain_shortExact_of_degreewise_projective
    (S : ShortComplex (ChainComplex (ModuleCat.{0} R) ℕ)) (hS : S.ShortExact)
    [∀ n : ℕ, Projective (S.X₃.X n)] :
    (S.op.map (dualChainFunctor R)).ShortExact := by
  letI : Mono S.f := hS.mono_f
  letI : Epi S.g := hS.epi_g
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let E := HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) n
  have hs : (S.map E).ShortExact := hS.map E
  letI : Projective (S.map E).X₃ := by
    change Projective (S.X₃.X n)
    infer_instance
  change ((S.map E).op.map (moduleDualFunctor R)).ShortExact
  exact moduleDual_shortExact_of_splitting R (S.map E) hs.splittingOfProjective

end CodexAIGC.MixedHodge.NativeSingularCochains

#print axioms CodexAIGC.MixedHodge.NativeSingularCochains.moduleDual_shortExact_of_splitting
#print axioms CodexAIGC.MixedHodge.NativeSingularCochains.dualChain_shortExact_of_degreewise_projective
