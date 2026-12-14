import CodexAIGCNormalizedMixedCone
import CodexAIGCNormalizedMixedHodgeTheorem
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory Complexification HomologicalComplex
namespace FilteredRationalCochainComplex
variable {K L : FilteredRationalCochainComplex.{u}}

theorem coneCoordinates_inr (f : K.complex ⟶ L.complex) (i : ℤ) (x : L.complex.X i) :
    coneCoordinates f i ((CochainComplex.mappingCone.inr f).f i |>.hom x) = (0,x) := by
  apply Prod.ext
  · rw [coneCoordinates_fst_apply]
    simpa only [ModuleCat.hom_comp,LinearMap.comp_apply,ModuleCat.hom_zero,LinearMap.zero_apply]
      using! congrArg (fun t => t.hom x) (homotopyCofiber.inrX_fstX f i (i+1) rfl)
  · rw [coneCoordinates_snd_apply]
    simpa only [ModuleCat.hom_comp,LinearMap.comp_apply,ModuleCat.hom_id,LinearMap.id_apply]
      using! congrArg (fun t => t.hom x) (homotopyCofiber.inrX_sndX f i)

theorem coneComplexCoordinates_inr (f : K.complex ⟶ L.complex) (i : ℤ)
    (x : Carrier (L.complex.X i)) :
    coneComplexCoordinates f i (((CochainComplex.mappingCone.inr f).f i).hom.baseChange ℂ x) = (0,x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp; rfl
  | tmul z x => simp only [LinearMap.baseChange_tmul,coneComplexCoordinates_tmul,
      coneCoordinates_inr,TensorProduct.tmul_zero]
  | add x y hx hy => simp only [map_add,hx,hy]; rfl

/-- Actual cone inclusion, preserving the unshifted target W and F. -/
def mixedConeInclusion (f : Map K L) : Map L (mixedCone f) where
  chainMap := CochainComplex.mappingCone.inr f.chainMap
  weight_preserves := by
    intro i m
    rintro z ⟨x,hx,rfl⟩
    change coneCoordinates f.chainMap i (((CochainComplex.mappingCone.inr f.chainMap).f i).hom x) ∈
      ((K.weight (i+1)).step (m-1)).prod ((L.weight i).step m)
    rw [coneCoordinates_inr]
    exact ⟨Submodule.zero_mem _,hx⟩
  hodge_preserves := by
    intro i p
    rintro z ⟨x,hx,rfl⟩
    change coneComplexCoordinates f.chainMap i
      (((CochainComplex.mappingCone.inr f.chainMap).f i).hom.baseChange ℂ x) ∈
        ((K.hodge (i+1)).step p).prod ((L.hodge i).step p)
    rw [coneComplexCoordinates_inr]
    exact ⟨Submodule.zero_mem _,hx⟩

/-- Mathlib's actual degreewise split sequence L→Cone(f)→K[1]. Its right map
uses mathlib's triangle sign convention. -/
def mixedConeShortComplex (f : Map K L) : ShortComplex (CochainComplex (ModuleCat.{u} ℚ) ℤ) :=
  CochainComplex.mappingCone.triangleRotateShortComplex f.chainMap

 theorem mixedConeShortExact (f : Map K L) : (mixedConeShortComplex f).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  let s := CochainComplex.mappingCone.triangleRotateShortComplexSplitting f.chainMap i
  exact { mono_f := s.mono_f, epi_g := s.epi_g, exact := s.exact }

/-- Actual exactness at Hn(Cone), independent of the Hodge theorem. -/
 theorem mixedConeHomology_exact_middle (f : Map K L) (n : ℤ) :
    ((mixedConeShortComplex f).map (homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.up ℤ) n)).Exact :=
  (mixedConeShortExact f).homology_exact₂ n

/-- The actual connecting homomorphism furnished by the snake lemma. -/
def mixedConeConnecting (f : Map K L) (n : ℤ) :
    (mixedConeShortComplex f).X₃.homology n ⟶ (mixedConeShortComplex f).X₁.homology (n+1) :=
  (mixedConeShortExact f).δ n (n+1) rfl

 theorem mixedConeHomology_exact_left (f : Map K L) (n : ℤ) :
    (ShortComplex.mk (mixedConeConnecting f n)
      (homologyMap (mixedConeShortComplex f).f (n+1))
      ((mixedConeShortExact f).δ_comp n (n+1) rfl)).Exact :=
  (mixedConeShortExact f).homology_exact₁ n (n+1) rfl

 theorem mixedConeHomology_exact_right (f : Map K L) (n : ℤ) :
    (ShortComplex.mk (homologyMap (mixedConeShortComplex f).g n)
      (mixedConeConnecting f n)
      ((mixedConeShortExact f).comp_δ n (n+1) rfl)).Exact :=
  (mixedConeShortExact f).homology_exact₃ n (n+1) rfl

end FilteredRationalCochainComplex
namespace NormalizedRationalMixedHodgeComplex

/-- The cone inclusion already induces a genuine morphism of actual cohomology MHS. -/
def mixedConeCohomologyInclusion (H J : NormalizedRationalMixedHodgeComplex.{u})
    (f : FilteredRationalCochainComplex.Map H.filtered J.filtered) (n : ℤ) :
    MixedHodgeMorphism (J.cohomologyMixed n) ((H.mixedCone J f).cohomologyMixed n) :=
  J.cohomologyMixedMorphism (FilteredRationalCochainComplex.mixedConeInclusion f) n

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge
