import CodexAIGCMappingConeExactSquare
import CodexAIGCBiproductExactness

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
namespace CodexAIGC.MappingConeShortExact
variable {R : Type} [CommRing R]
  {S T : ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ)} (u : S ⟶ T)

theorem zero :
    mappingCone.map u.τ₁ u.τ₂ S.f T.f u.comm₁₂ ≫
      mappingCone.map u.τ₂ u.τ₃ S.g T.g u.comm₂₃ = 0 := by
  rw [← mappingCone.map_comp]
  apply HomologicalComplex.hom_ext
  intro n
  rw [MappingConeExactSquare.map_degree_formula]
  have hS : (S.f ≫ S.g).f (n+1) = 0 := by rw [S.zero]; rfl
  have hT : (T.f ≫ T.g).f n = 0 := by rw [T.zero]; rfl
  rw [hS,hT]
  simp
  apply biprod.hom_ext <;> simp

def shortComplex : ShortComplex (CochainComplex (ModuleCat R) ℤ) :=
  ShortComplex.mk (mappingCone.map u.τ₁ u.τ₂ S.f T.f u.comm₁₂)
    (mappingCone.map u.τ₂ u.τ₃ S.g T.g u.comm₂₃) (zero u)

theorem shortExact (hS : S.ShortExact) (hT : T.ShortExact) : (shortComplex u).ShortExact := by
  letI : Mono S.f := hS.mono_f
  letI : Mono T.f := hT.mono_f
  letI : Epi S.g := hS.epi_g
  letI : Epi T.g := hT.epi_g
  letI : Mono (shortComplex u).f := MappingConeExactSquare.map_mono u.τ₁ u.τ₂ S.f T.f u.comm₁₂
  letI : Epi (shortComplex u).g := MappingConeExactSquare.map_epi u.τ₂ u.τ₃ S.g T.g u.comm₂₃
  refine { exact := ?_ }
  apply HomologicalComplex.exact_of_degreewise_exact
  intro n
  let E := S.map (eval (ModuleCat R) (.up ℤ) (n+1))
  let F := T.map (eval (ModuleCat R) (.up ℤ) n)
  let B := ShortComplex.mk (biprod.map E.f F.f) (biprod.map E.g F.g)
    (BiproductExactness.zero E F)
  have hb : B.Exact := BiproductExactness.exact E F
    (hS.map (eval (ModuleCat R) (.up ℤ) (n+1)))
    (hT.map (eval (ModuleCat R) (.up ℤ) n))
  let e : ((shortComplex u).map (eval (ModuleCat R) (.up ℤ) n)) ≅ B :=
    ShortComplex.isoMk (MappingConeExactSquare.degreeIso u.τ₁ n)
      (MappingConeExactSquare.degreeIso u.τ₂ n) (MappingConeExactSquare.degreeIso u.τ₃ n)
      (MappingConeExactSquare.map_degree u.τ₁ u.τ₂ S.f T.f u.comm₁₂ n).symm
      (MappingConeExactSquare.map_degree u.τ₂ u.τ₃ S.g T.g u.comm₂₃ n).symm
  exact (ShortComplex.exact_iff_of_iso e).2 hb

end CodexAIGC.MappingConeShortExact
