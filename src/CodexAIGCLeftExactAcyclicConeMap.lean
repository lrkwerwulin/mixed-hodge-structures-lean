import CodexAIGCAcyclicMappingConeCriterion

/-! Prepared, unverified: actual acyclicity of the mapped raw cone detects
the mapped QI through the additive homotopy functor's distinguished triangle. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.AcyclicResolution
open CategoryTheory CategoryTheory.Limits
universe u v
variable {A : Type u} [Category A] [Abelian A]
  {B : Type v} [Category B] [Abelian B]

lemma mapped_quasiIso_of_mapped_cone_acyclic
    (G : A ⥤ B) [G.Additive] {K L : CochainComplex A ℤ} (f : K ⟶ L)
    (hC : ((G.mapHomologicalComplex (.up ℤ)).obj
      (CochainComplex.mappingCone f)).Acyclic) :
    QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map f) := by
  let T := CochainComplex.mappingCone.triangleh f
  let P := HomotopyCategory.subcategoryAcyclic B
  let Gq := G.mapHomotopyCategory (.up ℤ)
  have hT := Gq.map_distinguished T
    (HomotopyCategory.mappingCone_triangleh_distinguished f)
  have hz : P (Gq.mapTriangle.obj T).obj₃ := by
    apply (HomotopyCategory.mem_subcategoryAcyclic_iff _).mpr
    intro n
    have hh := (HomotopyCategory.mem_subcategoryAcyclic_iff _).mp
      ((HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).mpr hC) n
    exact hh.of_iso ((HomotopyCategory.homologyFunctor B (.up ℤ) n).mapIso
      ((G.mapHomotopyCategoryFactors (.up ℤ)).app (CochainComplex.mappingCone f)))
  have hw := (P.trW_iff_of_distinguished (Gq.mapTriangle.obj T) hT).mpr hz
  rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic B] at hw
  let e : Arrow.mk (Gq.map ((HomotopyCategory.quotient A (.up ℤ)).map f)) ≅
      Arrow.mk ((HomotopyCategory.quotient B (.up ℤ)).map
        ((G.mapHomologicalComplex (.up ℤ)).map f)) :=
    Arrow.isoMk ((G.mapHomotopyCategoryFactors (.up ℤ)).app K)
      ((G.mapHomotopyCategoryFactors (.up ℤ)).app L)
      ((G.mapHomotopyCategoryFactors (.up ℤ)).hom.naturality f).symm
  apply (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mp
  exact ((HomotopyCategory.quasiIso B (.up ℤ)).arrow_mk_iso_iff e).mp hw

end CodexAIGC.MixedHodge.AcyclicResolution
