import CodexAIGCComplexCohomologyNaturality
import Mathlib.CategoryTheory.Abelian.Exact

/-! Prepared, unverified coherence of the canonical homology comparison
under actual composition of exact functors. No comparison square is input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v w
namespace CodexAIGC.MixedHodge
open CategoryTheory
variable {C : Type u} [Category C] [Abelian C]
  {D : Type v} [Category D] [Abelian D]
  {E : Type w} [Category E] [Abelian E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
  [F.PreservesHomology] [G.PreservesHomology]

private theorem leftHomologyData_ext {A : Type*} [Category A]
    [Limits.HasZeroMorphisms A] {S : ShortComplex A}
    (h₁ h₂ : S.LeftHomologyData) (hK : h₁.K = h₂.K) (hH : h₁.H = h₂.H)
    (hi : HEq h₁.i h₂.i) (hπ : HEq h₁.π h₂.π) : h₁ = h₂ := by
  rcases h₁ with ⟨K₁,H₁,i₁,π₁,w₁,l₁,v₁,c₁⟩
  rcases h₂ with ⟨K₂,H₂,i₂,π₂,w₂,l₂,v₂,c₂⟩
  dsimp only at hK hH hi hπ
  cases hK
  cases hH
  cases hi
  cases hπ
  have hl : l₁ = l₂ := Subsingleton.elim _ _
  cases hl
  have hc : c₁ = c₂ := Subsingleton.elim _ _
  cases hc
  rfl
instance canonicalCompositePreservesHomology : (F ⋙ G).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro S hS
  exact (hS.map F).map G

/-- The canonical comparison of a composite is the composite of the two
canonical comparisons, including their actual kernel/cokernel choices. -/
theorem mappedCohomologyIso_composite_hom
    (H : CochainComplex C ℤ) (n : ℤ) :
    (mappedCohomologyIso G ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj H) n).hom ≫
      G.map (mappedCohomologyIso F H n).hom =
      (mappedCohomologyIso (F ⋙ G) H n).hom := by
  let S := H.sc n
  let h := S.homologyData.left
  change ((S.map F).mapHomologyIso G).hom ≫ G.map (S.mapHomologyIso F).hom =
    (S.mapHomologyIso (F ⋙ G)).hom
  rw [(h.map F).mapHomologyIso_eq G,h.mapHomologyIso_eq F,
    h.mapHomologyIso_eq (F ⋙ G)]
  simp only [Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,Functor.map_comp,Category.assoc]
  have hd : (h.map F).map G = h.map (F ⋙ G) := by
    apply leftHomologyData_ext <;> rfl
  have hc := congrArg (fun t => ((h.map F).map G).homologyIso.hom ≫ G.map t)
    (Iso.inv_hom_id_assoc (h.map F).homologyIso (F.map h.homologyIso.inv))
  have hh : ((h.map F).map G).homologyIso.hom = (h.map (F ⋙ G)).homologyIso.hom := by
    congr 2
  have ht := congrArg (fun t => t ≫ G.map (F.map h.homologyIso.inv)) hh
  simp only [Functor.map_comp] at hc
  exact hc.trans ht
end CodexAIGC.MixedHodge
