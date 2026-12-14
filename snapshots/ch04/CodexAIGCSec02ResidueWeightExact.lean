import CodexAIGCSec02ResidueWeightEvaluation
import CodexAIGCSec02ResidueSectionKernel
import CodexAIGCSec02ResidueExactCokernel
import CodexAIGCComplexCokernelComponents
import CodexAIGCSec02ResidueCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace CodexAIGC.Sec02ResidueWeightExact

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open MixedHodge.NativeSheafFilteredComplexData
open Sec02ResidueWeightSheafSections Sec02ResidueWeightEvaluation

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℕ)

abbrev WeightComplex := (logWeightSubcomplex D m : Complex ℂ X.space)

abbrev SumMap := WeightComplex D m ⟶ residueSumTarget D m

abbrev Projection (I : IntersectionIndex D m) := residueSumTarget D m ⟶ ordinaryResidueTarget D I.val

def BranchLaw (r : SumMap D m) (π : ∀ I : IntersectionIndex D m, Projection D m I) : Prop :=
  ∀ I : IntersectionIndex D m, (r ≫ π I) ≫ ordinaryResidueInclusion D I.val =
    (logWeightSubcomplex D m).arrow ≫ residueMap D I.val

private theorem weighted_term_zero (n : ℤ) (hn : n < 0) : IsZero ((WeightComplex D m).X n) := by
  apply IsZero.of_mono ((logWeightSubcomplex D m).arrow.f n)
  exact (logarithmicDeRhamNat D).isZero_extend_X ComplexShape.embeddingUpNat _ (by
    intro p hp
    change (p : ℤ) = n at hp
    omega)

private theorem local_kernel (r : SumMap D m)
    (π : ∀ I : IntersectionIndex D m, Projection D m I) (hr : BranchLaw D m r π)
    (p : ℕ) (V : Opens X.space) (b : ((WeightComplex D m).X (p : ℤ)).obj.obj (op V))
    (x : X.space) (hx : x ∈ V) (hb : ((r.f (p : ℤ)).hom.app (op V)).hom b = 0) :
    ∃ (U : Opens X.space) (hUV : U ≤ V), x ∈ U ∧
      ∃ a : ((WeightTerm D ((m : ℤ) - 1) (p : ℤ)).obj.obj (op U)),
        ((((logWeight D).gradedInclusion m).f (p : ℤ)).hom.app (op U)).hom a =
          (((WeightComplex D m).X (p : ℤ)).obj.map (homOfLE hUV).op).hom b := by
  obtain ⟨c, hEpi, hc⟩ := exists_cover D p m
  letI : Epi c := hEpi
  obtain ⟨U, hUV, hxU, a, ha⟩ := locally_entry D c V b x hx
  have hz : ((r.f (p : ℤ)).hom.app (op U)).hom (entry D c U a) = 0 := by
    rw [ha]
    let j := (homOfLE hUV).op
    have he := congrArg (fun h => h.hom b) ((r.f (p : ℤ)).hom.naturality j)
    change ((r.f (p : ℤ)).hom.app (op U)).hom
      ((((WeightComplex D m).X (p : ℤ)).obj.map j).hom b) =
      ((((residueSumTarget D m).X (p : ℤ)).obj.map j).hom
        (((r.f (p : ℤ)).hom.app (op V)).hom b)) at he
    rw [he, hb, map_zero]
  have hres (I : Finset (Fin D.count)) (hI : I.card = m) (q : ℕ) (hp : p = I.card + q) :
      residueSections D I q U (cast (congrArg (LogarithmicForm D U) hp) a.val) = 0 := by
    subst p
    let J : IntersectionIndex D m := ⟨I, hI⟩
    apply raw_residue_zero D I q c hc (r ≫ π J) (hr J) U a
    change (((π J).f ((I.card + q : ℕ) : ℤ)).hom.app (op U)).hom
      (((r.f ((I.card + q : ℕ) : ℤ)).hom.app (op U)).hom (entry D c U a)) = 0
    rw [hz, map_zero]
  have hlow := Sec02ResidueSectionKernel.lower_of_zero_residues D U p m a hres
  obtain ⟨c₀, _, hc₀⟩ := exists_cover D p ((m : ℤ) - 1)
  exact ⟨U, hUV, hxU, entry D c₀ U ⟨a.val, hlow⟩,
    (entry_lower D c hc c₀ hc₀ U a hlow).trans ha⟩

/-- The original inclusion of weights has image the kernel of the
simultaneous residue in every degree. -/
theorem exact_at (r : SumMap D m)
    (π : ∀ I : IntersectionIndex D m, Projection D m I) (hr : BranchLaw D m r π)
    (hzero : (logWeight D).gradedInclusion m ≫ r = 0) (n : ℤ) :
    (ShortComplex.mk (((logWeight D).gradedInclusion m).f n) (r.f n)
      (congrArg (fun f => f.f n) hzero)).Exact := by
  by_cases hn : 0 ≤ n
  · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact Sec02ResidueExactCokernel.exact_of_local_kernel_lifts _ _
      (congrArg (fun f => f.f (p : ℤ)) hzero) (local_kernel D m r π hr p)
  · exact ShortComplex.exact_of_isZero_X₂ _ (weighted_term_zero D m n (lt_of_not_ge hn))

/-- Exactness and surjectivity at the native sheaf terms give the
comparison isomorphism on the original graded complex. -/
theorem graded_desc_isIso (r : SumMap D m)
    (π : ∀ I : IntersectionIndex D m, Projection D m I) (hr : BranchLaw D m r π)
    (hzero : (logWeight D).gradedInclusion m ≫ r = 0) (hepi : ∀ n, Epi (r.f n)) :
    IsIso (cokernel.desc ((logWeight D).gradedInclusion m) r hzero) := by
  apply CodexAIGC.ComplexCokernelComponents.desc_isIso
  intro n
  letI : Epi (r.f n) := hepi n
  exact Sec02ResidueExactCokernel.desc_isIso _ _ _ (exact_at D m r π hr hzero n)

#print axioms exact_at
#print axioms graded_desc_isIso

end CodexAIGC.Sec02ResidueWeightExact
