import CodexAIGCCoefficientCohomologyCounitCoherence
import CodexAIGCComparisonMappedRealization
import CodexAIGCComparisonFunctorTransport

/-! Prepared, unverified equality between whole-complex augmentation on Hn
and the actual module adjoint of the raw source-linear Hn comparison. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Comparison.SourceLinearCoefficientPseudoMorphism
open CategoryTheory
variable {R S : Type} [CommRing R] [CommRing S]
  {f : R →+* S} {X : BoundedCochain (ModuleCat R)} {Y : BoundedCochain (ModuleCat S)}

private theorem iso_transport_square {C : Type*} [Category C]
    {A B A' B' : C} (e : A ≅ A') (e' : B ≅ B')
    (u : A ⟶ B) (v : A' ⟶ B') (h : e.hom ≫ v = u ≫ e'.hom) :
    e.inv ≫ u ≫ e'.hom = v := by
  exact (congrArg (fun k => e.inv ≫ k) h.symm).trans (e.inv_hom_id_assoc v)
private def extensionCohomologyNatIso (f : R →+* S) (hf : f.Flat) (n : ℤ) :
    letI := extendScalars_preservesHomology f hf
    extendBoundedCochain f ⋙ BoundedCochain.cohomologyFunctor (ModuleCat S) n ≅
      BoundedCochain.cohomologyFunctor (ModuleCat R) n ⋙ ModuleCat.extendScalars f := by
  letI := extendScalars_preservesHomology f hf
  exact NatIso.ofComponents
    (fun C => mappedCohomologyIso (ModuleCat.extendScalars f) C.complex n)
    (fun g => mappedCohomologyIso_naturality (ModuleCat.extendScalars f) g n)

private theorem inverted_extensionCohomology (f : R →+* S) (hf : f.Flat) (n : ℤ) :
    (BoundedCochain.quasiIso (ModuleCat R)).IsInvertedBy
      (extendBoundedCochain f ⋙ BoundedCochain.cohomologyFunctor (ModuleCat S) n) := by
  intro A B g hg
  exact BoundedCochain.quasiIso_inverted_cohomology (ModuleCat S) n
    ((extendBoundedCochain f).map g) (extendBoundedCochain_quasiIso f hf g hg)

private theorem inverted_cohomologyExtension (f : R →+* S) (n : ℤ) :
    (BoundedCochain.quasiIso (ModuleCat R)).IsInvertedBy
      (BoundedCochain.cohomologyFunctor (ModuleCat R) n ⋙ ModuleCat.extendScalars f) := by
  intro A B g hg
  letI : IsIso ((BoundedCochain.cohomologyFunctor (ModuleCat R) n).map g) :=
    BoundedCochain.quasiIso_inverted_cohomology (ModuleCat R) n g hg
  change IsIso ((ModuleCat.extendScalars f).map
    ((BoundedCochain.cohomologyFunctor (ModuleCat R) n).map g))
  infer_instance

/-- Actual augmentation equality, including arbitrary backwards κ arrows. -/
theorem augmentedCohomologyMap_eq_moduleCounit
    (p : SourceLinearCoefficientPseudoMorphism f X Y) (hf : f.Flat) (n : ℤ) :
    p.augmentedCohomologyMap hf n =
      (ModuleCat.extendScalars f).map
        (BoundedCochain.comparisonCohomologyMap (ModuleCat R) p n ≫
          (mappedCohomologyIso (ModuleCat.restrictScalars f) Y.complex n).hom) ≫
      (ModuleCat.extendRestrictScalarsAdj f).counit.app (Y.complex.homology n) := by
  letI := extendScalars_preservesHomology f hf
  let F := ModuleCat.extendScalars f
  let τ := extensionCohomologyNatIso f hf n
  have hr := p.realize_naturality τ.hom
    (inverted_extensionCohomology f hf n) (inverted_cohomologyExtension f n)
  have hm := p.realize_map (extendBoundedCochain f)
    (extendBoundedCochain_quasiIso f hf)
    (BoundedCochain.cohomologyFunctor (ModuleCat S) n)
    (BoundedCochain.quasiIso_inverted_cohomology (ModuleCat S) n)
    (inverted_extensionCohomology f hf n)
  have hp := p.realize_postcomp (BoundedCochain.cohomologyFunctor (ModuleCat R) n)
    (BoundedCochain.quasiIso_inverted_cohomology (ModuleCat R) n) F
    (inverted_cohomologyExtension f n)
  have ht := iso_transport_square (τ.app X) (τ.app ((restrictBoundedCochain f).obj Y))
    (p.realize (extendBoundedCochain f ⋙ BoundedCochain.cohomologyFunctor (ModuleCat S) n)
      (inverted_extensionCohomology f hf n))
    (p.realize (BoundedCochain.cohomologyFunctor (ModuleCat R) n ⋙ F)
      (inverted_cohomologyExtension f n)) hr
  have hs :
      (mappedCohomologyIso F X.complex n).inv ≫
        BoundedCochain.comparisonCohomologyMap (ModuleCat S) (extendPseudoMorphism f hf p) n ≫
        (mappedCohomologyIso F ((restrictBoundedCochain f).obj Y).complex n).hom =
      F.map (BoundedCochain.comparisonCohomologyMap (ModuleCat R) p n) := by
    have hm' := congrArg (fun k => (τ.app X).inv ≫ k ≫
      (τ.app ((restrictBoundedCochain f).obj Y)).hom) hm
    exact (hm'.trans ht).trans hp.symm
  have hc := coefficientCounit_cohomology f hf Y n
  have h₁ := congrArg (fun k =>
    (mappedCohomologyIso F X.complex n).inv ≫
      BoundedCochain.comparisonCohomologyMap (ModuleCat S) (extendPseudoMorphism f hf p) n ≫ k) hc
  have h₂ := congrArg (fun k => k ≫
    F.map (mappedCohomologyIso (ModuleCat.restrictScalars f) Y.complex n).hom ≫
      (ModuleCat.extendRestrictScalarsAdj f).counit.app (Y.complex.homology n)) hs
  simp only [Category.assoc] at h₂
  have hfinal := h₁.trans h₂
  exact (by simpa only [augmentedCohomologyMap,Functor.map_comp,Category.assoc] using hfinal)
end CodexAIGC.MixedHodge.Comparison.SourceLinearCoefficientPseudoMorphism
