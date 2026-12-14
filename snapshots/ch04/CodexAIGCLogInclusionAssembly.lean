import CodexAIGCLogInclusionDegreeZeroSections
import CodexAIGCPresheafCokernelExtendNat

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.LogInclusionAssembly

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite TopologicalSpace
  MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04 LogInclusionPresheaf

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

def PositiveLocalLifts : Prop :=
  ∀ (p : ℕ) (U : Opens X.space) (x : X.space), x ∈ U →
    ∀ (a : HolomorphicForm X ((U : Set X.space) ∩ D.openComplement) (p+1))
      (c : LogarithmicForm D U (p+1+1)),
      c.val = formDerivative X ((U : Set X.space) ∩ D.openComplement) (p+1) a →
      ∃ (W : Opens X.space) (_ : x ∈ W) (hWU : W ≤ U)
        (b : HolomorphicForm X ((W : Set X.space) ∩ D.openComplement) p)
        (u : LogarithmicForm D W (p+1)),
        formRestrict X (Set.inter_subset_inter_left (D.openComplement : Set X.space) hWU) (p+1) a -
          formDerivative X ((W : Set X.space) ∩ D.openComplement) p b = u.val

private abbrev F : P (X := X) ⥤ ModuleSheaf ℂ X.space :=
  SheafifiedLocalExactness.sheafify ℂ X.space

local instance : (F (X := X)).PreservesZeroMorphisms :=
  inferInstanceAs ((SheafifiedLocalExactness.sheafify ℂ X.space).PreservesZeroMorphisms)

private abbrev G := (F (X := X)).mapHomologicalComplex (.up ℤ)

private theorem exact_positive (hPos : PositiveLocalLifts D) (p : ℕ) :
    ((G (X := X)).obj (cokernel (mapInt D))).ExactAt ((p+1 : ℕ) : ℤ) := by
  apply PresheafCokernelExtendNat.exactAt (mapNat D) p
  intro U x hx a ha
  obtain ⟨c,hc⟩ := ha
  have hd : (punctured D).d (p+1) (p+1+1) = puncturedD D (p+1) :=
    CochainComplex.of_d (puncturedFormPresheaf D) (puncturedD D) (p+1)
  rw [hd] at hc
  change c.val = formDerivative X ((U : Set X.space) ∩ D.openComplement) (p+1) a at hc
  obtain ⟨W,hxW,hWU,b,u,he⟩ := hPos p U x hx a c hc
  refine ⟨W,hxW,hWU,b,u,?_⟩
  have hd' : (punctured D).d p (p+1) = puncturedD D p :=
    CochainComplex.of_d (puncturedFormPresheaf D) (puncturedD D) p
  rw [hd']
  exact he

/-- The original degree-zero lift and the native positive-degree
section laws give quasi-isomorphy of the original map. -/
theorem quasiIso (hPos : PositiveLocalLifts D) : QuasiIso (logInclusion D) := by
  letI : Mono (mapInt D) := mapInt_mono D
  letI : (F (X := X)).PreservesMonomorphisms :=
    inferInstanceAs ((SheafifiedLocalExactness.sheafify ℂ X.space).PreservesMonomorphisms)
  letI : PreservesColimitsOfShape WalkingParallelPair (F (X := X)) :=
    (sheafificationAdjunction (Opens.grothendieckTopology X.space)
      (ModuleCat ℂ)).leftAdjoint_preservesColimits.preservesColimitsOfShape
  haveI : Mono ((G (X := X)).map (mapInt D)) := by
    apply HomologicalComplex.mono_of_mono_f
    intro n
    let E := HomologicalComplex.eval (P (X := X)) (.up ℤ) n
    letI : Mono ((mapInt D).f n) := E.map_mono (mapInt D)
    change Mono ((F (X := X)).map ((mapInt D).f n))
    infer_instance
  apply (quasiIso_iff_of_arrow_mk_iso _ _ (LogInclusionLocalComparison.arrowIso D)).mp
  apply QuasiIsoOfLocalQuotient.quasiIso_of_cokernel
  intro n
  have hExact : ((G (X := X)).obj (cokernel (mapInt D))).ExactAt n := by
    by_cases hn : 0 ≤ n
    · obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le hn
      cases q with
      | zero =>
        exact PresheafCokernelLocalLift.exactAt ℂ X.space (mapInt D) 0
          (LogInclusionDegreeZeroSections.localLift_zero D)
      | succ p =>
        exact exact_positive D hPos p
    · exact PresheafCokernelLocalLift.exactAt ℂ X.space (mapInt D) n
        (LogInclusionNonnegative.localLift_negative D (by omega))
  rw [exactAt_iff_isZero_homology]
  let H := homologyFunctor (ModuleSheaf ℂ X.space) (.up ℤ) n
  exact hExact.isZero_homology.of_iso (H.mapIso (PreservesCokernel.iso (G (X := X)) (mapInt D))).symm

#print axioms quasiIso

end CodexAIGC.LogInclusionAssembly
