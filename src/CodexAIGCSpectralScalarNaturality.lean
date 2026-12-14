import CodexAIGCSpectralScalarExtension
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
section Cast
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
def subspacePairCast (P Q P' Q' : Submodule K V) (hP : P=P') (hQ : Q=Q') :
    GradedQuotient P Q ≃ₗ[K] GradedQuotient P' Q' :=
  LinearEquiv.cast (R := K) (M := fun t : Submodule K V × Submodule K V => GradedQuotient t.1 t.2)
    (show (P,Q)=(P',Q') from Prod.ext hP hQ)
@[simp] theorem subspacePairCast_class (P Q P' Q' : Submodule K V) (hP : P=P') (hQ : Q=Q') (x : P) :
    subspacePairCast P Q P' Q' hP hQ (gradedClass P Q x)=
      gradedClass P' Q' (LinearEquiv.cast (R := K) (M := fun S : Submodule K V => S) hP x) := by
  subst P'
  subst Q'
  rfl
@[simp] theorem subspaceCast_val (P P' : Submodule K V) (hP : P=P') (x : P) :
    (LinearEquiv.cast (R := K) (M := fun S : Submodule K V => S) hP x).val=x.val := by
  subst P'
  rfl
end Cast
namespace FilteredRationalCochainComplex
open Complexification
variable (C : FilteredRationalCochainComplex.{u})

def complexifiedCycleEquiv (r : ℕ) (a n : ℤ) :
    C.toComplexBifiltered.toWeightedCochainComplex.spectralCycles r a n ≃ₗ[ℂ]
      Carrier (C.spectralCycles r a n) :=
  (LinearEquiv.cast (R := ℂ) (M := fun P : Submodule ℂ (Carrier (C.complex.X n)) => P)
    (C.complexified_spectralCycles r a n)).trans
      (Submodule.toBaseChange.toLinearEquiv ℂ (C.spectralCycles r a n)).symm

 theorem complexifiedCycleEquiv_embedding (r : ℕ) (a n : ℤ) :
    ((C.spectralCycles r a n).subtype.baseChange ℂ).comp
      (C.complexifiedCycleEquiv r a n).toLinearMap=
    (C.toComplexBifiltered.toWeightedCochainComplex.spectralCycles r a n).subtype := by
  ext x
  change ((Submodule.toBaseChange.toLinearEquiv ℂ (C.spectralCycles r a n))
    ((Submodule.toBaseChange.toLinearEquiv ℂ (C.spectralCycles r a n)).symm
      (LinearEquiv.cast (R := ℂ) (M := fun P : Submodule ℂ (Carrier (C.complex.X n)) => P)
        (C.complexified_spectralCycles r a n) x))).val=x.val
  rw [LinearEquiv.apply_symm_apply,subspaceCast_val]

 theorem complexifiedPageEquiv_projection (r : ℕ) (a n : ℤ)
    (x : C.toComplexBifiltered.toWeightedCochainComplex.spectralCycles r a n) :
    C.complexifiedPageEquiv r a n (gradedClass _ _ x)=
      complexGradedProjection (C.spectralCycles r a n) (C.spectralBoundaries r a n)
        (C.complexifiedCycleEquiv r a n x) := by
  change generalAmbientGradedComparison _ _
    (subspacePairCast _ _ _ _ (C.complexified_spectralCycles r a n)
      (C.complexified_spectralBoundaries r a n) (gradedClass _ _ x))=_
  rw [subspacePairCast_class]
  have he : LinearEquiv.cast (R := ℂ) (M := fun P : Submodule ℂ (Carrier (C.complex.X n)) => P)
      (C.complexified_spectralCycles r a n) x=
    Submodule.toBaseChange.toLinearEquiv ℂ (C.spectralCycles r a n) (C.complexifiedCycleEquiv r a n x) := by
    exact ((Submodule.toBaseChange.toLinearEquiv ℂ (C.spectralCycles r a n)).apply_symm_apply
      (LinearEquiv.cast (R := ℂ) (M := fun P : Submodule ℂ (Carrier (C.complex.X n)) => P)
        (C.complexified_spectralCycles r a n) x)).symm
  exact (congrArg (fun v : (C.spectralCycles r a n).baseChange ℂ =>
    generalAmbientGradedComparison (C.spectralCycles r a n) (C.spectralBoundaries r a n)
      (gradedClass _ _ v)) he).trans
        (generalAmbientGradedComparison_class _ _ (C.complexifiedCycleEquiv r a n x))

end FilteredRationalCochainComplex
end CodexAIGC.MixedHodge
