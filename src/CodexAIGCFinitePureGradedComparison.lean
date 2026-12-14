import CodexAIGCFinitePureGradedFiltrations

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.FinitePureGradedCat
open Complexification

def weightNumeratorEvaluation (X : FinitePureGradedCat.{u}) (n : ℤ) :
    (X.weightFiltration.step n) →ₗ[ℚ] (X.piece n).carrier :=
  (carrierEvaluation X n).comp (X.weightFiltration.step n).subtype

def weightNumeratorSingle (X : FinitePureGradedCat.{u}) (n : ℤ) :
    (X.piece n).carrier →ₗ[ℚ] X.weightFiltration.step n :=
  (carrierSingle X n).codRestrict _ (by
    intro x k hk
    have hne : k ≠ n := by omega
    simp [carrierSingle,LinearMap.single_apply,Pi.single_eq_of_ne hne])

def gradedEvaluation (X : FinitePureGradedCat.{u}) (n : ℤ) :
    X.weightFiltration.Graded n →ₗ[ℚ] (X.piece n).carrier :=
  (X.weightFiltration.gradedDenominator n).liftQ (X.weightNumeratorEvaluation n) (by
    intro x hx
    exact hx n (by omega))

@[simp] theorem gradedEvaluation_class (X : FinitePureGradedCat.{u}) (n : ℤ)
    (x : X.weightFiltration.step n) :
    X.gradedEvaluation n (gradedClass _ _ x) = (x : RationalCarrier X) n := rfl

def gradedPieceEquiv (X : FinitePureGradedCat.{u}) (n : ℤ) :
    X.weightFiltration.Graded n ≃ₗ[ℚ] (X.piece n).carrier :=
  LinearEquiv.ofBijective (X.gradedEvaluation n) ⟨by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro z hz
    induction z using Submodule.Quotient.induction_on with
    | _ x =>
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      intro k hk
      by_cases he : k = n
      · subst k; exact hz
      · exact x.property k (by omega), by
    intro x
    refine ⟨gradedClass _ _ (X.weightNumeratorSingle n x),?_⟩
    simp [weightNumeratorSingle,carrierSingle,gradedEvaluation_class,
      LinearMap.single_apply]⟩

theorem gradedPieceEquiv_projection (X : FinitePureGradedCat.{u}) (n : ℤ) :
    ((X.gradedPieceEquiv n).toLinearMap.baseChange ℂ).comp
      (complexGradedProjection (X.weightFiltration.step n) (X.weightFiltration.step (n-1))) =
        (X.weightNumeratorEvaluation n).baseChange ℂ := by
  rw [complexGradedProjection_eq_baseChange,← LinearMap.baseChange_comp]
  rfl

theorem weightNumeratorEvaluation_single (X : FinitePureGradedCat.{u}) (n : ℤ) :
    (X.weightNumeratorEvaluation n).comp (X.weightNumeratorSingle n) = LinearMap.id := by
  ext x
  simp [weightNumeratorEvaluation,weightNumeratorSingle,carrierEvaluation,carrierSingle,
    LinearMap.single_apply]

theorem weightSingle_mem_hodge (X : FinitePureGradedCat.{u}) (n p : ℤ)
    (x : Carrier (X.piece n).carrier) (hx : x ∈ (X.piece n).hodge.hodge.step p) :
    ((X.weightFiltration.step n).subtype.baseChange ℂ)
      ((X.weightNumeratorSingle n).baseChange ℂ x) ∈ X.hodgeFiltration.step p := by
  change _ ∈ X.hodgeStep p
  simp only [hodgeStep,Submodule.mem_iInf,Submodule.mem_comap]
  intro k
  by_cases hk : k = n
  · subst k
    have h := congrArg (fun f => f.baseChange ℂ) (X.weightNumeratorEvaluation_single n)
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_id] at h
    rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp]
    change ((X.weightNumeratorEvaluation n).baseChange ℂ)
      ((X.weightNumeratorSingle n).baseChange ℂ x) ∈ (X.piece n).hodge.hodge.step p
    rw [← LinearMap.comp_apply,h]
    exact hx
  · have h : ((X.carrierEvaluation k).comp (X.weightFiltration.step n).subtype).comp
        (X.weightNumeratorSingle n) = 0 := by
      ext v
      simp [carrierEvaluation,weightNumeratorSingle,carrierSingle,LinearMap.single_apply,
        Pi.single_eq_of_ne hk]
    have hc := congrArg (fun f => f.baseChange ℂ) h
    rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp,LinearMap.baseChange_zero] at hc
    rw [← LinearMap.comp_apply,← LinearMap.comp_apply,hc]
    exact Submodule.zero_mem _

theorem inducedHodge_gradedPieceEquiv (X : FinitePureGradedCat.{u}) (n p : ℤ) :
    (inducedGradedHodge X.weightFiltration X.hodgeFiltration n).step p =
      ((X.piece n).hodge.hodge.step p).comap ((X.gradedPieceEquiv n).toLinearMap.baseChange ℂ) := by
  let e := (X.gradedPieceEquiv n).baseChange ℚ ℂ _ _
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    change e (complexGradedProjection _ _ x) ∈ (X.piece n).hodge.hodge.step p
    have hp : e (complexGradedProjection _ _ x) =
        (X.carrierEvaluation n).baseChange ℂ
          ((X.weightFiltration.step n).subtype.baseChange ℂ x) := by
      calc
        _ = (X.weightNumeratorEvaluation n).baseChange ℂ x :=
          congrArg (fun f => f x) (X.gradedPieceEquiv_projection n)
        _ = _ := congrArg (fun f => f x)
          (LinearMap.baseChange_comp (A := ℂ) (X.weightFiltration.step n).subtype (X.carrierEvaluation n))
    change _ ∈ X.hodgeStep p at hx
    simp only [hodgeStep,Submodule.mem_iInf,Submodule.mem_comap] at hx
    exact hp.symm ▸ hx n
  · intro hz
    let x := (X.weightNumeratorSingle n).baseChange ℂ (e z)
    refine ⟨x,X.weightSingle_mem_hodge n p (e z) hz,?_⟩
    apply e.injective
    calc
      _ = (X.weightNumeratorEvaluation n).baseChange ℂ x :=
        congrArg (fun f => f x) (X.gradedPieceEquiv_projection n)
      _ = e z := by
        change (X.weightNumeratorEvaluation n).baseChange ℂ
          ((X.weightNumeratorSingle n).baseChange ℂ (e z)) = e z
        rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,
          X.weightNumeratorEvaluation_single,LinearMap.baseChange_id]
        rfl

/-- A finite rational pure family realizes an actual rational-split mixed Hodge structure. -/
def splitMixed (X : FinitePureGradedCat.{u}) : MixedHodgeStructure (RationalCarrier X) where
  weight := X.weightFiltration
  hodge := X.hodgeFiltration
  graded_pure := by
    intro n p
    rw [X.inducedHodge_gradedPieceEquiv n p,X.inducedHodge_gradedPieceEquiv n (n-p+1)]
    exact ((X.piece n).hodge.transport (X.gradedPieceEquiv n)).opposed p

end CodexAIGC.MixedHodge.FinitePureGradedCat

