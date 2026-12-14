import CodexAIGCKahlerGivenHermitianInner

/-! Selection of a paired orthonormal frame from intrinsic finite Hermitian
covector data. The selected frame induces exactly the supplied metric and J.
 -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open ExteriorFrameMetric
variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]

namespace GivenHermitianJ

theorem exists_pairedFrame (h : GivenHermitianJ M) :
    ∃ (n : ℕ) (b : PairedFrame n M),
      basisMetric b = h.metric ∧ frameComplexStructure b = h.complexStructure ∧
      (∀ a, b (a,1) = h.complexStructure (b (a,0))) := by
  classical
  letI := h.complexModule
  letI : IsScalarTower ℝ ℂ M := h.complexScalarTower
  letI : InnerProductSpace.Core ℂ M := h.complexInnerCore
  letI : NormedAddCommGroup M := InnerProductSpace.Core.toNormedAddCommGroup (𝕜:=ℂ) (F:=M)
  letI : NormedSpace ℂ M := InnerProductSpace.Core.toNormedSpace (𝕜:=ℂ) (F:=M)
  letI : InnerProductSpace ℂ M := InnerProductSpace.ofCore (𝕜:=ℂ) (F:=M)
    (inferInstance : PreInnerProductSpace.Core ℂ M)
  letI : FiniteDimensional ℂ M := Module.Finite.of_restrictScalars_finite ℝ ℂ M
  let n := Module.finrank ℂ M
  let e : OrthonormalBasis (Fin n) ℂ M := stdOrthonormalBasis ℂ M
  let b : PairedFrame n M := Complex.basisOneI.smulTower' e.toBasis
  have hb0 : ∀ a, b (a,0)=e a := by
    intro a
    change (Complex.basisOneI.smulTower' e.toBasis) (a,0)=e a
    rw [Module.Basis.smulTower'_apply,Complex.coe_basisOneI]
    simp
  have hb1 : ∀ a, b (a,1)=h.complexStructure (e a) := by
    intro a
    change (Complex.basisOneI.smulTower' e.toBasis) (a,1)=h.complexStructure (e a)
    rw [Module.Basis.smulTower'_apply,Complex.coe_basisOneI]
    rw [h.complex_smul_formula]
    simp
  have hr : ∀ a c, h.metric (e a) (e c)=if a=c then 1 else 0 := by
    intro a c
    have he := congrArg Complex.re (e.inner_eq_ite a c)
    change h.metric (e a) (e c)=(if a=c then (1:ℂ) else 0).re at he
    simpa only [apply_ite,Complex.one_re,Complex.zero_re] using he
  have hi : ∀ a c, h.metric (h.complexStructure (e a)) (e c)=0 := by
    intro a c
    have he := congrArg Complex.im (e.inner_eq_ite a c)
    change h.metric (h.complexStructure (e a)) (e c)=(if a=c then (1:ℂ) else 0).im at he
    simpa only [apply_ite,Complex.one_im,Complex.zero_im,ite_self] using he
  have hj : ∀ a c, h.metric (e a) (h.complexStructure (e c))=0 := by
    intro a c
    rw [h.symmetric]
    exact hi c a
  have hmetric : h.metric=basisMetric b := by
    apply basisMetric_unique
    rintro ⟨a,i⟩ ⟨c,j⟩
    fin_cases i <;> fin_cases j <;>
      simp [hb0,hb1,h.isometry,hr,hi,hj]
  have hJ : frameComplexStructure b=h.complexStructure := by
    apply b.ext
    rintro ⟨a,i⟩
    fin_cases i
    · change frameComplexStructure b (b (a,0))=h.complexStructure (b (a,0))
      rw [frameComplexStructure_zero,hb1,hb0]
    · change frameComplexStructure b (b (a,1))=h.complexStructure (b (a,1))
      rw [frameComplexStructure_one,hb0,hb1,h.squared_apply]
  exact ⟨n,b,hmetric.symm,hJ,fun a => by rw [hb1,hb0]⟩
end GivenHermitianJ
end CodexAIGC.MixedHodge.KahlerCovectorOperators