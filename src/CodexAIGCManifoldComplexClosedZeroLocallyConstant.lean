import CodexAIGCManifoldDeRhamZeroCohomology
import CodexAIGCManifoldComplexDeRhamComplex

/-! Closed genuine complex zero forms yield actual complex locally
constant functions through both real components. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
universe u
variable {E H M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def manifoldComplexZeroFormValue : SmoothComplexForm (M := M) I 0 →ₗ[ℂ] (M → ℂ) where
  toFun α x := α x (fun i : Fin 0 => Fin.elim0 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [I.Boundaryless] in
theorem manifoldComplexZeroFormValue_injective :
    Function.Injective (manifoldComplexZeroFormValue (M := M) I) := by
  intro α β h
  apply ContMDiffSection.ext
  intro x
  ext v
  have hv : v = (fun i : Fin 0 => Fin.elim0 i) := Subsingleton.elim _ _
  rw [hv]
  exact congrFun h x

theorem complexClosedZeroForm_isLocallyConstant (α : SmoothComplexForm (M := M) I 0)
    (hα : complexExteriorDerivative I α = 0) :
    IsLocallyConstant (manifoldComplexZeroFormValue I α) := by
  have hd := complexExteriorDerivative_parts I α
  rw [hα,map_zero] at hd
  have hr := closedZeroForm_isLocallyConstant I (complexFormParts I 0 α).1
    (congrArg Prod.fst hd).symm
  have hi := closedZeroForm_isLocallyConstant I (complexFormParts I 0 α).2
    (congrArg Prod.snd hd).symm
  have h := hr.comp₂ hi (fun a b => Complex.mk a b)
  convert h using 1
  funext x
  apply Complex.ext <;> rfl

def manifoldComplexClosedZeroFunction :
    LinearMap.ker (complexExteriorDerivativeLinear (M := M) I 0) →ₗ[ℂ] LocallyConstant M ℂ where
  toFun α := ⟨manifoldComplexZeroFormValue I α.val,
    complexClosedZeroForm_isLocallyConstant I α.val α.property⟩
  map_add' α β := by
    apply LocallyConstant.ext
    intro x
    exact congrFun ((manifoldComplexZeroFormValue I).map_add α.val β.val) x
  map_smul' c α := by
    apply LocallyConstant.ext
    intro x
    exact congrFun ((manifoldComplexZeroFormValue I).map_smul c α.val) x

theorem manifoldComplexClosedZeroFunction_injective :
    Function.Injective (manifoldComplexClosedZeroFunction (M := M) I) := by
  intro α β h
  apply Subtype.ext
  apply manifoldComplexZeroFormValue_injective I
  funext x
  exact LocallyConstant.congr_fun h x

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
