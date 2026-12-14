import CodexAIGCManifoldComplexClosedZeroLocallyConstant

/-! Native complex degree-zero de Rham cohomology is the module of
actual complex locally constant functions on the original manifold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
universe u
variable {E H M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def manifoldLocallyConstantComplexZeroForm (f : LocallyConstant M ℂ) :
    SmoothComplexForm (M := M) I 0 :=
  complexFormFromParts I 0
    (manifoldLocallyConstantZeroForm I ⟨fun x => (f x).re,f.isLocallyConstant.comp Complex.re⟩,
     manifoldLocallyConstantZeroForm I ⟨fun x => (f x).im,f.isLocallyConstant.comp Complex.im⟩)

omit [I.Boundaryless] in
theorem manifoldLocallyConstantComplexZeroForm_value (f : LocallyConstant M ℂ) (x : M) :
    manifoldComplexZeroFormValue I (manifoldLocallyConstantComplexZeroForm I f) x = f x := by
  change (complexFormFromParts I 0 _) x (fun i : Fin 0 => Fin.elim0 i) = _
  rw [complexFormFromParts_apply]
  change ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ) = f x
  rw [mul_comm]
  exact Complex.re_add_im _

theorem manifoldLocallyConstantComplexZeroForm_closed (f : LocallyConstant M ℂ) :
    complexExteriorDerivative I (manifoldLocallyConstantComplexZeroForm I f) = 0 := by
  apply (complexFormPartsEquiv I 1).injective
  change complexFormParts I 1 _ = complexFormParts I 1 0
  rw [complexExteriorDerivative_parts,map_zero]
  change (exteriorDerivative I (complexFormParts I 0 (complexFormFromParts I 0 _)).1,
    exteriorDerivative I (complexFormParts I 0 (complexFormFromParts I 0 _)).2) = _
  rw [complexFormParts_fromParts]
  apply Prod.ext
  · exact manifoldLocallyConstantZeroForm_closed I _
  · exact manifoldLocallyConstantZeroForm_closed I _

def manifoldLocallyConstantComplexZeroLinear :
    LocallyConstant M ℂ →ₗ[ℂ] SmoothComplexForm (M := M) I 0 where
  toFun := manifoldLocallyConstantComplexZeroForm I
  map_add' f g := by
    apply manifoldComplexZeroFormValue_injective I
    funext x
    rw [map_add]
    exact manifoldLocallyConstantComplexZeroForm_value I (f+g) x |>.trans
      (congrArg₂ (fun a b => a+b)
        (manifoldLocallyConstantComplexZeroForm_value I f x)
        (manifoldLocallyConstantComplexZeroForm_value I g x)).symm
  map_smul' c f := by
    apply manifoldComplexZeroFormValue_injective I
    funext x
    rw [map_smul]
    exact manifoldLocallyConstantComplexZeroForm_value I (c • f) x |>.trans
      (congrArg (fun a => c • a) (manifoldLocallyConstantComplexZeroForm_value I f x)).symm

def manifoldLocallyConstantComplexClosedZero :
    LocallyConstant M ℂ →ₗ[ℂ] LinearMap.ker (complexExteriorDerivativeLinear (M := M) I 0) :=
  (manifoldLocallyConstantComplexZeroLinear I).codRestrict _
    (manifoldLocallyConstantComplexZeroForm_closed I)

theorem manifoldComplexClosedZeroFunction_surjective :
    Function.Surjective (manifoldComplexClosedZeroFunction (M := M) I) := by
  intro f
  refine ⟨manifoldLocallyConstantComplexClosedZero I f,?_⟩
  apply LocallyConstant.ext
  intro x
  exact manifoldLocallyConstantComplexZeroForm_value I f x

def manifoldComplexClosedZeroLocallyConstantEquiv :
    LinearMap.ker (complexExteriorDerivativeLinear (M := M) I 0) ≃ₗ[ℂ] LocallyConstant M ℂ :=
  LinearEquiv.ofBijective (manifoldComplexClosedZeroFunction I)
    ⟨manifoldComplexClosedZeroFunction_injective I,manifoldComplexClosedZeroFunction_surjective I⟩

def complexManifoldDeRhamZeroLocallyConstantIso :
    (complexManifoldDeRhamComplex (M := M) I).homology 0 ≅ ModuleCat.of ℂ (LocallyConstant M ℂ) := by
  refine (CochainComplex.isoHomologyπ₀ (complexManifoldDeRhamComplex (M := M) I)).symm ≪≫
    ((complexManifoldDeRhamComplex (M := M) I).sc 0).moduleCatCyclesIso ≪≫ ?_
  rw [CategoryTheory.ShortComplex.moduleCatLeftHomologyData_K]
  change ModuleCat.of ℂ (LinearMap.ker
    (((complexManifoldDeRhamComplex (M := M) I).d 0 ((ComplexShape.up ℕ).next 0)).hom)) ≅
      ModuleCat.of ℂ (LocallyConstant M ℂ)
  rw [ComplexShape.next_eq' (ComplexShape.up ℕ)
    (show (ComplexShape.up ℕ).Rel 0 1 from rfl),complexManifoldDeRhamComplex_d]
  exact (manifoldComplexClosedZeroLocallyConstantEquiv I).toModuleIso

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
