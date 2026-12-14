import CodexAIGCFieldMixedStrictness
import CodexAIGCFieldBifilteredStrictness
import CodexAIGCFieldPureSubquotients

/-! Actual mixed kernels, images and cokernels with induced filtrations. -/
noncomputable section
namespace CodexAIGC.MixedHodge
open FieldComplexification
set_option backward.isDefEq.respectTransparency false
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V V' : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']

/-- The actual base change of the quotient map, definitionally matching the root induced filtration. -/
def fieldGradedProjection (P Q : Submodule K V) :
    FieldComplexification.Carrier (K:=K) P →ₗ[ℂ] FieldComplexification.Carrier (K:=K) (GradedQuotient P Q) :=
  (gradedClass P Q).baseChange ℂ
/-- The actual rational graded map of a subspace inclusion. -/
def fieldSubspaceGradedInclusion (W : IncreasingFiltration K V) (P : Submodule K V) (n : ℤ) :
    (W.restrict P).Graded n →ₗ[K] W.Graded n :=
  gradedMap ((W.restrict P).step n) ((W.restrict P).step (n - 1))
    (W.step n) (W.step (n - 1)) P.subtype
    (fun _ hx => hx) (fun _ hx => hx)

omit [FiniteDimensional K V] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ] in
/-- Restricting both adjacent weight subspaces gives an injective map on their genuine quotients. -/
theorem fieldSubspaceGradedInclusion_injective (W : IncreasingFiltration K V)
    (P : Submodule K V) (n : ℤ) : Function.Injective (fieldSubspaceGradedInclusion W P n) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro z hz
  change z = 0
  induction z using Submodule.Quotient.induction_on with
  | _ x =>
    change gradedClass (W.step n) (W.step (n - 1))
      ⟨(x : P), x.property⟩ = 0 at hz
    have hx := (Submodule.Quotient.mk_eq_zero _).mp hz
    exact (Submodule.Quotient.mk_eq_zero _).mpr hx

namespace FieldMixedHodgeStructure
@[simp] theorem weightProjection_field_baseChange (H : FieldMixedHodgeStructure K V) (n : ℤ)
    (x : FieldComplexification.Carrier (K:=K) (H.weight.step n)) :
    H.weightProjection n (Submodule.toBaseChange.toLinearEquiv ℂ (H.weight.step n) x) =
      fieldGradedProjection (H.weight.step n) (H.weight.step (n-1)) x := by
  simpa only [FieldAmbientGraded.complexGradedProjection_eq_baseChange, fieldGradedProjection]
    using H.weightProjection_baseChange n x
end FieldMixedHodgeStructure
namespace FieldMixedHodgeMorphism
variable {H : FieldMixedHodgeStructure K V} {H' : FieldMixedHodgeStructure K V'}

/-- Weight filtration on the actual rational kernel. -/
def kernelWeight (f : FieldMixedHodgeMorphism H H') :
    IncreasingFiltration K (LinearMap.ker f.linear) := H.weight.restrict (LinearMap.ker f.linear)

/-- Hodge filtration on its actual complexification, pulled back along the flat kernel embedding. -/
def kernelHodge (f : FieldMixedHodgeMorphism H H') :
    DecreasingFiltration ℂ (FieldComplexification.Carrier (K:=K) (LinearMap.ker f.linear)) :=
  H.hodge.comap ((LinearMap.ker f.linear).subtype.baseChange ℂ) (field_tensorSubspaceEmbedding_injective _)

/-- Actual inclusion of the rational kernel's graded quotient in the ambient graded quotient. -/
def kernelGradedInclusion (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    f.kernelWeight.Graded n →ₗ[K] H.weight.Graded n :=
  fieldSubspaceGradedInclusion H.weight (LinearMap.ker f.linear) n

theorem kernelGradedInclusion_injective (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    Function.Injective (f.kernelGradedInclusion n) :=
  fieldSubspaceGradedInclusion_injective _ _ _

/-- Strictness of the rational weight filtration identifies the actual graded kernel image. -/
theorem kernelGradedInclusion_range (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    LinearMap.range (f.kernelGradedInclusion n) = LinearMap.ker (f.gradedLinear n) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    change f.gradedLinear n (f.kernelGradedInclusion n x) = 0
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      change gradedClass (H'.weight.step n) (H'.weight.step (n - 1))
        ⟨f.linear (x : LinearMap.ker f.linear), _⟩ = 0
      have hx : f.linear (x : LinearMap.ker f.linear) = 0 := (x : LinearMap.ker f.linear).property
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      change f.linear (x : LinearMap.ker f.linear) ∈ H'.weight.step (n - 1)
      rw [hx]
      exact Submodule.zero_mem _
  · intro hz
    induction z using Submodule.Quotient.induction_on with
    | _ x =>
      change gradedClass (H'.weight.step n) (H'.weight.step (n - 1))
        ⟨f.linear x, _⟩ = 0 at hz
      have hxlower : f.linear x ∈ H'.weight.step (n - 1) :=
        (Submodule.Quotient.mk_eq_zero (relativeSubspace (H'.weight.step n) (H'.weight.step (n - 1)))).mp hz
      obtain ⟨y, hy, hyf⟩ := f.lift_weight_step (n - 1) ⟨x, rfl⟩ hxlower
      have hker : x.val - y ∈ LinearMap.ker f.linear := by
        change f.linear (x.val - y) = 0
        rw [map_sub, hyf, sub_self]
      have hW : x.val - y ∈ H.weight.step n :=
        (H.weight.step n).sub_mem x.property (H.weight.predecessor_le n hy)
      let kx : f.kernelWeight.step n := ⟨⟨x.val - y, hker⟩, hW⟩
      refine ⟨gradedClass (f.kernelWeight.step n) (f.kernelWeight.step (n - 1)) kx, ?_⟩
      change gradedClass (H.weight.step n) (H.weight.step (n - 1))
        ⟨x.val - y, hW⟩ = gradedClass (H.weight.step n) (H.weight.step (n - 1)) x
      apply sub_eq_zero.mp
      rw [← map_sub]
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      change (x.val - y) - x.val ∈ H.weight.step (n - 1)
      have heq : (x.val - y) - x.val = -y := by abel
      rw [heq]
      exact Submodule.neg_mem _ hy

/-- The genuine rational associated graded of the kernel is the kernel of the induced graded map. -/
def kernelGradedEquiv (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    f.kernelWeight.Graded n ≃ₗ[K] LinearMap.ker (f.gradedLinear n) :=
  LinearEquiv.ofBijective
    ((f.kernelGradedInclusion n).codRestrict (LinearMap.ker (f.gradedLinear n)) (by
      intro x
      rw [← f.kernelGradedInclusion_range n]
      exact ⟨x, rfl⟩))
    ⟨by intro x y h; exact f.kernelGradedInclusion_injective n (congrArg Subtype.val h), by
      intro z
      have hz : (z : H.weight.Graded n) ∈ LinearMap.range (f.kernelGradedInclusion n) := by
        rw [f.kernelGradedInclusion_range n]
        exact z.property
      obtain ⟨x, hx⟩ := hz
      exact ⟨x, Subtype.ext hx⟩⟩

end FieldMixedHodgeMorphism
end CodexAIGC.MixedHodge



namespace CodexAIGC.MixedHodge
open FieldComplexification
set_option backward.isDefEq.respectTransparency false
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V V' : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
namespace FieldMixedHodgeMorphism
variable {H : FieldMixedHodgeStructure K V} {H' : FieldMixedHodgeStructure K V'}

/-- Rational map from the kernel's weight numerator to the ambient weight numerator. -/
def kernelWeightNumerator (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    f.kernelWeight.step n →ₗ[K] H.weight.step n :=
  numeratorMap (f.kernelWeight.step n) (H.weight.step n) (LinearMap.ker f.linear).subtype
    (fun _ hx => hx)

theorem kernelWeightNumerator_range (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    LinearMap.range (f.kernelWeightNumerator n) =
      LinearMap.ker (f.linear.comp (H.weight.step n).subtype) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (y : LinearMap.ker f.linear).property
  · intro hx
    exact ⟨⟨⟨x, hx⟩, x.property⟩, Subtype.ext rfl⟩

/-- Flatness gives the corresponding exact kernel on the genuine complexified numerator. -/
theorem kernelWeightNumerator_complex_range (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    LinearMap.range ((f.kernelWeightNumerator n).baseChange ℂ) =
      LinearMap.ker ((f.linear.baseChange ℂ).comp ((H.weight.step n).subtype.baseChange ℂ)) := by
  have hex : Function.Exact (f.kernelWeightNumerator n)
      (f.linear.comp (H.weight.step n).subtype) :=
    LinearMap.exact_iff.mpr (f.kernelWeightNumerator_range n).symm
  have hc := Module.Flat.lTensor_exact ℂ hex
  have he := (LinearMap.exact_iff.mp hc).symm
  rw [← LinearMap.baseChange_comp]
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.baseChange_eq_ltensor]
  constructor
  · rintro ⟨y, rfl⟩
    have h := he.le ⟨y, rfl⟩
    exact h
  · intro hx
    exact he.ge hx

/-- Naturality of the two actual complex numerator embeddings. -/
theorem kernelWeightNumerator_complex_embedding (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    ((H.weight.step n).subtype.baseChange ℂ).comp ((f.kernelWeightNumerator n).baseChange ℂ) =
      ((LinearMap.ker f.linear).subtype.baseChange ℂ).comp
        ((f.kernelWeight.step n).subtype.baseChange ℂ) := by
  ext
  rfl

/-- Naturality of the actual quotient projections. -/
theorem kernelGradedInclusion_complex_projection (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    ((f.kernelGradedInclusion n).baseChange ℂ).comp
      (fieldGradedProjection (f.kernelWeight.step n) (f.kernelWeight.step (n - 1))) =
      (fieldGradedProjection (H.weight.step n) (H.weight.step (n - 1))).comp
        ((f.kernelWeightNumerator n).baseChange ℂ) := by
  ext
  rfl

theorem kernelGradedInclusion_complex_injective (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    Function.Injective ((f.kernelGradedInclusion n).baseChange ℂ) :=
  Module.Flat.lTensor_preserves_injective_linearMap _ (f.kernelGradedInclusion_injective n)

end FieldMixedHodgeMorphism
end CodexAIGC.MixedHodge



namespace CodexAIGC.MixedHodge
open FieldComplexification
set_option backward.isDefEq.respectTransparency false
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V V' : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
namespace FieldMixedHodgeMorphism
variable {H : FieldMixedHodgeStructure K V} {H' : FieldMixedHodgeStructure K V'}

/-- Naturality of the actual ambient weight quotient projection. -/
theorem weightProjection_naturality (f : FieldMixedHodgeMorphism H H') (n : ℤ)
    (x : H.weight.fieldComplexify.step n) :
    (f.gradedLinear n).baseChange ℂ (H.weightProjection n x) =
      H'.weightProjection n ⟨f.linear.baseChange ℂ x, f.weight_complex_map_le n ⟨x, x.property, rfl⟩⟩ := by
  let hP := fun x hx => f.weight_preserves n ⟨x, hx, rfl⟩
  let hQ := fun x hx => f.weight_preserves (n - 1) ⟨x, hx, rfl⟩
  let e := Submodule.toBaseChange.toLinearEquiv ℂ (H.weight.step n)
  let e' := Submodule.toBaseChange.toLinearEquiv ℂ (H'.weight.step n)
  obtain ⟨s, rfl⟩ := e.surjective x
  have hnum : (⟨f.linear.baseChange ℂ (e s), f.weight_complex_map_le n ⟨e s, (e s).property, rfl⟩⟩ :
      H'.weight.fieldComplexify.step n) =
      e' ((numeratorMap (H.weight.step n) (H'.weight.step n) f.linear hP).baseChange ℂ s) := by
    apply Subtype.ext
    change (f.linear.baseChange ℂ) ((H.weight.step n).subtype.baseChange ℂ s) =
      (H'.weight.step n).subtype.baseChange ℂ ((f.gradedNumerator n).baseChange ℂ s)
    exact (LinearMap.congr_fun (f.gradedNumerator_complex_inclusion n) s).symm
  rw [hnum]
  change (f.gradedLinear n).baseChange ℂ (H.weightProjection n (e s)) =
    H'.weightProjection n (Submodule.toBaseChange.toLinearEquiv ℂ (H'.weight.step n)
      ((numeratorMap (H.weight.step n) (H'.weight.step n) f.linear hP).baseChange ℂ s))
  rw [H.weightProjection_field_baseChange, H'.weightProjection_field_baseChange]
  exact LinearMap.congr_fun (f.gradedLinear_complex_projection n) s

end FieldMixedHodgeMorphism
end CodexAIGC.MixedHodge

namespace CodexAIGC.MixedHodge
open FieldComplexification
set_option backward.isDefEq.respectTransparency false
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V V' : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
namespace FieldMixedHodgeMorphism
variable {H : FieldMixedHodgeStructure K V} {H' : FieldMixedHodgeStructure K V'}

/-- Exactness of the actual graded kernel after flat scalar extension. -/
theorem kernelGradedInclusion_complex_range (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    LinearMap.range ((f.kernelGradedInclusion n).baseChange ℂ) =
      LinearMap.ker ((f.gradedLinear n).baseChange ℂ) := by
  have hex : Function.Exact (f.kernelGradedInclusion n) (f.gradedLinear n) :=
    LinearMap.exact_iff.mpr (f.kernelGradedInclusion_range n).symm
  have he := (LinearMap.exact_iff.mp (Module.Flat.lTensor_exact ℂ hex)).symm
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.baseChange_eq_ltensor]
  constructor
  · rintro ⟨y, rfl⟩
    exact he.le ⟨y, rfl⟩
  · intro hx
    exact he.ge hx

/-- The induced graded Hodge filtration on the actual kernel is the pullback filtration on the graded kernel. -/
theorem kernel_inducedFieldGradedHodge_step (f : FieldMixedHodgeMorphism H H') (n p : ℤ) :
    (inducedFieldGradedHodge f.kernelWeight f.kernelHodge n).step p =
      ((H.gradedPure n).hodge.step p).comap ((f.kernelGradedInclusion n).baseChange ℂ) := by
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩
    change (f.kernelGradedInclusion n).baseChange ℂ
      (fieldGradedProjection (f.kernelWeight.step n) (f.kernelWeight.step (n - 1)) s) ∈
        ((H.hodge.step p).comap ((H.weight.step n).subtype.baseChange ℂ)).map
          (fieldGradedProjection (H.weight.step n) (H.weight.step (n - 1)))
    refine ⟨(f.kernelWeightNumerator n).baseChange ℂ s, ?_, ?_⟩
    · change ((H.weight.step n).subtype.baseChange ℂ)
        ((f.kernelWeightNumerator n).baseChange ℂ s) ∈ H.hodge.step p
      rw [← LinearMap.comp_apply, f.kernelWeightNumerator_complex_embedding, LinearMap.comp_apply]
      exact hs
    · exact (congrArg (fun l => l s) (f.kernelGradedInclusion_complex_projection n)).symm
  · intro hz
    obtain ⟨xW, hxF, hxproj⟩ := (H.mem_graded_hodge_iff n p _).mp hz
    have hzero : (f.gradedLinear n).baseChange ℂ ((f.kernelGradedInclusion n).baseChange ℂ z) = 0 := by
      have hmem : (f.kernelGradedInclusion n).baseChange ℂ z ∈
          LinearMap.range ((f.kernelGradedInclusion n).baseChange ℂ) := ⟨z, rfl⟩
      rw [f.kernelGradedInclusion_complex_range n] at hmem
      exact hmem
    have hfW : f.linear.baseChange ℂ xW ∈ H'.weight.fieldComplexify.step (n - 1) := by
      apply (H'.weightProjection_eq_zero n
        ⟨f.linear.baseChange ℂ xW, f.weight_complex_map_le n ⟨xW, xW.property, rfl⟩⟩).mp
      rw [← f.weightProjection_naturality n xW, hxproj]
      exact hzero
    have hfF : f.linear.baseChange ℂ xW ∈ H'.hodge.step p :=
      f.hodge_preserves p ⟨xW, hxF, rfl⟩
    obtain ⟨y, hyF, hyW, hyf⟩ := f.lift_bifiltered_step p (n - 1) ⟨xW, rfl⟩ hfF hfW
    let v := (xW : FieldComplexification.Carrier (K:=K) V) - y
    have hvF : v ∈ H.hodge.step p := (H.hodge.step p).sub_mem hxF hyF
    have hvW : v ∈ H.weight.fieldComplexify.step n :=
      (H.weight.fieldComplexify.step n).sub_mem xW.property
        (H.weight.fieldComplexify.predecessor_le n hyW)
    have hvker : f.linear.baseChange ℂ v = 0 := by
      dsimp [v]
      rw [map_sub, hyf, sub_self]
    let vW : H.weight.fieldComplexify.step n := ⟨v, hvW⟩
    have hvproj : H.weightProjection n vW = (f.kernelGradedInclusion n).baseChange ℂ z := by
      rw [← hxproj]
      apply H.weightProjection_eq_of_sub_mem n vW xW
      change ((xW : FieldComplexification.Carrier (K:=K) V) - y) - xW ∈ H.weight.fieldComplexify.step (n - 1)
      have heq : ((xW : FieldComplexification.Carrier (K:=K) V) - y) - xW = -y := by abel
      rw [heq]
      exact Submodule.neg_mem _ hyW
    let e := Submodule.toBaseChange.toLinearEquiv ℂ (H.weight.step n)
    let t := e.symm vW
    have ht : ((H.weight.step n).subtype.baseChange ℂ) t = v := by
      exact congrArg Subtype.val (e.apply_symm_apply vW)
    have htr : t ∈ LinearMap.range ((f.kernelWeightNumerator n).baseChange ℂ) := by
      rw [f.kernelWeightNumerator_complex_range n]
      change f.linear.baseChange ℂ (((H.weight.step n).subtype.baseChange ℂ) t) = 0
      rw [ht]
      exact hvker
    obtain ⟨s, hs⟩ := htr
    refine ⟨s, ?_, ?_⟩
    · change ((LinearMap.ker f.linear).subtype.baseChange ℂ)
        ((f.kernelWeight.step n).subtype.baseChange ℂ s) ∈ H.hodge.step p
      rw [← LinearMap.comp_apply, ← f.kernelWeightNumerator_complex_embedding, LinearMap.comp_apply, hs, ht]
      exact hvF
    · apply f.kernelGradedInclusion_complex_injective n
      have he : e t = vW := e.apply_symm_apply vW
      calc
        (f.kernelGradedInclusion n).baseChange ℂ
            (fieldGradedProjection (f.kernelWeight.step n) (f.kernelWeight.step (n - 1)) s) =
          fieldGradedProjection (H.weight.step n) (H.weight.step (n - 1))
            ((f.kernelWeightNumerator n).baseChange ℂ s) :=
          congrArg (fun l => l s) (f.kernelGradedInclusion_complex_projection n)
        _ = fieldGradedProjection (H.weight.step n) (H.weight.step (n - 1)) t := congrArg _ hs
        _ = H.weightProjection n (e t) := (H.weightProjection_field_baseChange n t).symm
        _ = (f.kernelGradedInclusion n).baseChange ℂ z := by rw [he]; exact hvproj

/-- The actual kernel acquires mixed graded purity from the corresponding pure graded kernel. -/
def kernel (f : FieldMixedHodgeMorphism H H') : FieldMixedHodgeStructure K (LinearMap.ker f.linear) where
  weight := f.kernelWeight
  hodge := f.kernelHodge
  graded_pure := by
    intro n
    apply FieldPureHodgeStructure.isRealPure_of_isFieldPure
    intro p
    rw [f.kernel_inducedFieldGradedHodge_step n p, f.kernel_inducedFieldGradedHodge_step n (n - p + 1),
      field_conjSubmodule_comap_baseChange]
    exact kernel_comap_isCompl _ _ (f.kernelGradedInclusion_complex_injective n)
      (f.kernelGradedInclusion_complex_range n) _ _ _ _
      ((H.gradedPure n).opposed p) ((H'.gradedPure n).opposed p)
      (fun _ hx => (f.gradedPureMorphism n).preserves_step p hx)
      (fun _ hx => (f.gradedPureMorphism n).preserves_conj_step (n - p + 1) hx)

/-- The genuine rational kernel inclusion preserves both induced filtrations. -/
def kernelInclusion (f : FieldMixedHodgeMorphism H H') : FieldMixedHodgeMorphism f.kernel H where
  linear := (LinearMap.ker f.linear).subtype
  weight_preserves := by
    intro n
    rintro y ⟨x, hx, rfl⟩
    exact hx
  hodge_preserves := by
    intro p
    rintro y ⟨x, hx, rfl⟩
    exact hx

@[simp] theorem kernel_weight_step (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    f.kernel.weight.step n = (H.weight.step n).comap (LinearMap.ker f.linear).subtype := rfl

@[simp] theorem kernel_hodge_step (f : FieldMixedHodgeMorphism H H') (p : ℤ) :
    f.kernel.hodge.step p = (H.hodge.step p).comap ((LinearMap.ker f.linear).subtype.baseChange ℂ) := rfl

end FieldMixedHodgeMorphism
end CodexAIGC.MixedHodge


namespace CodexAIGC.MixedHodge
open FieldComplexification
set_option backward.isDefEq.respectTransparency false
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V V' : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
namespace FieldMixedHodgeMorphism
variable {H : FieldMixedHodgeStructure K V} {H' : FieldMixedHodgeStructure K V'}

def imageWeight (f : FieldMixedHodgeMorphism H H') : IncreasingFiltration K (LinearMap.range f.linear) :=
  H'.weight.restrict (LinearMap.range f.linear)

def imageHodge (f : FieldMixedHodgeMorphism H H') :
    DecreasingFiltration ℂ (FieldComplexification.Carrier (K:=K) (LinearMap.range f.linear)) :=
  H'.hodge.comap ((LinearMap.range f.linear).subtype.baseChange ℂ) (field_tensorSubspaceEmbedding_injective _)

def imageGradedInclusion (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    f.imageWeight.Graded n →ₗ[K] H'.weight.Graded n :=
  fieldSubspaceGradedInclusion H'.weight (LinearMap.range f.linear) n

theorem imageGradedInclusion_injective (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    Function.Injective (f.imageGradedInclusion n) := fieldSubspaceGradedInclusion_injective _ _ _

/-- Strictness identifies the rational associated graded of the actual range. -/
theorem imageGradedInclusion_range (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    LinearMap.range (f.imageGradedInclusion n) = LinearMap.range (f.gradedLinear n) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      obtain ⟨y, hy, hyf⟩ := f.lift_weight_step n (x : LinearMap.range f.linear).property x.property
      refine ⟨gradedClass (H.weight.step n) (H.weight.step (n - 1)) ⟨y, hy⟩, ?_⟩
      change gradedClass (H'.weight.step n) (H'.weight.step (n - 1)) ⟨f.linear y, _⟩ =
        gradedClass (H'.weight.step n) (H'.weight.step (n - 1)) ⟨x, _⟩
      congr 1
      exact Subtype.ext hyf
  · rintro ⟨x, rfl⟩
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      let y : f.imageWeight.step n :=
        ⟨⟨f.linear x, ⟨x, rfl⟩⟩, f.weight_preserves n ⟨x, x.property, rfl⟩⟩
      exact ⟨gradedClass (f.imageWeight.step n) (f.imageWeight.step (n - 1)) y, rfl⟩

def imageGradedEquiv (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    f.imageWeight.Graded n ≃ₗ[K] LinearMap.range (f.gradedLinear n) :=
  LinearEquiv.ofBijective
    ((f.imageGradedInclusion n).codRestrict (LinearMap.range (f.gradedLinear n)) (by
      intro x; rw [← f.imageGradedInclusion_range n]; exact ⟨x, rfl⟩))
    ⟨by intro x y h; exact f.imageGradedInclusion_injective n (congrArg Subtype.val h), by
      intro z
      have hz : (z : H'.weight.Graded n) ∈ LinearMap.range (f.imageGradedInclusion n) := by
        rw [f.imageGradedInclusion_range n]; exact z.property
      obtain ⟨x, hx⟩ := hz
      exact ⟨x, Subtype.ext hx⟩⟩

theorem imageGradedInclusion_complex_injective (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    Function.Injective ((f.imageGradedInclusion n).baseChange ℂ) :=
  Module.Flat.lTensor_preserves_injective_linearMap _ (f.imageGradedInclusion_injective n)

theorem imageGradedInclusion_complex_range (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    LinearMap.range ((f.imageGradedInclusion n).baseChange ℂ) =
      LinearMap.range ((f.gradedLinear n).baseChange ℂ) := by
  have h1 := baseChange_map (f.imageGradedInclusion n) (⊤ : Submodule K (f.imageWeight.Graded n))
  have h2 := baseChange_map (f.gradedLinear n) (⊤ : Submodule K (H.weight.Graded n))
  simp only [Submodule.map_top, Submodule.baseChange_top] at h1 h2
  rw [← h1, ← h2, f.imageGradedInclusion_range]

def imageWeightNumerator (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    f.imageWeight.step n →ₗ[K] H'.weight.step n :=
  numeratorMap (f.imageWeight.step n) (H'.weight.step n) (LinearMap.range f.linear).subtype
    (fun _ hx => hx)

def imageWeightProjection (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    H.weight.step n →ₗ[K] f.imageWeight.step n where
  toFun x := ⟨⟨f.linear x, ⟨x, rfl⟩⟩, f.weight_preserves n ⟨x, x.property, rfl⟩⟩
  map_add' x y := Subtype.ext (Subtype.ext (f.linear.map_add x y))
  map_smul' a x := Subtype.ext (Subtype.ext (f.linear.map_smul a x))

theorem imageWeightNumerator_complex_embedding (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    ((H'.weight.step n).subtype.baseChange ℂ).comp ((f.imageWeightNumerator n).baseChange ℂ) =
      ((LinearMap.range f.linear).subtype.baseChange ℂ).comp
        ((f.imageWeight.step n).subtype.baseChange ℂ) := by ext; rfl

theorem imageWeightProjection_complex_embedding (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    ((LinearMap.range f.linear).subtype.baseChange ℂ).comp
        (((f.imageWeight.step n).subtype.baseChange ℂ).comp ((f.imageWeightProjection n).baseChange ℂ)) =
      (f.linear.baseChange ℂ).comp ((H.weight.step n).subtype.baseChange ℂ) := by ext; rfl

theorem imageGradedInclusion_complex_projection (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    ((f.imageGradedInclusion n).baseChange ℂ).comp
      (fieldGradedProjection (f.imageWeight.step n) (f.imageWeight.step (n - 1))) =
      (fieldGradedProjection (H'.weight.step n) (H'.weight.step (n - 1))).comp
        ((f.imageWeightNumerator n).baseChange ℂ) := by ext; rfl

theorem imageWeightProjection_complex_graded (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    ((f.imageGradedInclusion n).baseChange ℂ).comp
      ((fieldGradedProjection (f.imageWeight.step n) (f.imageWeight.step (n - 1))).comp
        ((f.imageWeightProjection n).baseChange ℂ)) =
      ((f.gradedLinear n).baseChange ℂ).comp
        (fieldGradedProjection (H.weight.step n) (H.weight.step (n - 1))) := by ext; rfl

/-- The Hodge filtration induced on the actual image graded piece is the pure graded image filtration. -/
theorem image_inducedFieldGradedHodge_step (f : FieldMixedHodgeMorphism H H') (n p : ℤ) :
    (inducedFieldGradedHodge f.imageWeight f.imageHodge n).step p =
      ((H'.gradedPure n).hodge.step p).comap ((f.imageGradedInclusion n).baseChange ℂ) := by
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩
    change (f.imageGradedInclusion n).baseChange ℂ
      (fieldGradedProjection (f.imageWeight.step n) (f.imageWeight.step (n - 1)) s) ∈
        ((H'.hodge.step p).comap ((H'.weight.step n).subtype.baseChange ℂ)).map
          (fieldGradedProjection (H'.weight.step n) (H'.weight.step (n - 1)))
    refine ⟨(f.imageWeightNumerator n).baseChange ℂ s, ?_, ?_⟩
    · change ((H'.weight.step n).subtype.baseChange ℂ)
        ((f.imageWeightNumerator n).baseChange ℂ s) ∈ H'.hodge.step p
      rw [← LinearMap.comp_apply, f.imageWeightNumerator_complex_embedding, LinearMap.comp_apply]
      exact hs
    · exact (congrArg (fun l => l s) (f.imageGradedInclusion_complex_projection n)).symm
  · intro hz
    have hzr : (f.imageGradedInclusion n).baseChange ℂ z ∈
        LinearMap.range ((f.gradedLinear n).baseChange ℂ) := by
      rw [← f.imageGradedInclusion_complex_range n]
      exact ⟨z, rfl⟩
    obtain ⟨w, hwF, hwf⟩ := (f.gradedPureMorphism n).lift_hodge_step p hzr hz
    obtain ⟨xW, hxF, hxproj⟩ := (H.mem_graded_hodge_iff n p w).mp hwF
    let e := Submodule.toBaseChange.toLinearEquiv ℂ (H.weight.step n)
    let s := e.symm xW
    have he : e s = xW := e.apply_symm_apply xW
    have hsproj : fieldGradedProjection (H.weight.step n) (H.weight.step (n - 1)) s = w := by
      rw [← H.weightProjection_field_baseChange n s]
      rw [he]
      exact hxproj
    let t := (f.imageWeightProjection n).baseChange ℂ s
    refine ⟨t, ?_, ?_⟩
    · change ((LinearMap.range f.linear).subtype.baseChange ℂ)
        ((f.imageWeight.step n).subtype.baseChange ℂ ((f.imageWeightProjection n).baseChange ℂ s)) ∈
          H'.hodge.step p
      have hval := congrArg (fun l => l s) (f.imageWeightProjection_complex_embedding n)
      simp only [LinearMap.comp_apply] at hval
      rw [hval]
      have hxs : ((H.weight.step n).subtype.baseChange ℂ) s ∈ H.hodge.step p := by
        have hxe : ((H.weight.step n).subtype.baseChange ℂ) s = (xW : FieldComplexification.Carrier (K:=K) V) :=
          congrArg Subtype.val he
        rw [hxe]
        exact hxF
      exact f.hodge_preserves p ⟨_, hxs, rfl⟩
    · apply f.imageGradedInclusion_complex_injective n
      calc
        (f.imageGradedInclusion n).baseChange ℂ
          (fieldGradedProjection (f.imageWeight.step n) (f.imageWeight.step (n - 1)) t) =
            (f.gradedLinear n).baseChange ℂ
              (fieldGradedProjection (H.weight.step n) (H.weight.step (n - 1)) s) :=
          congrArg (fun l => l s) (f.imageWeightProjection_complex_graded n)
        _ = (f.gradedLinear n).baseChange ℂ w := congrArg _ hsproj
        _ = (f.imageGradedInclusion n).baseChange ℂ z := hwf

/-- The actual rational image inherits mixed purity from the pure image of each graded morphism. -/
def image (f : FieldMixedHodgeMorphism H H') : FieldMixedHodgeStructure K (LinearMap.range f.linear) where
  weight := f.imageWeight
  hodge := f.imageHodge
  graded_pure := by
    intro n
    apply FieldPureHodgeStructure.isRealPure_of_isFieldPure
    intro p
    rw [f.image_inducedFieldGradedHodge_step n p, f.image_inducedFieldGradedHodge_step n (n - p + 1),
      field_conjSubmodule_comap_baseChange]
    exact range_comap_isCompl _ _ (f.imageGradedInclusion_complex_injective n)
      (f.imageGradedInclusion_complex_range n) _ _ _ _
      ((H.gradedPure n).opposed p) ((H'.gradedPure n).opposed p)
      (fun _ hx => (f.gradedPureMorphism n).preserves_step p hx)
      (fun _ hx => (f.gradedPureMorphism n).preserves_conj_step (n - p + 1) hx)

def imageInclusion (f : FieldMixedHodgeMorphism H H') : FieldMixedHodgeMorphism f.image H' where
  linear := (LinearMap.range f.linear).subtype
  weight_preserves := by intro n; rintro y ⟨x, hx, rfl⟩; exact hx
  hodge_preserves := by intro p; rintro y ⟨x, hx, rfl⟩; exact hx

def imageProjection (f : FieldMixedHodgeMorphism H H') : FieldMixedHodgeMorphism H f.image where
  linear := f.linear.rangeRestrict
  weight_preserves := by
    intro n
    rintro y ⟨x, hx, rfl⟩
    exact f.weight_preserves n ⟨x, hx, rfl⟩
  hodge_preserves := by
    intro p
    rintro y ⟨x, hx, rfl⟩
    change (LinearMap.range f.linear).subtype.baseChange ℂ (f.linear.rangeRestrict.baseChange ℂ x) ∈ H'.hodge.step p
    have hfac : (LinearMap.range f.linear).subtype.comp f.linear.rangeRestrict = f.linear := rfl
    have he := congrArg (fun g => g.baseChange ℂ) hfac
    rw [LinearMap.baseChange_comp] at he
    change (((LinearMap.range f.linear).subtype.baseChange ℂ).comp
      (f.linear.rangeRestrict.baseChange ℂ)) x ∈ H'.hodge.step p
    rw [he]
    exact f.hodge_preserves p ⟨x, hx, rfl⟩

@[simp] theorem image_weight_step (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    f.image.weight.step n = (H'.weight.step n).comap (LinearMap.range f.linear).subtype := rfl

@[simp] theorem image_hodge_step (f : FieldMixedHodgeMorphism H H') (p : ℤ) :
    f.image.hodge.step p = (H'.hodge.step p).comap ((LinearMap.range f.linear).subtype.baseChange ℂ) := rfl

end FieldMixedHodgeMorphism
end CodexAIGC.MixedHodge



namespace CodexAIGC.MixedHodge
open FieldComplexification
set_option backward.isDefEq.respectTransparency false
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V V' : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
namespace FieldMixedHodgeMorphism
variable {H : FieldMixedHodgeStructure K V} {H' : FieldMixedHodgeStructure K V'}

def cokernelWeight (f : FieldMixedHodgeMorphism H H') :
    IncreasingFiltration K (V' ⧸ LinearMap.range f.linear) := H'.weight.quotient (LinearMap.range f.linear)

def cokernelHodge (f : FieldMixedHodgeMorphism H H') :
    DecreasingFiltration ℂ (FieldComplexification.Carrier (K:=K) (V' ⧸ LinearMap.range f.linear)) :=
  H'.hodge.map ((LinearMap.range f.linear).mkQ.baseChange ℂ)
    ((LinearMap.range f.linear).mkQ.baseChange_surjective ℂ (Submodule.mkQ_surjective _))

def cokernelWeightProjection (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    H'.weight.step n →ₗ[K] f.cokernelWeight.step n :=
  numeratorMap (H'.weight.step n) (f.cokernelWeight.step n) (LinearMap.range f.linear).mkQ
    (fun x hx => ⟨x, hx, rfl⟩)

def cokernelGradedProjection (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    H'.weight.Graded n →ₗ[K] f.cokernelWeight.Graded n :=
  gradedMap (H'.weight.step n) (H'.weight.step (n - 1))
    (f.cokernelWeight.step n) (f.cokernelWeight.step (n - 1)) (LinearMap.range f.linear).mkQ
    (fun x hx => ⟨x, hx, rfl⟩) (fun x hx => ⟨x, hx, rfl⟩)

theorem cokernelGradedProjection_surjective (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    Function.Surjective (f.cokernelGradedProjection n) := by
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ x =>
    obtain ⟨y, hy, hyq⟩ := x.property
    refine ⟨gradedClass (H'.weight.step n) (H'.weight.step (n - 1)) ⟨y, hy⟩, ?_⟩
    change gradedClass (f.cokernelWeight.step n) (f.cokernelWeight.step (n - 1))
      ⟨(LinearMap.range f.linear).mkQ y, _⟩ =
      gradedClass (f.cokernelWeight.step n) (f.cokernelWeight.step (n - 1)) x
    congr 1
    exact Subtype.ext hyq

/-- The actual graded quotient map kills exactly the pure graded image. -/
theorem cokernelGradedProjection_kernel (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    LinearMap.ker (f.cokernelGradedProjection n) = LinearMap.range (f.gradedLinear n) := by
  ext z
  constructor
  · intro hz
    induction z using Submodule.Quotient.induction_on with
    | _ x =>
      change gradedClass (f.cokernelWeight.step n) (f.cokernelWeight.step (n - 1))
        ⟨(LinearMap.range f.linear).mkQ x, _⟩ = 0 at hz
      have hxlower : (LinearMap.range f.linear).mkQ x ∈ f.cokernelWeight.step (n - 1) :=
        (Submodule.Quotient.mk_eq_zero
          (relativeSubspace (f.cokernelWeight.step n) (f.cokernelWeight.step (n - 1)))).mp hz
      obtain ⟨y, hy, hyq⟩ := hxlower
      have hr : x.val - y ∈ LinearMap.range f.linear := by
        apply (Submodule.Quotient.mk_eq_zero (LinearMap.range f.linear)).mp
        change (LinearMap.range f.linear).mkQ (x.val - y) = 0
        rw [map_sub, hyq, sub_self]
      have hW : x.val - y ∈ H'.weight.step n :=
        (H'.weight.step n).sub_mem x.property (H'.weight.predecessor_le n hy)
      obtain ⟨t, ht, htf⟩ := f.lift_weight_step n hr hW
      refine ⟨gradedClass (H.weight.step n) (H.weight.step (n - 1)) ⟨t, ht⟩, ?_⟩
      change gradedClass (H'.weight.step n) (H'.weight.step (n - 1)) ⟨f.linear t, _⟩ =
        gradedClass (H'.weight.step n) (H'.weight.step (n - 1)) x
      apply sub_eq_zero.mp
      rw [← map_sub]
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      change f.linear t - x.val ∈ H'.weight.step (n - 1)
      rw [htf]
      have heq : (x.val - y) - x.val = -y := by abel
      rw [heq]
      exact Submodule.neg_mem _ hy
  · rintro ⟨x, rfl⟩
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      change gradedClass (f.cokernelWeight.step n) (f.cokernelWeight.step (n - 1))
        ⟨(LinearMap.range f.linear).mkQ (f.linear x), _⟩ = 0
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      have hfzero : (LinearMap.range f.linear).mkQ (f.linear x) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
      change (LinearMap.range f.linear).mkQ (f.linear x) ∈ f.cokernelWeight.step (n - 1)
      rw [hfzero]
      exact Submodule.zero_mem _

/-- The rational associated graded of the actual cokernel is the cokernel of the graded morphism. -/
def cokernelGradedEquiv (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    f.cokernelWeight.Graded n ≃ₗ[K] (H'.weight.Graded n ⧸ LinearMap.range (f.gradedLinear n)) := by
  let g := (LinearMap.range (f.gradedLinear n)).liftQ (f.cokernelGradedProjection n)
    (by rw [f.cokernelGradedProjection_kernel n])
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨x, hx⟩ := f.cokernelGradedProjection_surjective n z
    exact ⟨(LinearMap.range (f.gradedLinear n)).mkQ x, hx⟩
  have hgi : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro z hz
    change z = 0
    induction z using Submodule.Quotient.induction_on with
    | _ x =>
      change f.cokernelGradedProjection n x = 0 at hz
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      rw [← f.cokernelGradedProjection_kernel n]
      exact hz
  exact (LinearEquiv.ofBijective g ⟨hgi, hg⟩).symm

theorem cokernelGradedProjection_complex_surjective (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    Function.Surjective ((f.cokernelGradedProjection n).baseChange ℂ) :=
  (f.cokernelGradedProjection n).baseChange_surjective ℂ (f.cokernelGradedProjection_surjective n)

theorem cokernelGradedProjection_complex_kernel (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    LinearMap.ker ((f.cokernelGradedProjection n).baseChange ℂ) =
      LinearMap.range ((f.gradedLinear n).baseChange ℂ) := by
  have hex : Function.Exact (f.gradedLinear n) (f.cokernelGradedProjection n) :=
    LinearMap.exact_iff.mpr (f.cokernelGradedProjection_kernel n)
  have he := LinearMap.exact_iff.mp (Module.Flat.lTensor_exact ℂ hex)
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.baseChange_eq_ltensor]
  constructor
  · intro hx
    exact he.le hx
  · rintro ⟨y, rfl⟩
    exact he.ge ⟨y, rfl⟩

end FieldMixedHodgeMorphism
end CodexAIGC.MixedHodge


namespace CodexAIGC.MixedHodge
open FieldComplexification
set_option backward.isDefEq.respectTransparency false
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V V' : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
namespace FieldMixedHodgeMorphism
variable {H : FieldMixedHodgeStructure K V} {H' : FieldMixedHodgeStructure K V'}

theorem cokernelWeightProjection_surjective (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    Function.Surjective (f.cokernelWeightProjection n) := by
  intro z
  obtain ⟨x, hx, hxq⟩ := z.property
  exact ⟨⟨x, hx⟩, Subtype.ext hxq⟩

theorem cokernelWeightProjection_complex_embedding (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    ((f.cokernelWeight.step n).subtype.baseChange ℂ).comp
      ((f.cokernelWeightProjection n).baseChange ℂ) =
      ((LinearMap.range f.linear).mkQ.baseChange ℂ).comp ((H'.weight.step n).subtype.baseChange ℂ) := by
  ext
  rfl

theorem cokernelGradedProjection_complex_projection (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    ((f.cokernelGradedProjection n).baseChange ℂ).comp
      (fieldGradedProjection (H'.weight.step n) (H'.weight.step (n - 1))) =
      (fieldGradedProjection (f.cokernelWeight.step n) (f.cokernelWeight.step (n - 1))).comp
        ((f.cokernelWeightProjection n).baseChange ℂ) := by
  ext
  rfl

/-- Taking the actual cokernel commutes with the induced graded Hodge filtration. -/
theorem cokernel_inducedFieldGradedHodge_step (f : FieldMixedHodgeMorphism H H') (n p : ℤ) :
    (inducedFieldGradedHodge f.cokernelWeight f.cokernelHodge n).step p =
      ((H'.gradedPure n).hodge.step p).map ((f.cokernelGradedProjection n).baseChange ℂ) := by
  ext z
  constructor
  · rintro ⟨t, htF, rfl⟩
    let raw := ((f.cokernelWeight.step n).subtype.baseChange ℂ) t
    have hrawF : raw ∈ (H'.hodge.step p).map ((LinearMap.range f.linear).mkQ.baseChange ℂ) := htF
    have hrawW : raw ∈ (H'.weight.fieldComplexify.step n).map ((LinearMap.range f.linear).mkQ.baseChange ℂ) := by
      have hmem : raw ∈ (f.cokernelWeight.step n).baseChange ℂ := ⟨t, rfl⟩
      change raw ∈ ((H'.weight.step n).map (LinearMap.range f.linear).mkQ).baseChange ℂ at hmem
      rw [baseChange_map] at hmem
      exact hmem
    have hraw : raw ∈ (H'.hodge.step p ⊓ H'.weight.fieldComplexify.step n).map
        ((LinearMap.range f.linear).mkQ.baseChange ℂ) := by
      rw [f.cokernel_bifiltered_map_eq p n]
      exact ⟨hrawF, hrawW⟩
    obtain ⟨x, ⟨hxF, hxW⟩, hxq⟩ := hraw
    let xW : H'.weight.fieldComplexify.step n := ⟨x, hxW⟩
    let e := Submodule.toBaseChange.toLinearEquiv ℂ (H'.weight.step n)
    let s := e.symm xW
    have hxs : ((H'.weight.step n).subtype.baseChange ℂ) s = x :=
      congrArg Subtype.val (e.apply_symm_apply xW)
    have hst : (f.cokernelWeightProjection n).baseChange ℂ s = t := by
      apply field_tensorSubspaceEmbedding_injective (f.cokernelWeight.step n)
      have h := congrArg (fun l => l s) (f.cokernelWeightProjection_complex_embedding n)
      simp only [LinearMap.comp_apply] at h
      rw [h, hxs]
      exact hxq
    refine ⟨fieldGradedProjection (H'.weight.step n) (H'.weight.step (n - 1)) s, ?_, ?_⟩
    · refine ⟨s, ?_, rfl⟩
      change ((H'.weight.step n).subtype.baseChange ℂ) s ∈ H'.hodge.step p
      rw [hxs]
      exact hxF
    · calc
        (f.cokernelGradedProjection n).baseChange ℂ
            (fieldGradedProjection (H'.weight.step n) (H'.weight.step (n - 1)) s) =
          fieldGradedProjection (f.cokernelWeight.step n) (f.cokernelWeight.step (n - 1))
            ((f.cokernelWeightProjection n).baseChange ℂ s) :=
          congrArg (fun l => l s) (f.cokernelGradedProjection_complex_projection n)
        _ = fieldGradedProjection (f.cokernelWeight.step n) (f.cokernelWeight.step (n - 1)) t := congrArg _ hst
  · rintro ⟨w, hwF, rfl⟩
    obtain ⟨s, hsF, hsproj⟩ := hwF
    let t := (f.cokernelWeightProjection n).baseChange ℂ s
    refine ⟨t, ?_, ?_⟩
    · change ((f.cokernelWeight.step n).subtype.baseChange ℂ) t ∈
        (H'.hodge.step p).map ((LinearMap.range f.linear).mkQ.baseChange ℂ)
      refine ⟨((H'.weight.step n).subtype.baseChange ℂ) s, hsF, ?_⟩
      exact (congrArg (fun l => l s) (f.cokernelWeightProjection_complex_embedding n)).symm
    · rw [← hsproj]
      exact (congrArg (fun l => l s) (f.cokernelGradedProjection_complex_projection n)).symm

/-- The actual rational cokernel inherits purity on its actual graded quotients. -/
def cokernel (f : FieldMixedHodgeMorphism H H') : FieldMixedHodgeStructure K (V' ⧸ LinearMap.range f.linear) where
  weight := f.cokernelWeight
  hodge := f.cokernelHodge
  graded_pure := by
    intro n
    apply FieldPureHodgeStructure.isRealPure_of_isFieldPure
    intro p
    rw [f.cokernel_inducedFieldGradedHodge_step n p,
      f.cokernel_inducedFieldGradedHodge_step n (n - p + 1), conjSubmodule_map]
    let i := (LinearMap.range (f.gradedLinear n)).subtype.baseChange ℂ
    let q := (f.cokernelGradedProjection n).baseChange ℂ
    have hr : LinearMap.range i = LinearMap.ker q := by
      rw [f.cokernelGradedProjection_complex_kernel n]
      exact field_range_embedding_range (f.gradedLinear n)
    have himage : IsCompl (((H'.gradedPure n).hodge.step p).comap i)
        ((conjSubmodule ((H'.gradedPure n).hodge.step (n - p + 1))).comap i) := by
      have h := (f.gradedPureMorphism n).image.opposed p
      rw [FieldPureHodgeMorphism.image_hodge_step, FieldPureHodgeMorphism.image_hodge_step,
        field_conjSubmodule_comap_baseChange] at h
      exact h
    exact quotient_map_isCompl q (f.cokernelGradedProjection_complex_surjective n)
      _ _ ((H'.gradedPure n).opposed p) (kernel_split_of_comap_isCompl i q hr _ _ himage)

def cokernelProjection (f : FieldMixedHodgeMorphism H H') : FieldMixedHodgeMorphism H' f.cokernel where
  linear := (LinearMap.range f.linear).mkQ
  weight_preserves := by intro n; exact le_rfl
  hodge_preserves := by intro p; exact le_rfl

@[simp] theorem cokernel_weight_step (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    f.cokernel.weight.step n = (H'.weight.step n).map (LinearMap.range f.linear).mkQ := rfl

@[simp] theorem cokernel_hodge_step (f : FieldMixedHodgeMorphism H H') (p : ℤ) :
    f.cokernel.hodge.step p = (H'.hodge.step p).map ((LinearMap.range f.linear).mkQ.baseChange ℂ) := rfl

end FieldMixedHodgeMorphism
end CodexAIGC.MixedHodge

namespace CodexAIGC.MixedHodge
open FieldComplexification
set_option backward.isDefEq.respectTransparency false
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V V' : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
namespace FieldMixedHodgeMorphism
variable {H : FieldMixedHodgeStructure K V} {H' : FieldMixedHodgeStructure K V'}

/-- The actual rational graded kernel equivalence also identifies the pure Hodge filtrations. -/
theorem kernelGradedEquiv_hodge_step (f : FieldMixedHodgeMorphism H H') (n p : ℤ) :
    (f.kernel.gradedPure n).hodge.step p =
      ((f.gradedPureMorphism n).kernel.hodge.step p).comap
        ((f.kernelGradedEquiv n).baseChange K ℂ _ _).toLinearMap := by
  rw [FieldPureHodgeMorphism.kernel_hodge_step, ← Submodule.comap_comp]
  change (inducedFieldGradedHodge f.kernelWeight f.kernelHodge n).step p = _
  rw [f.kernel_inducedFieldGradedHodge_step]
  congr 1
  ext
  rfl

/-- The actual rational graded image equivalence also identifies the pure Hodge filtrations. -/
theorem imageGradedEquiv_hodge_step (f : FieldMixedHodgeMorphism H H') (n p : ℤ) :
    (f.image.gradedPure n).hodge.step p =
      ((f.gradedPureMorphism n).image.hodge.step p).comap
        ((f.imageGradedEquiv n).baseChange K ℂ _ _).toLinearMap := by
  rw [FieldPureHodgeMorphism.image_hodge_step, ← Submodule.comap_comp]
  change (inducedFieldGradedHodge f.imageWeight f.imageHodge n).step p = _
  rw [f.image_inducedFieldGradedHodge_step]
  congr 1
  ext
  rfl

/-- The inverse graded cokernel equivalence intertwines the two canonical rational quotient projections. -/
theorem cokernelGradedEquiv_symm_projection (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    (f.cokernelGradedEquiv n).symm.toLinearMap.comp (LinearMap.range (f.gradedLinear n)).mkQ =
      f.cokernelGradedProjection n := by
  ext
  rfl

/-- The actual graded cokernel and pure graded cokernel have the same Hodge filtration under comparison. -/
theorem cokernelGradedEquiv_hodge_step (f : FieldMixedHodgeMorphism H H') (n p : ℤ) :
    (f.cokernel.gradedPure n).hodge.step p =
      ((f.gradedPureMorphism n).cokernel.hodge.step p).map
        (((f.cokernelGradedEquiv n).symm).baseChange K ℂ _ _).toLinearMap := by
  rw [FieldPureHodgeMorphism.cokernel_hodge_step, ← Submodule.map_comp]
  have he : (((f.cokernelGradedEquiv n).symm).baseChange K ℂ _ _).toLinearMap.comp
      ((LinearMap.range (f.gradedLinear n)).mkQ.baseChange ℂ) =
      (f.cokernelGradedProjection n).baseChange ℂ := by
    have h := congrArg (fun l => l.baseChange ℂ) (f.cokernelGradedEquiv_symm_projection n)
    rw [LinearMap.baseChange_comp] at h
    exact h
  change (f.cokernel.gradedPure n).hodge.step p = ((H'.gradedPure n).hodge.step p).map
    ((((f.cokernelGradedEquiv n).symm).baseChange K ℂ _ _).toLinearMap.comp
      ((LinearMap.range (f.gradedLinear n)).mkQ.baseChange ℂ))
  rw [he]
  exact f.cokernel_inducedFieldGradedHodge_step n p

end FieldMixedHodgeMorphism
end CodexAIGC.MixedHodge

