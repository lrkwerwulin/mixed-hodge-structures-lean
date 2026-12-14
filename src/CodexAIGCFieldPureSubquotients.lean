import CodexAIGCFieldPureMorphisms
import CodexAIGCPureSubquotients

/-! Induced pure structures on the actual rational kernel, range, and cokernel.
Purity is derived from opposedness and preservation; it is never an input. -/

noncomputable section

namespace CodexAIGC.MixedHodge

open FieldComplexification

variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {U V V' : Type*}
  [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V']

theorem field_conjSubmodule_comap_baseChange (i : U →ₗ[K] V)
    (P : Submodule ℂ (FieldComplexification.Carrier (K:=K) V)) :
    conjSubmodule (P.comap (i.baseChange ℂ)) =
      (conjSubmodule P).comap (i.baseChange ℂ) := by
  ext x
  simp [Submodule.mem_comap]


omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem field_kernel_embedding_range (f : V →ₗ[K] V') :
    LinearMap.range ((LinearMap.ker f).subtype.baseChange ℂ) =
      LinearMap.ker (f.baseChange ℂ) := by
  have he : Function.Exact ((LinearMap.ker f).subtype.baseChange ℂ) (f.baseChange ℂ) :=
    Module.Flat.lTensor_exact ℂ f.exact_subtype_ker_map
  exact (LinearMap.exact_iff.mp he).symm

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem field_range_embedding_range (f : V →ₗ[K] V') :
    LinearMap.range ((LinearMap.range f).subtype.baseChange ℂ) =
      LinearMap.range (f.baseChange ℂ) := by
  change (LinearMap.range f).baseChange ℂ = _
  simpa using baseChange_map f (⊤ : Submodule K V)

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem field_quotient_projection_kernel (P : Submodule K V) :
    LinearMap.ker (P.mkQ.baseChange ℂ) = LinearMap.range (P.subtype.baseChange ℂ) := by
  have he : Function.Exact (P.subtype.baseChange ℂ) (P.mkQ.baseChange ℂ) :=
    Module.Flat.lTensor_exact ℂ (LinearMap.exact_subtype_mkQ P)
  exact LinearMap.exact_iff.mp he



omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem field_tensorSubspaceEmbedding_injective (P : Submodule K V) :
    Function.Injective (P.subtype.baseChange ℂ) :=
  Module.Flat.lTensor_preserves_injective_linearMap P.subtype Subtype.val_injective

namespace FieldPureHodgeMorphism

variable [FiniteDimensional K V] [FiniteDimensional K V']
  {k : ℤ} {H : FieldPureHodgeStructure K V k} {H' : FieldPureHodgeStructure K V' k}

/-- The rational kernel with the actual pullback Hodge filtration on its complexification. -/
def kernel (f : FieldPureHodgeMorphism H H') : FieldPureHodgeStructure K (LinearMap.ker f.linear) k where
  hodge := H.hodge.comap ((LinearMap.ker f.linear).subtype.baseChange ℂ)
    (field_tensorSubspaceEmbedding_injective _)
  opposed := by
    intro p
    change IsCompl
      ((H.hodge.step p).comap ((LinearMap.ker f.linear).subtype.baseChange ℂ))
      (conjSubmodule ((H.hodge.step (k - p + 1)).comap
        ((LinearMap.ker f.linear).subtype.baseChange ℂ)))
    rw [field_conjSubmodule_comap_baseChange]
    exact kernel_comap_isCompl _ _ (field_tensorSubspaceEmbedding_injective _)
      (field_kernel_embedding_range f.linear)
      _ _ _ _ (H.opposed p) (H'.opposed p)
      (fun _ hx => f.preserves_step p hx)
      (fun _ hx => f.preserves_conj_step (k - p + 1) hx)

@[simp] theorem kernel_hodge_step (f : FieldPureHodgeMorphism H H') (p : ℤ) :
    f.kernel.hodge.step p =
      (H.hodge.step p).comap ((LinearMap.ker f.linear).subtype.baseChange ℂ) := rfl

/-- The inclusion of the actual rational kernel is a pure Hodge morphism. -/
def kernelInclusion (f : FieldPureHodgeMorphism H H') : FieldPureHodgeMorphism f.kernel H where
  linear := (LinearMap.ker f.linear).subtype
  preserves := by
    intro p
    rintro y ⟨x, hx, rfl⟩
    exact hx

theorem kernelInclusion_comp_linear (f : FieldPureHodgeMorphism H H') :
    f.linear.comp f.kernelInclusion.linear = 0 := by
  ext x
  exact x.property

/-- The actual rational range with its induced subspace filtration. -/
def image (f : FieldPureHodgeMorphism H H') : FieldPureHodgeStructure K (LinearMap.range f.linear) k where
  hodge := H'.hodge.comap ((LinearMap.range f.linear).subtype.baseChange ℂ)
    (field_tensorSubspaceEmbedding_injective _)
  opposed := by
    intro p
    change IsCompl
      ((H'.hodge.step p).comap ((LinearMap.range f.linear).subtype.baseChange ℂ))
      (conjSubmodule ((H'.hodge.step (k - p + 1)).comap
        ((LinearMap.range f.linear).subtype.baseChange ℂ)))
    rw [field_conjSubmodule_comap_baseChange]
    exact range_comap_isCompl _ _ (field_tensorSubspaceEmbedding_injective _)
      (field_range_embedding_range f.linear)
      _ _ _ _ (H.opposed p) (H'.opposed p)
      (fun _ hx => f.preserves_step p hx)
      (fun _ hx => f.preserves_conj_step (k - p + 1) hx)

@[simp] theorem image_hodge_step (f : FieldPureHodgeMorphism H H') (p : ℤ) :
    f.image.hodge.step p =
      (H'.hodge.step p).comap ((LinearMap.range f.linear).subtype.baseChange ℂ) := rfl

def imageInclusion (f : FieldPureHodgeMorphism H H') : FieldPureHodgeMorphism f.image H' where
  linear := (LinearMap.range f.linear).subtype
  preserves := by
    intro p
    rintro y ⟨x, hx, rfl⟩
    exact hx

def imageProjection (f : FieldPureHodgeMorphism H H') : FieldPureHodgeMorphism H f.image where
  linear := f.linear.rangeRestrict
  preserves := by
    intro p
    rintro y ⟨x, hx, rfl⟩
    change (LinearMap.range f.linear).subtype.baseChange ℂ
      (f.linear.rangeRestrict.baseChange ℂ x) ∈ H'.hodge.step p
    have hfac : (LinearMap.range f.linear).subtype.comp f.linear.rangeRestrict = f.linear := rfl
    have heq := congrArg (fun g => g.baseChange ℂ) hfac
    rw [LinearMap.baseChange_comp] at heq
    change (((LinearMap.range f.linear).subtype.baseChange ℂ).comp
      (f.linear.rangeRestrict.baseChange ℂ)) x ∈ H'.hodge.step p
    rw [heq]
    exact f.preserves_step p hx

theorem image_factorization_linear (f : FieldPureHodgeMorphism H H') :
    f.imageInclusion.linear.comp f.imageProjection.linear = f.linear := rfl

/-- The actual rational cokernel with the quotient-image Hodge filtration. -/
def cokernel (f : FieldPureHodgeMorphism H H') :
    FieldPureHodgeStructure K (V' ⧸ LinearMap.range f.linear) k where
  hodge := H'.hodge.map ((LinearMap.range f.linear).mkQ.baseChange ℂ)
    (LinearMap.lTensor_surjective ℂ (LinearMap.range f.linear).mkQ_surjective)
  opposed := by
    intro p
    change IsCompl
      ((H'.hodge.step p).map ((LinearMap.range f.linear).mkQ.baseChange ℂ))
      (conjSubmodule ((H'.hodge.step (k - p + 1)).map
        ((LinearMap.range f.linear).mkQ.baseChange ℂ)))
    rw [conjSubmodule_map]
    have hcomp := f.image.opposed p
    change IsCompl
      ((H'.hodge.step p).comap ((LinearMap.range f.linear).subtype.baseChange ℂ))
      (conjSubmodule ((H'.hodge.step (k - p + 1)).comap
        ((LinearMap.range f.linear).subtype.baseChange ℂ))) at hcomp
    rw [field_conjSubmodule_comap_baseChange] at hcomp
    apply quotient_map_isCompl ((LinearMap.range f.linear).mkQ.baseChange ℂ)
      (LinearMap.lTensor_surjective ℂ (LinearMap.range f.linear).mkQ_surjective)
      _ _ (H'.opposed p)
    exact kernel_split_of_comap_isCompl _ _
      (field_quotient_projection_kernel (LinearMap.range f.linear)).symm _ _ hcomp

@[simp] theorem cokernel_hodge_step (f : FieldPureHodgeMorphism H H') (p : ℤ) :
    f.cokernel.hodge.step p =
      (H'.hodge.step p).map ((LinearMap.range f.linear).mkQ.baseChange ℂ) := rfl

def cokernelProjection (f : FieldPureHodgeMorphism H H') : FieldPureHodgeMorphism H' f.cokernel where
  linear := (LinearMap.range f.linear).mkQ
  preserves := fun _ => le_rfl

theorem cokernelProjection_comp_linear (f : FieldPureHodgeMorphism H H') :
    f.cokernelProjection.linear.comp f.linear = 0 :=
  LinearMap.range_mkQ_comp f.linear

end FieldPureHodgeMorphism

end CodexAIGC.MixedHodge
