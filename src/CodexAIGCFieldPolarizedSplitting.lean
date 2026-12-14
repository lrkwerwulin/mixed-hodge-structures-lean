import CodexAIGCFieldRestrictedPolarizations
import CodexAIGCFieldPureSubquotients
noncomputable section
namespace CodexAIGC.MixedHodge
open FieldComplexification FieldPolarization
variable {K V U : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U] {k : ℤ}
  {H : FieldPureHodgeStructure K V k} {J : FieldPureHodgeStructure K U k}
namespace FieldPureHodgeMorphism
@[ext] theorem linear_ext {f g : FieldPureHodgeMorphism H J} (h : f.linear=g.linear) : f=g := by
  cases f; cases g; cases h; rfl
def inverse (f : FieldPureHodgeMorphism H J) (hf : Function.Bijective f.linear) :
    FieldPureHodgeMorphism J H where
  linear := (LinearEquiv.ofBijective f.linear hf).symm.toLinearMap
  preserves := by
    intro p
    let e := (LinearEquiv.ofBijective f.linear hf).baseChange K ℂ V U
    exact strict_inverse_preserves e (H.hodge.step p) (J.hodge.step p) (f.strict_hodge_step p)
end FieldPureHodgeMorphism
namespace FieldPolarization
/-- The retraction is a Hodge morphism, constructed using the nondegenerate restricted form. -/
def retraction (P : FieldPolarization H) (f : FieldPureHodgeMorphism J H)
    (hi : Function.Injective f.linear) : FieldPureHodgeMorphism H J :=
  ((P.restrictedMorphism f).inverse (P.restrictedForm_bijective f hi)).comp (P.orthogonalMorphism f)

/-- Every coefficient-field pure Hodge substructure of a polarized structure is a direct summand. -/
theorem retraction_comp (P : FieldPolarization H) (f : FieldPureHodgeMorphism J H)
    (hi : Function.Injective f.linear) : (P.retraction f hi).comp f = FieldPureHodgeMorphism.id J := by
  apply FieldPureHodgeMorphism.linear_ext
  ext x
  exact (LinearEquiv.ofBijective (P.restrictedMorphism f).linear
    (P.restrictedForm_bijective f hi)).symm_apply_apply x

/-- The complementary kernel is the actual coefficient-field orthogonal complement of the substructure. -/
theorem orthogonal_kernel_eq (P : FieldPolarization H) (f : FieldPureHodgeMorphism J H) :
    LinearMap.ker (P.orthogonalMorphism f).linear =
      (LinearMap.range f.linear).orthogonalBilin P.form := by
  ext x
  constructor
  · intro hx y hy
    obtain ⟨z, rfl⟩ := hy
    have hz : P.form x (f.linear z) = 0 := congrArg (fun t => t z) hx
    change P.form (f.linear z) x = 0
    rw [P.parity_symmetry, hz, mul_zero]
  · intro hx
    apply LinearMap.ext
    intro z
    change P.form x (f.linear z) = 0
    rw [P.parity_symmetry, hx (f.linear z) ⟨z, rfl⟩, mul_zero]

/-- The actual orthogonal complement carries the induced pure Hodge structure. -/
def orthogonalStructure (P : FieldPolarization H) (f : FieldPureHodgeMorphism J H) :
    FieldPureHodgeStructure K (LinearMap.ker (P.orthogonalMorphism f).linear) k :=
  (P.orthogonalMorphism f).kernel

theorem orthogonal_isCompl (P : FieldPolarization H) (f : FieldPureHodgeMorphism J H)
    (hi : Function.Injective f.linear) :
    IsCompl (LinearMap.range f.linear) (LinearMap.ker (P.orthogonalMorphism f).linear) := by
  rw [isCompl_iff, codisjoint_iff]
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hx hk
    obtain ⟨z, rfl⟩ := hx
    have hz : (P.restrictedForm f) z = 0 := hk
    have hzero : z = 0 := (P.restrictedForm_injective f hi) (by simpa using hz)
    simp [hzero]
  · apply top_unique
    intro x _
    let r := (P.retraction f hi).linear x
    have hc : (P.orthogonalMorphism f).linear (f.linear r) =
        (P.orthogonalMorphism f).linear x :=
      (LinearEquiv.ofBijective (P.restrictedMorphism f).linear
        (P.restrictedForm_bijective f hi)).apply_symm_apply _
    refine Submodule.mem_sup.mpr ⟨f.linear r, ⟨r, rfl⟩, x-f.linear r, ?_, ?_⟩
    · change (P.orthogonalMorphism f).linear (x-f.linear r) = 0
      rw [map_sub, hc, sub_self]
    · abel


def orthogonalPolarization (P : FieldPolarization H) (f : FieldPureHodgeMorphism J H) :
    FieldPolarization (P.orthogonalStructure f) :=
  P.restrict (P.orthogonalMorphism f).kernelInclusion Subtype.val_injective
end FieldPolarization
end CodexAIGC.MixedHodge