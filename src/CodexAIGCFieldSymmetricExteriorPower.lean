import CodexAIGCFieldTensorPowerFiltration
import CodexAIGCFieldExteriorPowerAlgebra
/-! Actual field-coefficient quotients; prepared sources require compilation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge
open FieldComplexification FieldTensor FieldTensorPowers
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

omit [Algebra K ℂ] [IsScalarTower K ℝ ℂ] in
/-- Real coefficient fields have characteristic zero because their algebra map to ℝ is injective. -/
private instance realCoefficientCharZero : CharZero K where
  cast_injective n m h := by
    have hr := congrArg (algebraMap K ℝ) h
    exact Nat.cast_injective (by simpa only [map_natCast] using hr : (n : ℝ) = m)
namespace FieldPureHodgeMorphism
variable {A B : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup B] [Module K B] [FiniteDimensional K B] {k : ℤ}
  {H : FieldPureHodgeStructure K A k} {G : FieldPureHodgeStructure K B k}

/-- The genuine image of a pure morphism splits across every opposed pair. -/
theorem range_split_opposed (f : FieldPureHodgeMorphism H G) (p : ℤ) :
    LinearMap.range (f.linear.baseChange ℂ) =
      (LinearMap.range (f.linear.baseChange ℂ) ⊓ G.hodge.step p) ⊔
      (LinearMap.range (f.linear.baseChange ℂ) ⊓ FieldComplexification.conjSubmodule (G.hodge.step (k-p+1))) := by
  have h := f.image.opposed p
  change IsCompl ((G.hodge.step p).comap ((LinearMap.range f.linear).subtype.baseChange ℂ))
    (FieldComplexification.conjSubmodule ((G.hodge.step (k-p+1)).comap
      ((LinearMap.range f.linear).subtype.baseChange ℂ))) at h
  rw [field_conjSubmodule_comap_baseChange] at h
  have hs := congrArg (fun P => P.map ((LinearMap.range f.linear).subtype.baseChange ℂ)) h.sup_eq_top
  rw [Submodule.map_sup,Submodule.map_comap_eq,Submodule.map_comap_eq,
    Submodule.map_top,field_range_embedding_range] at hs
  exact hs.symm

end FieldPureHodgeMorphism
namespace FieldPureHodgeStructure
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {k : ℤ}

def tensorPowerPermutationDifference (H : FieldPureHodgeStructure K V k) (n : ℕ)
    (e : Equiv.Perm (Fin n)) : FieldPureHodgeMorphism (H.tensorPower n) (H.tensorPower n) where
  linear := (PiTensorProduct.reindex K (fun _ : Fin n => V) e).toLinearMap - LinearMap.id
  preserves := by
    intro p
    rintro y ⟨x,hx,rfl⟩
    rw [LinearMap.baseChange_sub,LinearMap.sub_apply,LinearMap.baseChange_id,LinearMap.id_apply]
    exact Submodule.sub_mem _ ((H.tensorPowerPermutation n e).preserves_step p hx) hx

end FieldPureHodgeStructure
namespace FieldPureHodgeStructure
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {k : ℤ}

private theorem symmetric_kernel_split (H : FieldPureHodgeStructure K V k) (n : ℕ) (p : ℤ) :
    LinearMap.ker ((SymmetricPower.mk K (Fin n) V).baseChange ℂ) =
      (LinearMap.ker ((SymmetricPower.mk K (Fin n) V).baseChange ℂ)⊓(H.tensorPower n).hodge.step p)⊔
      (LinearMap.ker ((SymmetricPower.mk K (Fin n) V).baseChange ℂ)⊓
        FieldComplexification.conjSubmodule ((H.tensorPower n).hodge.step ((n:ℤ)*k-p+1))) := by
  rw [FieldSymmetricPower.complex_kernel_mk]
  apply iSup_split_of_each
  intro e
  exact (H.tensorPowerPermutationDifference n e).range_split_opposed p

/-- The actual rational symmetric power, with quotient-image filtration and derived opposedness. -/
def symmetricPower (H : FieldPureHodgeStructure K V k) (n : ℕ) :
    FieldPureHodgeStructure K (SymmetricPower K (Fin n) V) ((n:ℤ)*k) where
  hodge := (H.tensorPower n).hodge.map ((SymmetricPower.mk K (Fin n) V).baseChange ℂ)
    (LinearMap.lTensor_surjective ℂ (LinearMap.range_eq_top.mp (SymmetricPower.range_mk K (Fin n) V)))
  opposed := by
    intro p
    change IsCompl (((H.tensorPower n).hodge.step p).map _)
      (FieldComplexification.conjSubmodule (((H.tensorPower n).hodge.step ((n:ℤ)*k-p+1)).map _))
    rw [FieldComplexification.conjSubmodule_map]
    have hq : Function.Surjective ((SymmetricPower.mk K (Fin n) V).baseChange ℂ) := by
      simpa only [LinearMap.baseChange_eq_ltensor] using
        (LinearMap.lTensor_surjective ℂ (LinearMap.range_eq_top.mp (SymmetricPower.range_mk K (Fin n) V)))
    exact quotient_map_isCompl ((SymmetricPower.mk K (Fin n) V).baseChange ℂ) hq
      ((H.tensorPower n).hodge.step p)
      (FieldComplexification.conjSubmodule ((H.tensorPower n).hodge.step ((n:ℤ)*k-p+1)))
      ((H.tensorPower n).opposed p) (H.symmetric_kernel_split n p)

@[simp] theorem symmetricPower_hodge_step (H : FieldPureHodgeStructure K V k) (n : ℕ) (p : ℤ) :
    (H.symmetricPower n).hodge.step p = ((H.tensorPower n).hodge.step p).map
      ((SymmetricPower.mk K (Fin n) V).baseChange ℂ) := rfl

/-- The genuine quotient projection to the symmetric power is a pure Hodge morphism. -/
def symmetricPowerProjection (H : FieldPureHodgeStructure K V k) (n : ℕ) :
    FieldPureHodgeMorphism (H.tensorPower n) (H.symmetricPower n) where
  linear := SymmetricPower.mk K (Fin n) V
  preserves := by intro p;exact le_rfl

end FieldPureHodgeStructure
namespace FieldPureHodgeStructure
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {k : ℤ}

/-- The genuine swap antisymmetry relation operator preserves the tensor-power pure structure. -/
def tensorPowerSwapRelation (H : FieldPureHodgeStructure K V k) (n : ℕ)
    (ij : FieldExteriorPower.SwapIndex n) : FieldPureHodgeMorphism (H.tensorPower n) (H.tensorPower n) where
  linear := (PiTensorProduct.reindex K (fun _ : Fin n => V) (Equiv.swap ij.val.1 ij.val.2)).toLinearMap+
    LinearMap.id
  preserves := by
    intro p
    rintro y ⟨x,hx,rfl⟩
    rw [LinearMap.baseChange_add,LinearMap.add_apply,LinearMap.baseChange_id,LinearMap.id_apply]
    exact Submodule.add_mem _
      ((H.tensorPowerPermutation n (Equiv.swap ij.val.1 ij.val.2)).preserves_step p hx) hx

private theorem exterior_kernel_split (H : FieldPureHodgeStructure K V k) (n : ℕ) (p : ℤ) :
    LinearMap.ker ((FieldExteriorPower.mk (K := K) (V := V) n).baseChange ℂ) =
      (LinearMap.ker ((FieldExteriorPower.mk (K := K) (V := V) n).baseChange ℂ)⊓(H.tensorPower n).hodge.step p)⊔
      (LinearMap.ker ((FieldExteriorPower.mk (K := K) (V := V) n).baseChange ℂ)⊓
        FieldComplexification.conjSubmodule ((H.tensorPower n).hodge.step ((n:ℤ)*k-p+1))) := by
  rw [FieldExteriorPower.complex_kernel_mk]
  apply iSup_split_of_each
  intro ij
  exact (H.tensorPowerSwapRelation n ij).range_split_opposed p

/-- The actual rational exterior power, with quotient-image Hodge filtration and derived opposedness. -/
def exteriorPower (H : FieldPureHodgeStructure K V k) (n : ℕ) :
    FieldPureHodgeStructure K (⋀[K]^n V) ((n:ℤ)*k) where
  hodge := (H.tensorPower n).hodge.map ((FieldExteriorPower.mk (K := K) (V := V) n).baseChange ℂ)
    (LinearMap.lTensor_surjective ℂ (FieldExteriorPower.mk_surjective (K := K) n))
  opposed := by
    intro p
    change IsCompl (((H.tensorPower n).hodge.step p).map _)
      (FieldComplexification.conjSubmodule (((H.tensorPower n).hodge.step ((n:ℤ)*k-p+1)).map _))
    rw [FieldComplexification.conjSubmodule_map]
    have hq : Function.Surjective ((FieldExteriorPower.mk (K := K) (V := V) n).baseChange ℂ) := by
      simpa only [LinearMap.baseChange_eq_ltensor] using
        (LinearMap.lTensor_surjective ℂ (FieldExteriorPower.mk_surjective (K := K) (V := V) n))
    exact quotient_map_isCompl ((FieldExteriorPower.mk (K := K) (V := V) n).baseChange ℂ) hq
      ((H.tensorPower n).hodge.step p)
      (FieldComplexification.conjSubmodule ((H.tensorPower n).hodge.step ((n:ℤ)*k-p+1)))
      ((H.tensorPower n).opposed p) (H.exterior_kernel_split n p)

@[simp] theorem exteriorPower_hodge_step (H : FieldPureHodgeStructure K V k) (n : ℕ) (p : ℤ) :
    (H.exteriorPower n).hodge.step p = ((H.tensorPower n).hodge.step p).map
      ((FieldExteriorPower.mk (K := K) (V := V) n).baseChange ℂ) := rfl

/-- The genuine tensor-to-exterior quotient projection is a pure Hodge morphism. -/
def exteriorPowerProjection (H : FieldPureHodgeStructure K V k) (n : ℕ) :
    FieldPureHodgeMorphism (H.tensorPower n) (H.exteriorPower n) where
  linear := FieldExteriorPower.mk (K := K) n
  preserves := by intro p;exact le_rfl

end FieldPureHodgeStructure
end CodexAIGC.MixedHodge
