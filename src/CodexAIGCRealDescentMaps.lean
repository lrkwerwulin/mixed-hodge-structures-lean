import CodexAIGCRealDescent

/-! Faithful real descent of actual complex-linear maps commuting with
canonical conjugation, including actual scalar-extension comparison. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.RealComplexification
variable {V U T : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]

@[simp] theorem conj_realEmbedding (v : V) : conj (realEmbedding V v)=realEmbedding V v := by simp

theorem realEmbedding_realProjection_of_conj_eq {x : Carrier V} (hx : conj x=x) :
    realEmbedding V (realProjection x)=x := by
  rw [realEmbedding_realProjection,hx,← two_smul ℂ,smul_smul]
  norm_num

theorem conj_eq_iff_mem_realEmbedding (x : Carrier V) :
    conj x=x ↔ x ∈ LinearMap.range (realEmbedding V) := by
  constructor
  · intro hx
    exact ⟨realProjection x,realEmbedding_realProjection_of_conj_eq hx⟩
  · rintro ⟨v,rfl⟩
    simp

def descentLinear (f : Carrier V →ₗ[ℂ] Carrier U) : V →ₗ[ℝ] U :=
  realProjection.comp ((f.restrictScalars ℝ).comp (realEmbedding V))

theorem realEmbedding_descentLinear (f : Carrier V →ₗ[ℂ] Carrier U)
    (hf : ∀ x : Carrier V,f (conj x)=conj (f x)) (v : V) :
    realEmbedding U (descentLinear f v)=f (realEmbedding V v) := by
  apply realEmbedding_realProjection_of_conj_eq
  change conj (f (realEmbedding V v))=f (realEmbedding V v)
  rw [← hf,conj_realEmbedding]

theorem descentLinear_baseChange (f : Carrier V →ₗ[ℂ] Carrier U)
    (hf : ∀ x : Carrier V,f (conj x)=conj (f x)) :
    (descentLinear f).baseChange ℂ=f := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z v =>
    change z ⊗ₜ[ℝ] descentLinear f v=f (z ⊗ₜ[ℝ] v)
    calc
      z ⊗ₜ[ℝ] descentLinear f v=z • realEmbedding U (descentLinear f v) := by
        simp [TensorProduct.smul_tmul']
      _=z • f (realEmbedding V v) := by rw [realEmbedding_descentLinear f hf]
      _=f (z ⊗ₜ[ℝ] v) := by rw [← f.map_smul]; simp [TensorProduct.smul_tmul']

@[simp] theorem descentLinear_id : descentLinear (LinearMap.id : Carrier V →ₗ[ℂ] Carrier V)=LinearMap.id := by
  apply LinearMap.ext
  intro v
  exact realProjection_embedding v

theorem descentLinear_comp (f : Carrier V →ₗ[ℂ] Carrier U) (g : Carrier U →ₗ[ℂ] Carrier T)
    (hf : ∀ x,f (conj x)=conj (f x)) :
    descentLinear (g.comp f)=(descentLinear g).comp (descentLinear f) := by
  apply LinearMap.ext
  intro v
  change realProjection (g (f (realEmbedding V v)))=
    realProjection (g (realEmbedding U (descentLinear f v)))
  rw [realEmbedding_descentLinear f hf]

theorem descentLinear_baseChange_map (f : V →ₗ[ℝ] U) : descentLinear (f.baseChange ℂ)=f := by
  apply LinearMap.ext
  intro v
  simp [descentLinear,LinearMap.comp_apply]

def descentEquiv (e : Carrier V ≃ₗ[ℂ] Carrier U)
    (he : ∀ x,e (conj x)=conj (e x)) : V ≃ₗ[ℝ] U :=
  LinearEquiv.ofLinear (descentLinear e.toLinearMap) (descentLinear e.symm.toLinearMap)
    (by
      have hi : ∀ x : Carrier U,e.symm (conj x)=conj (e.symm x) := by
        intro x
        apply e.injective
        rw [LinearEquiv.apply_symm_apply,he,LinearEquiv.apply_symm_apply]
      rw [← descentLinear_comp _ _ hi]
      have hcomp : e.toLinearMap.comp e.symm.toLinearMap=(LinearMap.id : Carrier U →ₗ[ℂ] Carrier U) := by
        ext x
        simp
      rw [hcomp,descentLinear_id])
    (by
      rw [← descentLinear_comp _ _ he]
      have hcomp : e.symm.toLinearMap.comp e.toLinearMap=(LinearMap.id : Carrier V →ₗ[ℂ] Carrier V) := by
        ext x
        simp
      rw [hcomp,descentLinear_id])

theorem descentEquiv_baseChange (e : Carrier V ≃ₗ[ℂ] Carrier U)
    (he : ∀ x,e (conj x)=conj (e x)) : (descentEquiv e he).toLinearMap.baseChange ℂ=e.toLinearMap :=
  descentLinear_baseChange e.toLinearMap he

end CodexAIGC.MixedHodge.RealComplexification
