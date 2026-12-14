import CodexAIGCKoszulCohomologyNaturality

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace CodexAIGC.KoszulCohomologyNaturality

universe u
variable {M N M' N' : Type u} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  [AddCommGroup M'] [Module ℚ M'] [AddCommGroup N'] [Module ℚ N']

open SymmetricExteriorDifferential

abbrev BoundaryQuotient (f : M →ₗ[ℚ] N) (a q : ℕ) :=
  Term M N a (q+1) ⧸ (d f a q).range

private def exteriorSection (f : M →ₗ[ℚ] N) : (N ⧸ f.range) →ₗ[ℚ] N :=
  Classical.choose (f.range.mkQ.exists_rightInverse_of_surjective f.range.range_mkQ)

private theorem exteriorSection_spec (f : M →ₗ[ℚ] N) (z : N ⧸ f.range) :
    f.range.mkQ (exteriorSection f z) = z :=
  LinearMap.congr_fun (Classical.choose_spec
    (f.range.mkQ.exists_rightInverse_of_surjective f.range.range_mkQ)) z

private abbrev termGenerator {A B : Type u} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] {a q : ℕ} (v : Fin a → A) (w : Fin q → B) : Term A B a q :=
  SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ q w

/-- Map the kernel and cokernel tensors to the quotient by incoming boundaries. -/
def classMap (f : M →ₗ[ℚ] N) (a q : ℕ) :
    Term f.ker (N ⧸ f.range) a (q+1) →ₗ[ℚ] BoundaryQuotient f a q :=
  (d f a q).range.mkQ.comp
    (TensorProduct.map (SymmetricPowerMap.map (ι := Fin a) f.ker.subtype)
      (exteriorPower.map (q+1) (exteriorSection f)))

/-- Any exterior lifts may be used to evaluate the class map. -/
theorem classMap_generator (f : M →ₗ[ℚ] N) (a q : ℕ) (v : Fin a → f.ker)
    (w : Fin (q+1) → N) :
    classMap f a q (SymmetricPower.tprod ℚ v ⊗ₜ[ℚ]
        exteriorPower.ιMulti ℚ (q+1) (fun i => f.range.mkQ (w i))) =
      (d f a q).range.mkQ (SymmetricPower.tprod ℚ (fun i => (v i).val) ⊗ₜ[ℚ]
        exteriorPower.ιMulti ℚ (q+1) w) := by
  simp only [classMap, LinearMap.comp_apply, TensorProduct.map_tmul,
    SymmetricPowerMap.map_tprod, exteriorPower.map_apply_ιMulti]
  exact pure_mkQ_eq f a q v _ _ (fun i => exteriorSection_spec f (f.range.mkQ (w i)))

private def quotientMap (f : M →ₗ[ℚ] N) (f' : M' →ₗ[ℚ] N') (r : M →ₗ[ℚ] M')
    (s : N →ₗ[ℚ] N') (comm : s.comp f = f'.comp r) : (N ⧸ f.range) →ₗ[ℚ] (N' ⧸ f'.range) :=
  f.range.liftQ (f'.range.mkQ.comp s) (by
    rintro _ ⟨x, rfl⟩
    change f'.range.mkQ (s (f x)) = 0
    have h : s (f x) = f' (r x) := LinearMap.congr_fun comm x
    rw [h]
    exact LinearMap.mem_ker.mp
      (f'.range.ker_mkQ.symm ▸ LinearMap.mem_range_self f' (r x)))

def sourceMap (f : M →ₗ[ℚ] N) (f' : M' →ₗ[ℚ] N') (r : M →ₗ[ℚ] M')
    (s : N →ₗ[ℚ] N') (comm : s.comp f = f'.comp r) (a q : ℕ) :
    Term f.ker (N ⧸ f.range) a (q+1) →ₗ[ℚ] Term f'.ker (N' ⧸ f'.range) a (q+1) :=
  TensorProduct.map (SymmetricPowerMap.map (ι := Fin a) (kernelMap f f' r s comm))
    (exteriorPower.map (q+1) (quotientMap f f' r s comm))

def boundaryQuotientMap (f : M →ₗ[ℚ] N) (f' : M' →ₗ[ℚ] N') (r : M →ₗ[ℚ] M')
    (s : N →ₗ[ℚ] N') (comm : s.comp f = f'.comp r) (a q : ℕ) :
    BoundaryQuotient f a q →ₗ[ℚ] BoundaryQuotient f' a q :=
  let L := TensorProduct.map (SymmetricPowerMap.map (ι := Fin a) r) (exteriorPower.map (q+1) s)
  (d f a q).range.liftQ ((d f' a q).range.mkQ.comp L) (by
    rintro _ ⟨z, rfl⟩
    change (d f' a q).range.mkQ (L (d f a q z)) = 0
    have h := LinearMap.congr_fun (d_naturality f f' r s comm a q) z
    simp only [LinearMap.comp_apply] at h
    change L (d f a q z) = _ at h
    rw [h]
    exact LinearMap.mem_ker.mp
      ((d f' a q).range.ker_mkQ.symm ▸ LinearMap.mem_range_self _ _))

/-- The boundary classes of the kernel-cokernel generators commute with the
maps induced by any commuting square of exponentials, including restrictions. -/
theorem classMap_natural (f : M →ₗ[ℚ] N) (f' : M' →ₗ[ℚ] N') (r : M →ₗ[ℚ] M')
    (s : N →ₗ[ℚ] N') (comm : s.comp f = f'.comp r) (a q : ℕ) :
    (boundaryQuotientMap f f' r s comm a q).comp (classMap f a q) =
      (classMap f' a q).comp (sourceMap f f' r s comm a q) := by
  apply SymmetricPowerMap.tensor_ext
  intro v y
  let w (i : Fin (q+1)) := exteriorSection f (y i)
  have hy : y = fun i => f.range.mkQ (w i) := funext fun i => (exteriorSection_spec f (y i)).symm
  rw [hy]
  change boundaryQuotientMap f f' r s comm a q (classMap f a q (termGenerator v _)) =
    classMap f' a q (sourceMap f f' r s comm a q (termGenerator v _))
  rw [classMap_generator]
  have hsource :
      sourceMap f f' r s comm a q (termGenerator v (fun i => f.range.mkQ (w i))) =
        termGenerator (fun i => kernelMap f f' r s comm (v i))
          (fun i => f'.range.mkQ (s (w i))) := by
    simp only [sourceMap, termGenerator, TensorProduct.map_tmul, SymmetricPowerMap.map_tprod,
      exteriorPower.map_apply_ιMulti]
    rfl
  rw [hsource, classMap_generator]
  change (d f' a q).range.mkQ
      (TensorProduct.map (SymmetricPowerMap.map (ι := Fin a) r) (exteriorPower.map (q+1) s)
        (termGenerator (fun i => (v i).val) w)) = _
  simp only [termGenerator, TensorProduct.map_tmul, SymmetricPowerMap.map_tprod,
    exteriorPower.map_apply_ιMulti]
  rfl

#print axioms classMap_generator
#print axioms classMap_natural

end CodexAIGC.KoszulCohomologyNaturality

