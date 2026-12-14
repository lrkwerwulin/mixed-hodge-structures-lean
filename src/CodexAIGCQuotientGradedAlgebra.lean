import CodexAIGCFieldGradedHodgeAlgebra

/-! Graded algebra laws descend through actual surjective quotient maps.
Only quotient surjectivity and the genuine product-projection square are inputs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge
namespace QuotientGradedAlgebra
variable {K : Type} [Field K] {A B : ℕ → Type*}
  [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
  [∀ n, AddCommGroup (B n)] [∀ n, Module K (B n)]
  [DirectSum.GSemiring A] [DirectSum.GAlgebra K A]

structure Data (K : Type) [Field K] (A B : ℕ → Type*)
    [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module K (B n)]
    [DirectSum.GSemiring A] [DirectSum.GAlgebra K A] where
  projection : ∀ n, A n →ₗ[K] B n
  surjective : ∀ n, Function.Surjective (projection n)
  multiplication : ∀ n m, B n ⊗[K] B m →ₗ[K] B (n+m)
  projection_mul : ∀ n m,
    (multiplication n m).comp (TensorProduct.map (projection n) (projection m)) =
      (projection (n+m)).comp (fieldGradedAlgebraMultiplication (K := K) A n m)

namespace Data
variable (D : Data K A B)

@[reducible] def gOne : GradedMonoid.GOne B := ⟨D.projection 0 GradedMonoid.GOne.one⟩
@[reducible] def gMul : GradedMonoid.GMul B := ⟨fun x y => D.multiplication _ _ (x ⊗ₜ[K] y)⟩

def mapSigma (x : GradedMonoid A) : GradedMonoid B := ⟨x.fst, D.projection x.fst x.snd⟩

@[simp] theorem mapSigma_mk (n : ℕ) (x : A n) :
    D.mapSigma (GradedMonoid.mk n x) = GradedMonoid.mk n (D.projection n x) := rfl

theorem mapSigma_surjective : Function.Surjective D.mapSigma := by
  rintro ⟨n,x⟩
  obtain ⟨y,rfl⟩ := D.surjective n x
  exact ⟨⟨n,y⟩,rfl⟩

@[simp] theorem mapSigma_one : letI := D.gOne; D.mapSigma 1 = 1 := rfl

@[simp] theorem mapSigma_mul (x y : GradedMonoid A) :
    letI := D.gMul; D.mapSigma (x*y) = D.mapSigma x * D.mapSigma y := by
  letI := D.gMul
  rcases x with ⟨n,x⟩
  rcases y with ⟨m,y⟩
  apply congrArg (GradedMonoid.mk (n+m))
  exact (LinearMap.congr_fun (D.projection_mul n m) (x ⊗ₜ[K] y)).symm

@[reducible] def gMonoid : GradedMonoid.GMonoid B := by
  letI := D.gOne
  letI := D.gMul
  exact { D.gOne, D.gMul with
    one_mul := by
      intro x
      obtain ⟨a,rfl⟩ := D.mapSigma_surjective x
      rw [← D.mapSigma_one, ← D.mapSigma_mul, one_mul]
    mul_one := by
      intro x
      obtain ⟨a,rfl⟩ := D.mapSigma_surjective x
      rw [← D.mapSigma_one, ← D.mapSigma_mul, mul_one]
    mul_assoc := by
      intro x y z
      obtain ⟨a,rfl⟩ := D.mapSigma_surjective x
      obtain ⟨b,rfl⟩ := D.mapSigma_surjective y
      obtain ⟨c,rfl⟩ := D.mapSigma_surjective z
      simp only [← D.mapSigma_mul, mul_assoc] }

@[reducible] def gSemiring : DirectSum.GSemiring B := by
  letI := D.gOne
  letI := D.gMul
  exact { D.gMonoid with
    mul_zero := by
      intro i j x
      change D.multiplication i j (x ⊗ₜ[K] (0 : B j)) = 0
      simp only [TensorProduct.tmul_zero,map_zero]
    zero_mul := by
      intro i j y
      change D.multiplication i j ((0 : B i) ⊗ₜ[K] y) = 0
      simp only [TensorProduct.zero_tmul,map_zero]
    mul_add := by
      intro i j x y z
      change D.multiplication i j (x ⊗ₜ[K] (y+z)) =
        D.multiplication i j (x ⊗ₜ[K] y) + D.multiplication i j (x ⊗ₜ[K] z)
      simp only [TensorProduct.tmul_add,map_add]
    add_mul := by
      intro i j x y z
      change D.multiplication i j ((x+y) ⊗ₜ[K] z) =
        D.multiplication i j (x ⊗ₜ[K] z) + D.multiplication i j (y ⊗ₜ[K] z)
      simp only [TensorProduct.add_tmul,map_add]
    natCast := fun n => D.projection 0 (DirectSum.GSemiring.natCast n)
    natCast_zero := by rw [DirectSum.GSemiring.natCast_zero,map_zero]
    natCast_succ := by intro n; rw [DirectSum.GSemiring.natCast_succ,map_add]; rfl }

@[simp] theorem mapSigma_smul (r : K) (x : GradedMonoid A) :
    D.mapSigma (r • x) = r • D.mapSigma x := by
  rcases x with ⟨n,x⟩
  apply congrArg (GradedMonoid.mk n)
  exact (D.projection n).map_smul r x

@[reducible] def gAlgebra : letI := D.gSemiring; DirectSum.GAlgebra K B := by
  letI := D.gSemiring
  exact {
  toFun := (D.projection 0).toAddMonoidHom.comp (DirectSum.GAlgebra.toFun (R := K) (A := A))
  map_one := by
    change D.projection 0 (DirectSum.GAlgebra.toFun (R := K) (A := A) 1) = _
    rw [DirectSum.GAlgebra.map_one]
    rfl
  map_mul r s := by
    have h := congrArg D.mapSigma (DirectSum.GAlgebra.map_mul (R := K) (A := A) r s)
    change D.mapSigma (GradedMonoid.mk 0 (DirectSum.GAlgebra.toFun (R := K) (A := A) (r*s))) =
      D.mapSigma ((GradedMonoid.mk 0 (DirectSum.GAlgebra.toFun (R := K) (A := A) r)) *
        (GradedMonoid.mk 0 (DirectSum.GAlgebra.toFun (R := K) (A := A) s))) at h
    rw [D.mapSigma_mul] at h
    simpa only [D.mapSigma_mk,AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe,GradedMonoid.mk_mul_mk] using h
  commutes r x := by
    obtain ⟨a,rfl⟩ := D.mapSigma_surjective x
    have h := congrArg D.mapSigma (DirectSum.GAlgebra.commutes (R := K) (A := A) r a)
    simpa only [D.mapSigma_mul,D.mapSigma_mk,AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe] using h
  smul_def r x := by
    obtain ⟨a,rfl⟩ := D.mapSigma_surjective x
    have h := congrArg D.mapSigma (DirectSum.GAlgebra.smul_def (R := K) (A := A) r a)
    simpa only [D.mapSigma_mul,D.mapSigma_smul,D.mapSigma_mk,AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe] using h }

end Data
end QuotientGradedAlgebra
end CodexAIGC.MixedHodge
