import CodexAIGCFieldSymmetricPowerReindex

/-! Commutativity of the actual graded symmetric algebra, derived from block interchange. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge.FieldSymmetricPower
variable {K : Type} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

instance gCommSemiring : DirectSum.GCommSemiring (fun n => SymmetricPower K (Fin n) V) where
  __ := gSemiring (K := K) (V := V)
  mul_comm := by
    rintro ⟨n,x⟩ ⟨m,y⟩
    change (GradedMonoid.mk (n+m) (multiplication n m (x ⊗ₜ[K] y)) :
      GradedMonoid (fun j => SymmetricPower K (Fin j) V)) =
      GradedMonoid.mk (m+n) (multiplication m n (y ⊗ₜ[K] x))
    refine (sigma_reindex_cast (Nat.add_comm n m) _).trans ?_
    apply congrArg (GradedMonoid.mk (m+n))
    rw [reindex_eq (finCongr (Nat.add_comm n m)) finAddFlip]
    have h := LinearMap.congr_fun (multiplication_block_interchange (K := K) (V := V) n m)
      (x ⊗ₜ[K] y)
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,TensorProduct.comm_tmul] using h

end CodexAIGC.MixedHodge.FieldSymmetricPower
