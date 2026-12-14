import CodexAIGCKahlerGivenHermitianPrimitiveBounds

/-! Explicit corrected source formula on actual given Hermitian covectors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
namespace GivenHermitianJ
open RealComplexification
variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
attribute [local instance] pairedFrameIndexLinearOrder

theorem sourceComplexPrimitive_eq_kernel (h : GivenHermitianJ M) (k : ℕ) :
    (h.sourcePrimitive k).baseChange ℂ =
      LinearMap.ker ((h.sourceLoweringOnDegree k).baseChange ℂ) := by
  change LinearMap.range ((LinearMap.ker (h.sourceLoweringOnDegree k)).subtype.baseChange ℂ)=_
  exact Coefficient.kernel_embedding_range _

theorem sourcePrimitiveBidegreeLayer_explicit (h : GivenHermitianJ M) (k : ℕ)
    (p q : ℤ) (hpq : p+q=(k:ℤ)) (r : primitiveLayerIndex h.dimension k)
    (hr : 2*r.val≤k) :
    h.sourcePrimitiveBidegreeLayer k p r =
      (LinearMap.ker ((h.sourceLoweringOnDegree (k-2*r.val)).baseChange ℂ) ⊓
        (h.covectorHodgeStructure.toFieldPure.exteriorPower (k-2*r.val)).component
          (p-(r.val:ℤ)) (q-(r.val:ℤ))).map
        (((exteriorDegreeCast (raisingDegree (k-2*r.val) r.val) k
          (by rw [raisingDegree_eq]; omega)).toLinearMap.comp
            (h.sourceRaisingPower (k-2*r.val) r.val)).baseChange ℂ) := by
  rw [sourcePrimitiveBidegreeLayer,dif_pos hr,h.sourceComplexPrimitive_eq_kernel]
  have hd : ((k-2*r.val:ℕ):ℤ)=(k:ℤ)-2*(r.val:ℤ) := by
    rw [Nat.cast_sub hr,Nat.cast_mul]
    norm_num
  have hq : ((k-2*r.val:ℕ):ℤ)-(p-(r.val:ℤ))=q-(r.val:ℤ) := by omega
  rw [hq]

/-- The literal tangent Hermitian form induces the source covector theorem:
the operator uses precisely the bivector pairing to g(Jv,w). -/
theorem tangent_sourcePrimitiveBidegree_decomposition (h : GivenHermitianJ M)
    (k : ℕ) (p q : ℤ) (hpq : p+q=(k:ℤ)) :
    DirectSum.IsInternal (fun r : primitiveLayerIndex h.covectorData.dimension k =>
      (h.covectorData.sourceComplexExteriorPrimitiveLayer k p r).comap
        (h.covectorData.exteriorType k p q).subtype) :=
  h.covectorData.sourceComplexExteriorPrimitive_decomposition k p q hpq

end GivenHermitianJ
end CodexAIGC.MixedHodge.KahlerCovectorOperators
