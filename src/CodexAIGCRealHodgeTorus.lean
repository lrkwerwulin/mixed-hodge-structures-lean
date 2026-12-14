import CodexAIGCHodgeTorusAction
import CodexAIGCRealPureDecomposition
import CodexAIGCRealDescentMaps

/-! Genuine real-points Deligne-torus representations on real Hodge structures,
including their actual descent from `C ⊗[R] V` to `V`. Inverse source characters
are used: `h(-i)` is Weil, and `h(i)` its inverse. No algebraic-group classification. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.RealPureHodgeStructure
open RealComplexification
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {k : ℤ}

/-- The actual complex-points representation on the true complexification of a real structure. -/
def complexHodgeTorusAction (H : RealPureHodgeStructure V k) :
    (ℂˣ × ℂˣ) →* (Carrier V ≃ₗ[ℂ] Carrier V) :=
  HodgeTorus.complexAction (fun p => H.component p (k-p)) H.components_isInternal k

/-- The actual real points act by complex-linear equivalences commuting with conjugation. -/
def hodgeTorusAction (H : RealPureHodgeStructure V k) : ℂˣ →* (Carrier V ≃ₗ[ℂ] Carrier V) :=
  HodgeTorus.realAction (fun p => H.component p (k-p)) H.components_isInternal k

theorem hodgeTorusAction_component (H : RealPureHodgeStructure V k) (z : ℂˣ) (p : ℤ)
    (x : H.component p (k-p)) : H.hodgeTorusAction z x =
      ((z:ℂ)^(-p)*(star (z:ℂ))^(-(k-p))) • (x : Carrier V) :=
  HodgeTorus.realAction_apply (fun r => H.component r (k-r)) H.components_isInternal k p z x

theorem hodgeTorusAction_conjugation (H : RealPureHodgeStructure V k) (z : ℂˣ) (x : Carrier V) :
    conj (H.hodgeTorusAction z x)=H.hodgeTorusAction z (conj x) := by
  apply HodgeTorus.realAction_conjugation
  intro p v
  rw [show k-(k-p)=p by omega,← H.conj_component p (k-p),mem_conjSubmodule,conj_conj]
  exact v.property

theorem hodgeTorusAction_real_scalar (H : RealPureHodgeStructure V k) (r : ℝˣ) :
    (H.hodgeTorusAction (HodgeTorus.realScalarEmbedding r)).toLinearMap =
      ((HodgeTorus.realScalarEmbedding r : ℂˣ):ℂ)^(-k) • LinearMap.id :=
  HodgeTorus.realAction_real_scalar _ _ k r

/-- The genuine Weil operator of (II-7), constructed independently by its diagonal coefficients. -/
def torusWeilOperator (H : RealPureHodgeStructure V k) : Carrier V →ₗ[ℂ] Carrier V :=
  HodgeTorus.diagonal (fun p => H.component p (k-p)) H.components_isInternal
    (fun p => Complex.I^(p-(k-p)))

def torusWeilEquiv (H : RealPureHodgeStructure V k) : Carrier V ≃ₗ[ℂ] Carrier V :=
  HodgeTorus.diagonalEquiv (fun p => H.component p (k-p)) H.components_isInternal
    (fun p => HodgeTorus.imaginaryUnit^(p-(k-p)))

theorem torusWeilEquiv_linear (H : RealPureHodgeStructure V k) :
    H.torusWeilEquiv.toLinearMap=H.torusWeilOperator := by
  change HodgeTorus.diagonal _ _ _=HodgeTorus.diagonal _ _ _
  congr 1
  funext p
  simp [HodgeTorus.imaginaryUnit]

theorem torusWeilOperator_component (H : RealPureHodgeStructure V k) (p : ℤ)
    (x : H.component p (k-p)) : H.torusWeilOperator x =
      Complex.I^(p-(k-p)) • (x : Carrier V) :=
  HodgeTorus.diagonal_apply (fun r => H.component r (k-r)) H.components_isInternal
    (fun r => Complex.I^(r-(k-r))) p x

theorem hodgeTorusAction_minus_i (H : RealPureHodgeStructure V k) :
    H.hodgeTorusAction HodgeTorus.imaginaryUnit⁻¹ = H.torusWeilEquiv := by
  apply LinearEquiv.toLinearMap_injective
  rw [hodgeTorusAction,HodgeTorus.realAction_minus_i,torusWeilEquiv_linear]
  rfl

theorem hodgeTorusAction_i (H : RealPureHodgeStructure V k) :
    H.hodgeTorusAction HodgeTorus.imaginaryUnit=H.torusWeilEquiv.symm := by
  have hh := congrArg Inv.inv H.hodgeTorusAction_minus_i
  change H.hodgeTorusAction HodgeTorus.imaginaryUnit=H.torusWeilEquiv⁻¹
  simpa only [map_inv,inv_inv] using hh

/-- A genuine representation of the real points on the original real vector space. -/
def realHodgeTorusAction (H : RealPureHodgeStructure V k) : ℂˣ →* (V ≃ₗ[ℝ] V) where
  toFun z := descentEquiv (H.hodgeTorusAction z) (fun x => (H.hodgeTorusAction_conjugation z x).symm)
  map_one' := by
    apply LinearEquiv.toLinearMap_injective
    change descentLinear (H.hodgeTorusAction 1).toLinearMap = LinearMap.id
    rw [map_one]
    exact descentLinear_id
  map_mul' := by
    intro z w
    apply LinearEquiv.toLinearMap_injective
    change descentLinear (H.hodgeTorusAction (z*w)).toLinearMap =
      (descentLinear (H.hodgeTorusAction z).toLinearMap).comp
        (descentLinear (H.hodgeTorusAction w).toLinearMap)
    rw [map_mul]
    exact descentLinear_comp _ _ (fun x => (H.hodgeTorusAction_conjugation w x).symm)

/-- The actual complexification of the descended representation is the original character action. -/
theorem realHodgeTorusAction_baseChange (H : RealPureHodgeStructure V k) (z : ℂˣ) :
    (H.realHodgeTorusAction z).toLinearMap.baseChange ℂ=(H.hodgeTorusAction z).toLinearMap :=
  descentEquiv_baseChange (H.hodgeTorusAction z) (fun x => (H.hodgeTorusAction_conjugation z x).symm)

theorem realHodgeTorusAction_embedding (H : RealPureHodgeStructure V k) (z : ℂˣ) (v : V) :
    realEmbedding V (H.realHodgeTorusAction z v)=H.hodgeTorusAction z (realEmbedding V v) :=
  realEmbedding_descentLinear (H.hodgeTorusAction z).toLinearMap
    (fun x => (H.hodgeTorusAction_conjugation z x).symm) v

/-- On the original real space, every nonzero real scalar acts with weight `-k`. -/
theorem realHodgeTorusAction_real_scalar (H : RealPureHodgeStructure V k) (r : ℝˣ) :
    (H.realHodgeTorusAction (HodgeTorus.realScalarEmbedding r)).toLinearMap =
      (r:ℝ)^(-k) • LinearMap.id := by
  apply LinearMap.ext
  intro v
  apply realEmbedding_injective
  change realEmbedding V (H.realHodgeTorusAction (HodgeTorus.realScalarEmbedding r) v) =
    realEmbedding V ((r:ℝ)^(-k) • v)
  rw [H.realHodgeTorusAction_embedding]
  have hh := LinearMap.congr_fun (H.hodgeTorusAction_real_scalar r) (realEmbedding V v)
  change H.hodgeTorusAction (HodgeTorus.realScalarEmbedding r) (realEmbedding V v) =
    ((HodgeTorus.realScalarEmbedding r : ℂˣ):ℂ)^(-k) • realEmbedding V v at hh
  rw [hh]
  have hc : ((HodgeTorus.realScalarEmbedding r : ℂˣ):ℂ)^(-k)=
      algebraMap ℝ ℂ ((r:ℝ)^(-k)) := by
    simp [HodgeTorus.realScalarEmbedding]
  rw [hc,IsScalarTower.algebraMap_smul]
  exact ((realEmbedding V).map_smul ((r:ℝ)^(-k)) v).symm

/-- The independently defined complex Weil equivalence genuinely descends to the original real space. -/
def realTorusWeilEquiv (H : RealPureHodgeStructure V k) : V ≃ₗ[ℝ] V :=
  descentEquiv H.torusWeilEquiv (by
    intro x
    rw [← H.hodgeTorusAction_minus_i]
    exact (H.hodgeTorusAction_conjugation HodgeTorus.imaginaryUnit⁻¹ x).symm)

theorem realTorusWeilEquiv_baseChange (H : RealPureHodgeStructure V k) :
    H.realTorusWeilEquiv.toLinearMap.baseChange ℂ = H.torusWeilOperator := by
  rw [← H.torusWeilEquiv_linear]
  exact descentEquiv_baseChange _ _

theorem realHodgeTorusAction_minus_i (H : RealPureHodgeStructure V k) :
    H.realHodgeTorusAction HodgeTorus.imaginaryUnit⁻¹=H.realTorusWeilEquiv := by
  simp only [realHodgeTorusAction,realTorusWeilEquiv,H.hodgeTorusAction_minus_i,
    MonoidHom.coe_mk,OneHom.coe_mk]

theorem realHodgeTorusAction_i (H : RealPureHodgeStructure V k) :
    H.realHodgeTorusAction HodgeTorus.imaginaryUnit=H.realTorusWeilEquiv.symm := by
  have hh := congrArg Inv.inv H.realHodgeTorusAction_minus_i
  change H.realHodgeTorusAction HodgeTorus.imaginaryUnit=H.realTorusWeilEquiv⁻¹
  simpa only [map_inv,inv_inv] using hh
end CodexAIGC.MixedHodge.RealPureHodgeStructure