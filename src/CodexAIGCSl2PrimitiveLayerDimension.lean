import CodexAIGCSl2BoundedWeightNilpotency
import CodexAIGCSl2UniquePrimitiveWeight
import CodexAIGCSl2StringBasis

/-! Primitive layers have their actual kernel dimension and are independent by weight. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V]

theorem book_primitive_B_apply_of_scalar_cartan (m : ℝ)
    (hp : bookPrimitiveCartan (V := V)=m • 1) (v : primitiveSpace (V := V) lambda) :
    LieModule.toEnd ℝ RealSl2 V b (v:V)=-m • (v:V) := by
  change ⁅b,(v:V)⁆=-m • (v:V)
  have hh := congrArg Subtype.val (LinearMap.congr_fun hp v)
  change ⁅-b,(v:V)⁆=m • (v:V) at hh
  rw [neg_lie] at hh
  simpa only [neg_neg,neg_smul] using congrArg Neg.neg hh

theorem book_primitive_raising_injective (m j : ℕ) (hj : j≤m)
    (hp : bookPrimitiveCartan (V := V)=(m:ℝ) • 1) :
    Function.Injective (((LieModule.toEnd ℝ RealSl2 V ell)^j).comp
      (primitiveSpace (V := V) lambda).subtype) := by
  intro x y hxy
  apply Subtype.ext
  by_contra hne
  let z : primitiveSpace (V := V) lambda := x-y
  have hz : (z:V)≠0 := sub_ne_zero.mpr hne
  let P := bookPrimitiveVector hz z.property (book_primitive_B_apply_of_scalar_cartan (m:ℝ) hp z)
  have hpow := P.raising_ne_zero bookBasis_triple rfl hj
  apply hpow
  change ((LieModule.toEnd ℝ RealSl2 V ell)^j) ((x:V)-(y:V))=0
  rw [map_sub]
  exact sub_eq_zero.mpr hxy

def bookPrimitiveLayer (j : ℕ) : Submodule ℝ V :=
  (primitiveSpace (V := V) lambda).map ((LieModule.toEnd ℝ RealSl2 V ell)^j)

theorem book_primitiveLayer_le_weight (m j : ℕ)
    (hp : bookPrimitiveCartan (V := V)=(m:ℝ) • 1) :
    bookPrimitiveLayer (V := V) j ≤
      (LieModule.toEnd ℝ RealSl2 V b).eigenspace (-(m:ℝ)+2*(j:ℝ)) := by
  let ρ := LieModule.toEnd ℝ RealSl2 V
  have hf : ⁅ρ b,ρ ell⁆=(2:ℝ) • ρ ell := by
    have h := congrArg ρ (bookBasis_triple.lie_lie_smul_f (R := ℝ))
    simp only [LieHom.map_lie,map_neg,neg_lie,map_smul] at h
    simpa only [neg_neg,neg_smul] using congrArg Neg.neg h
  rintro _ ⟨v,hv,rfl⟩
  have hb := book_primitive_B_apply_of_scalar_cartan (m:ℝ) hp ⟨v,hv⟩
  apply Module.End.mem_eigenspace_iff.mpr
  simpa only [mul_comm] using rootPower_weight (ρ b) (ρ ell) 2 hf hb j

variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem book_primitiveLayer_finrank (m j : ℕ) (hj : j≤m)
    (hp : bookPrimitiveCartan (V := V)=(m:ℝ) • 1) :
    Module.finrank ℝ (bookPrimitiveLayer (V := V) j)=
      Module.finrank ℝ (primitiveSpace (V := V) lambda) := by
  have hh := LinearMap.finrank_range_of_inj (book_primitive_raising_injective m j hj hp)
  have heq : LinearMap.range (((LieModule.toEnd ℝ RealSl2 V ell)^j).comp
      (primitiveSpace (V := V) lambda).subtype)=bookPrimitiveLayer (V := V) j := by
    ext v
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨(x:V),x.property,hx⟩
    · rintro ⟨x,hx,hmap⟩
      exact ⟨⟨x,hx⟩,hmap⟩
  rw [heq] at hh
  exact hh

omit [FiniteDimensional ℝ V] in
theorem book_primitiveLayers_independent (m : ℕ)
    (hp : bookPrimitiveCartan (V := V)=(m:ℝ) • 1) :
    iSupIndep (fun j : Fin (m+1) => bookPrimitiveLayer (V := V) j.val) := by
  have hi : Function.Injective (fun j : Fin (m+1) => -(m:ℝ)+2*(j.val:ℝ)) := by
    intro i j hij
    apply Fin.ext
    have hh : (i.val:ℝ)=(j.val:ℝ) := by linarith
    exact_mod_cast hh
  apply ((LieModule.toEnd ℝ RealSl2 V b).eigenspaces_iSupIndep.comp hi).mono
  intro j
  exact book_primitiveLayer_le_weight m j.val hp

end CodexAIGC.MixedHodge.Sl2Lefschetz
