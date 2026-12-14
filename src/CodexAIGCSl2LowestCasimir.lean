import CodexAIGCSl2BookCasimirPrimitive

/-! The opposite primitive kernel has the same Casimir labels. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem casimir_lowest_apply (H E F : Module.End ℝ V) (hef : ⁅E,F⁆=H)
    (v : V) (μ : ℝ) (hf : F v=0) (hh : H v=μ • v) :
    casimir H E F v=(μ*(μ-2)) • v := by
  have hef' : E*F=F*E+H := by
    have h : E*F-F*E=H := hef
    simpa only [add_comm] using sub_eq_iff_eq_add.mp h
  have heq : casimir H E F=H*H-(2:ℝ) • H+(4:ℝ) • (E*F) := by
    rw [hef']
    unfold casimir
    module
  rw [heq]
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    Module.End.mul_apply,hf,map_zero,smul_zero,add_zero,hh,map_smul,smul_smul]
  module

variable [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V]

theorem book_casimir_lowest_primitive_apply {w : V} {μ : ℝ}
    (P : PrimitiveWeightVector b ell w μ) :
    bookCasimir w=(μ*(μ-2)) • w := by
  let ρ := LieModule.toEnd ℝ RealSl2 V
  have hef : ⁅ρ lambda,ρ ell⁆=ρ (-b) := by
    simpa only [LieHom.map_lie] using congrArg ρ bookBasis_triple.lie_e_f
  apply casimir_lowest_apply (ρ (-b)) (ρ lambda) (ρ ell) hef
  · exact P.primitive
  · have h := P.weight
    change -(ρ b w)=μ • w at h
    simpa only [map_neg,LinearMap.neg_apply] using h

theorem book_casimir_block_lowest_primitive_weight [FiniteDimensional ℝ V]
    (m : ℕ) (n : ℕ∞) {w : bookCasimirBlock (V := V) (casimirEigenvalue m) n}
    {μ : ℝ} (P : PrimitiveWeightVector b ell w μ) : μ=-(m:ℝ) := by
  have ts : IsSl2Triple b ell lambda := by
    simpa only [neg_neg] using bookBasis_triple.symm
  obtain ⟨j,hj⟩ := P.weight_eq_neg_nat ts
  let PA : PrimitiveWeightVector b ell (w:V) μ := {
    ne_zero := fun h => P.ne_zero (Subtype.ext h)
    primitive := congrArg Subtype.val P.primitive
    weight := congrArg Subtype.val P.weight }
  have hc := book_casimir_lowest_primitive_apply PA
  have hc' : bookCasimir (w:V)=casimirEigenvalue j • (w:V) := by
    have hjc : (-(j:ℝ))*(-(j:ℝ)-2)=casimirEigenvalue j := by
      unfold casimirEigenvalue
      ring
    simpa only [hj,hjc] using hc
  have he : (w:V)∈(bookCasimir (V := V)).eigenspace (casimirEigenvalue j) :=
    Module.End.mem_eigenspace_iff.mpr hc'
  have hcm : casimirEigenvalue j=casimirEigenvalue m := by
    by_contra hn
    have hz : (w:V)∈(⊥:Submodule ℝ V) :=
      ((bookCasimir (V := V)).disjoint_genEigenspace hn 1 n).le_bot ⟨he,w.property⟩
    exact PA.ne_zero hz
  have hJM : j=m := casimirEigenvalue_injective hcm
  simpa only [hJM] using hj

end CodexAIGC.MixedHodge.Sl2Lefschetz
