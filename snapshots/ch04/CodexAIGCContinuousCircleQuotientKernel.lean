import CodexAIGCContinuousCircleQuotient
import CodexAIGCLocallyConstantModuleSheaf
import Mathlib.Topology.Instances.Int

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.ContinuousCircleQuotientKernel

open CategoryTheory TopologicalSpace Topology Opposite

/-- A continuous real function in the kernel of the unit-period circle
quotient uniquely factors through the discrete integers. -/
theorem existsUnique_integer_lift {T : Type} [TopologicalSpace T] (b : C(T, ℝ))
    (h : ∀ z, ContinuousCircleQuotient.quotient (b z) = 0) :
    ∃! a : LocallyConstant T ℤ, ∀ z, (a z : ℝ) = b z := by
  have hz (z : T) : ∃ n : ℤ, (n : ℝ) = b z := by
    have e : ((b z : ℝ) : AddCircle (1 : ℝ)) = 0 := h z
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp e
    exact ⟨n, by simpa only [zsmul_eq_mul, mul_one] using hn⟩
  let a (z : T) := Classical.choose (hz z)
  have ha (z : T) : (a z : ℝ) = b z := Classical.choose_spec (hz z)
  have hca : Continuous (fun z => (a z : ℝ)) := (funext ha).symm ▸ b.continuous
  have hc : Continuous a := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.mpr hca
  let A : LocallyConstant T ℤ := ⟨a, (IsLocallyConstant.iff_continuous a).mpr hc⟩
  refine ⟨A, ha, ?_⟩
  intro B hB
  apply LocallyConstant.ext
  intro z
  exact Int.cast_injective (α := ℝ) ((hB z).trans (ha z).symm)

/-- The integer sections are the locally constant sections of the
chapter's chosen integer sheaf, embedded pointwise in real functions. -/
def integerInclusion (X : TopCat) :
    LocallyConstantModuleSheaf.sheaf ℤ X ⟶ ContinuousFunctionsModule.sheaf X ℝ where
  hom :=
    { app := fun U => ModuleCat.ofHom
        { toFun := fun a => ⟨fun x => (a x : ℝ),
            Int.isClosedEmbedding_coe_real.continuous.comp a.isLocallyConstant.continuous⟩
          map_add' := by intro a b; ext x; exact Int.cast_add _ _
          map_smul' := by
            intro n a
            ext x
            simp only [ContinuousMap.smul_apply, ContinuousMap.coe_mk, RingHom.id_apply,
              LocallyConstant.smul_apply]
            exact map_zsmul (Int.castAddHom ℝ) n (a x) }
      naturality := by intro U V i; ext a x; rfl }

theorem comp_zero (X : TopCat) :
    integerInclusion X ≫ ContinuousFunctionsModule.map X ContinuousCircleQuotient.quotient = 0 := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change LocallyConstant U.unop ℤ at a
  apply ContinuousMap.ext
  intro x
  change (((a x : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨a x, by simp [zsmul_eq_mul]⟩

#print axioms existsUnique_integer_lift
#print axioms comp_zero

end CodexAIGC.ContinuousCircleQuotientKernel

