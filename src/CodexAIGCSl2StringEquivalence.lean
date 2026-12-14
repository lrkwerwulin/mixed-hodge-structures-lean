import CodexAIGCSl2StringActions

/-! Actual primitive strings of the same length are equivalent as Lie modules. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V T : Type*} [AddCommGroup V] [Module ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]
  [AddCommGroup T] [Module ℝ T]
  [LieRingModule RealSl2 T] [LieModule ℝ RealSl2 T] [FiniteDimensional ℝ T]
namespace PrimitiveWeightVector
variable {w : V} {v : T} {μ ν : ℝ}
  (P : PrimitiveWeightVector (-b) lambda w μ)
  (Q : PrimitiveWeightVector (-b) lambda v ν)
  (m : ℕ) (hm : μ=-(m:ℝ)) (hn : ν=-(m:ℝ))

def bookStringLinearEquiv : P.bookStringSubmodule m hm ≃ₗ[ℝ] Q.bookStringSubmodule m hn :=
  (P.bookStringBasis m hm).equiv
    (Q.bookStringBasis m hn) (Equiv.refl _)

@[simp] theorem bookStringLinearEquiv_basis (i : Fin (m+1)) :
    P.bookStringLinearEquiv Q m hm hn (P.bookStringBasis m hm i)=
      Q.bookStringBasis m hn i :=
  Module.Basis.equiv_apply _ _ _ _

theorem bookStringLinearEquiv_raising (x : P.bookStringSubmodule m hm) :
    P.bookStringLinearEquiv Q m hm hn ⁅ell,x⁆=
      ⁅ell,P.bookStringLinearEquiv Q m hm hn x⁆ := by
  let e := P.bookStringLinearEquiv Q m hm hn
  have h : e.toLinearMap.comp (LieModule.toEnd ℝ RealSl2 _ ell)=
      (LieModule.toEnd ℝ RealSl2 _ ell).comp e.toLinearMap := by
    apply (P.bookStringBasis m hm).ext
    intro i
    change e ⁅ell,P.bookStringBasis m hm i⁆=
      ⁅ell,e (P.bookStringBasis m hm i)⁆
    by_cases hi : i.val<m
    · let j : Fin m := ⟨i.val,hi⟩
      have hi' : i=(⟨j.val,by omega⟩ : Fin (m+1)) := by apply Fin.ext; rfl
      rw [hi',P.bookString_raising_succ m hm j]
      simp only [e,bookStringLinearEquiv_basis,Q.bookString_raising_succ]
    · have hi' : i=(⟨m,by omega⟩ : Fin (m+1)) := by
        apply Fin.ext
        change i.val=m
        omega
      rw [hi',P.bookString_raising_top m hm]
      simp only [map_zero,e,bookStringLinearEquiv_basis,Q.bookString_raising_top]
  exact LinearMap.congr_fun h x

theorem bookStringLinearEquiv_lowering (x : P.bookStringSubmodule m hm) :
    P.bookStringLinearEquiv Q m hm hn ⁅lambda,x⁆=
      ⁅lambda,P.bookStringLinearEquiv Q m hm hn x⁆ := by
  let e := P.bookStringLinearEquiv Q m hm hn
  have h : e.toLinearMap.comp (LieModule.toEnd ℝ RealSl2 _ lambda)=
      (LieModule.toEnd ℝ RealSl2 _ lambda).comp e.toLinearMap := by
    apply (P.bookStringBasis m hm).ext
    intro i
    change e ⁅lambda,P.bookStringBasis m hm i⁆=
      ⁅lambda,e (P.bookStringBasis m hm i)⁆
    by_cases hi : i.val=0
    · have hi' : i=0 := Fin.ext hi
      rw [hi',P.bookString_lowering_zero m hm]
      simp only [map_zero,e,bookStringLinearEquiv_basis,Q.bookString_lowering_zero]
    · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hi
      let k : Fin m := ⟨j,by omega⟩
      have hi' : i=(⟨k.val+1,by omega⟩ : Fin (m+1)) := by apply Fin.ext; exact hj
      rw [hi',P.bookString_lowering_succ m hm k]
      simp only [map_smul,e,bookStringLinearEquiv_basis,Q.bookString_lowering_succ]
  exact LinearMap.congr_fun h x

theorem bookStringLinearEquiv_cartan (x : P.bookStringSubmodule m hm) :
    P.bookStringLinearEquiv Q m hm hn ⁅b,x⁆=
      ⁅b,P.bookStringLinearEquiv Q m hm hn x⁆ := by
  let e := P.bookStringLinearEquiv Q m hm hn
  have h : e.toLinearMap.comp (LieModule.toEnd ℝ RealSl2 _ b)=
      (LieModule.toEnd ℝ RealSl2 _ b).comp e.toLinearMap := by
    apply (P.bookStringBasis m hm).ext
    intro i
    change e ⁅b,P.bookStringBasis m hm i⁆=
      ⁅b,e (P.bookStringBasis m hm i)⁆
    rw [P.bookString_cartan m hm i]
    simp only [map_smul,e,bookStringLinearEquiv_basis,Q.bookString_cartan]
  exact LinearMap.congr_fun h x

def bookStringLieEquiv : P.bookStringSubmodule m hm ≃ₗ⁅ℝ,RealSl2⁆ Q.bookStringSubmodule m hn :=
  { P.bookStringLinearEquiv Q m hm hn with
    map_lie' := by
      intro X x
      change P.bookStringLinearEquiv Q m hm hn ⁅X,x⁆=
        ⁅X,P.bookStringLinearEquiv Q m hm hn x⁆
      rw [bookBasis_expansion X]
      simp only [add_lie,smul_lie,map_add,map_smul,
        P.bookStringLinearEquiv_raising Q m hm hn,
        P.bookStringLinearEquiv_lowering Q m hm hn,
        P.bookStringLinearEquiv_cartan Q m hm hn] }

end PrimitiveWeightVector
end CodexAIGC.MixedHodge.Sl2Lefschetz

