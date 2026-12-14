import CodexAIGCSl2AmbientPrimitiveDecomposition

/-! Actual powers identify consecutive images whenever they remain injective
on the primitive multiplicity space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def powerImageEquiv (f : Module.End ℝ V) (P : Submodule ℝ V) (j s : ℕ)
    (hi : Function.Injective ((f^(j+s)).comp P.subtype)) :
    P.map (f^j) ≃ₗ[ℝ] P.map (f^(j+s)) := by
  have hcomp : (f^s).comp (f^j)=f^(j+s) := by
    rw [show j+s=s+j by omega,pow_add]
    rfl
  have hinj : Function.Injective ((f^s).comp (P.map (f^j)).subtype) := by
    intro x y hxy
    obtain ⟨a,ha,hax⟩ := x.property
    obtain ⟨b,hb,hby⟩ := y.property
    have hab : (f^(j+s)) a=(f^(j+s)) b := by
      rw [← hcomp]
      change (f^s) ((f^j) a)=(f^s) ((f^j) b)
      rw [hax,hby]
      exact hxy
    have hsub : (⟨a,ha⟩ : P)=(⟨b,hb⟩ : P) := hi hab
    have haeq : a=b := congrArg Subtype.val hsub
    apply Subtype.ext
    rw [← hax,← hby,haeq]
  have hmap : (P.map (f^j)).map (f^s)=P.map (f^(j+s)) := by
    rw [← Submodule.map_comp,hcomp]
  exact (restrictedImageEquiv (f^s) (P.map (f^j)) hinj).trans
    (LinearEquiv.ofEq _ _ hmap)

@[simp] theorem powerImageEquiv_coe (f : Module.End ℝ V) (P : Submodule ℝ V) (j s : ℕ)
    (hi : Function.Injective ((f^(j+s)).comp P.subtype)) (v : P.map (f^j)) :
    (powerImageEquiv f P j s hi v : V)=(f^s) (v:V) := rfl

end CodexAIGC.MixedHodge.Sl2Lefschetz
