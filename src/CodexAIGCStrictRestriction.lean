import CodexAIGCSubcomplexPageFiltrations
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
variable {K A B S T : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup S] [Module K S] [AddCommGroup T] [Module K T]

theorem strict_restriction (i : S →ₗ[K] A) (j : T →ₗ[K] B)
    (d : S →ₗ[K] T) (D : A →ₗ[K] B) (hj : Function.Injective j)
    (hnat : j.comp d=D.comp i)
    (P : Submodule K S) (Q : Submodule K T)
    (P₀ P₁ : Submodule K A) (Q₀ Q₁ : Submodule K B)
    (hRange : LinearMap.range i=P₀) (hP : P.map i=P₁) (hQ : Q.map j=Q₁)
    (hQle : Q₁ ≤ Q₀)
    (hStrict₀ : P₀.map D=LinearMap.range D ⊓ Q₀)
    (hStrict₁ : P₁.map D=LinearMap.range D ⊓ Q₁) :
    P.map d=LinearMap.range d ⊓ Q := by
  have hd : (LinearMap.range d).map j=LinearMap.range D ⊓ Q₀ := by
    rw [← LinearMap.range_comp,hnat,LinearMap.range_comp,hRange,hStrict₀]
  apply Submodule.map_injective_of_injective hj
  rw [Submodule.map_inf _ hj,hd,hQ,inf_assoc,inf_eq_right.mpr hQle]
  rw [← Submodule.map_comp,hnat,Submodule.map_comp,hP,hStrict₁]

end CodexAIGC.MixedHodge
