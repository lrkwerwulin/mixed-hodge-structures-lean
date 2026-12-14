import CodexAIGCIsomorphisms

/-! Bijective pure Hodge morphisms have genuine filtration-preserving inverses. -/
noncomputable section

namespace CodexAIGC.MixedHodge

namespace PureHodgeMorphism

variable {V U : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  {k : ℤ} {H : PureHodgeStructure V k} {G : PureHodgeStructure U k}

def inverse (f : PureHodgeMorphism H G) (hf : Function.Bijective f.linear) :
    PureHodgeMorphism G H where
  linear := (LinearEquiv.ofBijective f.linear hf).symm.toLinearMap
  preserves := by
    intro p
    let e := (LinearEquiv.ofBijective f.linear hf).baseChange ℚ ℂ V U
    exact strict_inverse_preserves e (H.hodge.step p) (G.hodge.step p) (f.strict_hodge_step p)

@[simp] theorem inverse_comp (f : PureHodgeMorphism H G) (hf : Function.Bijective f.linear) :
    comp (f.inverse hf) f = id H := by
  apply pureHodgeMorphism_ext
  ext x
  exact (LinearEquiv.ofBijective f.linear hf).symm_apply_apply x

@[simp] theorem comp_inverse (f : PureHodgeMorphism H G) (hf : Function.Bijective f.linear) :
    comp f (f.inverse hf) = id G := by
  apply pureHodgeMorphism_ext
  ext x
  exact (LinearEquiv.ofBijective f.linear hf).apply_symm_apply x

end PureHodgeMorphism

namespace PureHodgeCat
open CategoryTheory

def isoOfBijective {k : ℤ} {X Y : PureHodgeCat k} (f : X ⟶ Y)
    (hf : Function.Bijective f.linear) : X ≅ Y where
  hom := f
  inv := f.inverse hf
  hom_inv_id := f.inverse_comp hf
  inv_hom_id := f.comp_inverse hf

end PureHodgeCat

end CodexAIGC.MixedHodge
