import CodexAIGCPureCohomologyEuler

/-! Reweighting by an equality changes neither the actual mixed object nor its class. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.PureEuler
open CategoryTheory
variable {V U : Type u} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U] {k l : ℤ}

 theorem object_reweight (H : PureHodgeStructure V k) (h : k=l) :
    object (H.reweight h) = object H := by
  subst l
  rfl

 def objectReweightIso (H : PureHodgeStructure V k) (h : k=l) :
    object (H.reweight h) ≅ object H := eqToIso (object_reweight H h)

 def reweightMorphism {H : PureHodgeStructure V k} {G : PureHodgeStructure U k}
    (f : PureHodgeMorphism H G) (h : k=l) :
    PureHodgeMorphism (H.reweight h) (G.reweight h) := by
  subst l
  exact f

 theorem image_reweight_object {H : PureHodgeStructure V k} {G : PureHodgeStructure U k}
    (f : PureHodgeMorphism H G) (h : k=l) :
    object (reweightMorphism f h).image = object f.image := by
  subst l
  rfl

end CodexAIGC.MixedHodge.PureEuler
