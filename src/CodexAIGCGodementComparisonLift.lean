import CodexAIGCStrictInjectiveLift
import CodexAIGCGodementConstantMono
import CodexAIGCNativeBoundedBelowResolutionFunctor

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.GodementComparisonLift
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves

theorem exists_lift (R : Type) [CommRing R] (T : TopCat)
    (C : CochainComplex.Plus (ModuleSheaf R T))
    (u : constantComplex R T ⟶ nativePlusInjectiveComplex R T C) :
    ∃ g : extendNat (godementConstantNat R T) ⟶ nativePlusInjectiveComplex R T C,
      godementConstantAugmentation R T ≫ g = u := by
  let N := nativePlusLowerBound R T C
  letI : C.obj.IsStrictlyGE N := nativePlusLowerBound_isStrictlyGE R T C
  let J : CochainComplex.Plus (ModuleSheaf R T) :=
    ⟨nativePlusInjectiveComplex R T C,
      ⟨N-1,nativeComplexInjectiveReplacement_isStrictlyGE R T C.obj N⟩⟩
  let a := constantsToGodementPlus R T
  letI : Mono a.hom := GodementConstantMono.mono R T
  letI : Mono a := (CochainComplex.Plus.mono_iff a).mpr inferInstance
  letI : QuasiIso a.hom := constantsToGodement_quasiIso R T
  letI (n : ℤ) : Injective (J.obj.X n) :=
    nativeComplexInjectiveReplacement_degree_injective R T C.obj N n
  let v : constantPlus R T ⟶ J := ObjectProperty.homMk u
  obtain ⟨g,hg⟩ := StrictInjectiveLift.exists_lift a v
  exact ⟨g.hom, congrArg (fun m : constantPlus R T ⟶ J => m.hom) hg⟩

end CodexAIGC.GodementComparisonLift
