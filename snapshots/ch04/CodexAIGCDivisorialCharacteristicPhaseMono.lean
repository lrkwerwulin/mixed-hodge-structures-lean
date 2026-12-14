import CodexAIGCDivisorialCharacteristicBranchRepresentatives
import CodexAIGCDivisorialCharacteristicPhaseEpi
import CodexAIGCSNCBranchPhaseBasis
import CodexAIGCCokernelGermLocalLift

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 480000

namespace CodexAIGC.DivisorialCharacteristicPhaseMono

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
  MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
  DivisorialCharacteristicPhase DivisorialCharacteristicRawRepresentative
  DivisorialPhaseSections SNCBranchOrderBasis

local notation "𝕋" => AddCircle (1 : ℝ)

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

/-- A characteristic germ is zero when its pushed circle class is zero.
Actual normal coordinates represent the germ, and their phase coefficients
vanish because the phase then admits a local real lift. -/
theorem mono : Mono (characteristic D) := by
  let H := divisorialCharacteristic D
  let Q := circleCokernel D
  let p := circleProjection D
  let q := (TopCat.Sheaf.pushforward (ModuleCat ℤ) D.inclusion).map
    (ContinuousFunctionsModule.map (TopCat.of D.openComplement) ContinuousCircleQuotient.quotient)
  apply (TopCat.Presheaf.mono_iff_stalk_mono (characteristic D)).2
  intro x
  let F := TopCat.Presheaf.stalkFunctor (ModuleCat ℤ) x
  let f := (characteristic D).hom
  apply (ModuleCat.mono_iff_injective (F.map f)).2
  apply (injective_iff_map_eq_zero (F.map f).hom).2
  intro t ht
  obtain ⟨V,hxV,s,hs⟩ := TopCat.Presheaf.exists_germ_eq H.obj t
  obtain ⟨c⟩ := D.adapted x
  obtain ⟨W,hWV,hW,hxW,n,hn⟩ :=
    DivisorialCharacteristicBranchRepresentatives.locally_represents D c s hxV
  let a := groupClass D c W hW n
  let v := (rawToCharacteristic D).app (op W) a
  have hv : TopCat.Presheaf.germ H.obj W x hxW v = t :=
    (congrArg (TopCat.Presheaf.germ H.obj W x hxW) hn).trans
      ((TopCat.Presheaf.germ_res_apply H.obj (homOfLE hWV) x hxW s).trans hs)
  have hφ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (DivisorialCharacteristicPhaseEpi.raw_formula D) (op W)) a
  change f.app (op W) v = p.hom.app (op W) (completedPhase D W a) at hφ
  have ht' : TopCat.Presheaf.germ Q.obj W x hxW
      (p.hom.app (op W) (completedPhase D W a)) = 0 := by
    have hF := TopCat.Presheaf.stalkFunctor_map_germ_apply W x hxW f v
    exact (congrArg (TopCat.Presheaf.germ Q.obj W x hxW) hφ).symm.trans
      (hF.symm.trans ((congrArg (F.map f) hv).trans ht))
  obtain ⟨U,hUW,hxU,g,hg⟩ :=
    CokernelGermLocalLift.exists_lift ℤ q W (completedPhase D W a) x hxW ht'
  let realLift : C(over D U, ℝ) := g
  have hn₀ : n = 0 :=
    SNCBranchPhaseBasis.zero_of_local_lift D c hW hUW hxU n realLift (fun y =>
      congrArg (fun s : C(over D U, 𝕋) => s y) hg)
  have ha : a = 0 := by simp [a, groupClass, hn₀]
  rw [← hv]
  change TopCat.Presheaf.germ H.obj W x hxW ((rawToCharacteristic D).app (op W) a) = 0
  rw [ha, map_zero, map_zero]

#print axioms mono

end CodexAIGC.DivisorialCharacteristicPhaseMono
