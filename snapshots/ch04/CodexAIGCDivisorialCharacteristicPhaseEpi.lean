import CodexAIGCDivisorialCharacteristicPhase
import CodexAIGCSNCDivisorialPhasesLocallyGenerate
import CodexAIGCDivisorialCharacteristicRawRepresentative

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.DivisorialCharacteristicPhaseEpi

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
  MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
  DivisorialPhaseSections DivisorialCharacteristicPhase
  DivisorialCharacteristicRawRepresentative

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

theorem raw_formula : rawToCharacteristic D ≫ (characteristic D).hom = raw D := by
  unfold characteristic
  exact DivisorialCharacteristicRawRepresentative.formula D (circleCokernel D) (raw D) _

/-- The actual characteristic map is epic because every circle germ is
represented by the normal phases at the center of an original SNC chart. -/
theorem epi : Epi (characteristic D) := by
  let Q := circleCokernel D
  let C := circleDirectImage D
  let p := circleProjection D
  let q := (TopCat.Sheaf.pushforward (ModuleCat ℤ) D.inclusion).map
    (ContinuousFunctionsModule.map (TopCat.of D.openComplement) ContinuousCircleQuotient.quotient)
  letI : Epi p := inferInstanceAs (Epi (cokernel.π q))
  have hP := (TopCat.Presheaf.isLocallySurjective_iff p.hom).1
    ((TopCat.Sheaf.isLocallySurjective_iff_epi p).2 inferInstance)
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi (characteristic D)).1
  apply (TopCat.Presheaf.isLocallySurjective_iff (characteristic D).hom).2
  intro U t x hx
  obtain ⟨V, hVU, ⟨s, hs⟩, hxV⟩ := hP U t x hx
  obtain ⟨W, hWV, hxW, a, g, hg⟩ := SNCDivisorialPhasesLocallyGenerate.locally_generate D s hxV
  let i := homOfLE hVU
  let j := homOfLE hWV
  let h := hWV.trans hVU
  let w := (rawToCharacteristic D).app (op W) a
  refine ⟨W, h, ⟨w, ?_⟩, hxW⟩
  have hraw := ConcreteCategory.congr_hom (NatTrans.congr_app (raw_formula D) (op W)) a
  change ((characteristic D).hom.app (op W)) w =
    (p.hom.app (op W)) (completedPhase D W a) at hraw
  let G := C(over D W, AddCircle (1 : ℝ))
  let lift : G := q.hom.app (op W) g
  let phase : G := completedPhase D W a
  let projection : G →ₗ[ℤ] (Q.obj.obj (op W)) := (p.hom.app (op W)).hom
  have hg' : (C.obj.map j.op s : G) = lift + phase := hg
  have hpq := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun f => f.hom) (cokernel.condition q)) (op W)) g
  change projection lift = 0 at hpq
  have hc : p.hom.app (op W) (C.obj.map j.op s) = p.hom.app (op W) (completedPhase D W a) := by
    change projection (C.obj.map j.op s) = projection phase
    rw [hg', map_add, hpq, zero_add]
  have hn := ConcreteCategory.congr_hom (p.hom.naturality j.op) s
  change p.hom.app (op W) (C.obj.map j.op s) = Q.obj.map j.op (p.hom.app (op V) s) at hn
  rw [hraw, ← hc, hn]
  change Q.obj.map j.op (p.hom.app (op V) s) = Q.obj.map (homOfLE h).op t
  change p.hom.app (op V) s = Q.obj.map i.op t at hs
  rw [hs, ← ConcreteCategory.comp_apply, ← Q.obj.map_comp]
  rfl

#print axioms raw_formula
#print axioms epi

end CodexAIGC.DivisorialCharacteristicPhaseEpi
