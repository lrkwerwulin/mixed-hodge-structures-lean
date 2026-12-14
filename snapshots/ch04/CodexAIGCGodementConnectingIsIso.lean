import CodexAIGCGodementDirectImageConnecting

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.GodementConnectingIsIso

open CategoryTheory CategoryTheory.Limits HomologicalComplex
  MixedHodge.NativeGodement MixedHodge.NativeModuleSheaves
  MixedHodge.PetersSteenbrink.Ch04

variable (R : Type) [CommRing R] {X Y : TopCat} (j : X ⟶ Y)
  (S : ShortComplex (SheafCategory R X)) (hS : S.ShortExact)

local notation "P" => TopCat.Sheaf.pushforward (ModuleCat R) j
local notation "D" => GodementDirectImageSnake.input R j S hS

private def nextCokernelIso : (D).L₃.X₂ ≅
    cokernel ((P).map ((quotientProjection R X).app S.X₂)) := by
  let b := (P).map ((quotientProjection R X).app S.X₂)
  have h : b ≫ (D).v₂₃.τ₂ = 0 := congrArg (fun f => f.τ₂) (D).w₁₃
  have hc : IsColimit (CokernelCofork.ofπ (D).v₂₃.τ₂ h) :=
    (isColimitMapCoconeCoforkEquiv' ShortComplex.π₂ (D).w₁₃)
      (isColimitOfPreserves ShortComplex.π₂ (D).h₃)
  exact hc.coconePointUniqueUpToIso (colimit.isColimit (parallelPair b 0))

/-- If the middle first higher direct image vanishes, the original connecting
morphism induces an isomorphism out of its stated cokernel. -/
theorem isIso_ofCokernel
    (h : IsZero ((directImageComplex R j
      (extendNat ((resolutionFunctor R X).obj S.X₂))).homology 1)) :
    IsIso (GodementDirectImageConnecting.ofCokernel R j S hS) := by
  have hz : IsZero (D).L₃.X₂ := h.of_iso
    (nextCokernelIso R j S hS ≪≫ (GodementDirectImageDegreeOne.iso R j S.X₂).symm)
  letI : Epi (D).δ := (D).epi_δ hz
  letI : Epi (GodementDirectImageConnecting.connecting R j S hS) := by
    unfold GodementDirectImageConnecting.connecting
    infer_instance
  letI : Epi (GodementDirectImageConnecting.ofCokernel R j S hS) :=
    epi_of_epi_fac (cokernel.π_desc _ _ _)
  letI : Mono (GodementDirectImageConnecting.ofCokernel R j S hS) :=
    GodementDirectImageConnecting.ofCokernel_mono R j S hS
  exact isIso_of_mono_of_epi _

#print axioms isIso_ofCokernel

end CodexAIGC.GodementConnectingIsIso
