import CodexAIGCGodementDirectImageSnake

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.GodementDirectImageConnecting

open CategoryTheory CategoryTheory.Limits HomologicalComplex
  MixedHodge.NativeGodement MixedHodge.NativeModuleSheaves
  MixedHodge.PetersSteenbrink.Ch04

variable (R : Type) [CommRing R] {X Y : TopCat} (j : X ⟶ Y)
  (S : ShortComplex (SheafCategory R X)) (hS : S.ShortExact)

local notation "P" => TopCat.Sheaf.pushforward (ModuleCat R) j
local notation "D" => GodementDirectImageSnake.input R j S hS

private def firstCokernelIso : (D).L₃.X₁ ≅
    cokernel ((P).map ((quotientProjection R X).app S.X₁)) := by
  let b := (P).map ((quotientProjection R X).app S.X₁)
  have h : b ≫ (D).v₂₃.τ₁ = 0 := congrArg (fun f => f.τ₁) (D).w₁₃
  have hc : IsColimit (CokernelCofork.ofπ (D).v₂₃.τ₁ h) :=
    (isColimitMapCoconeCoforkEquiv' ShortComplex.π₁ (D).w₁₃)
      (isColimitOfPreserves ShortComplex.π₁ (D).h₃)
  exact hc.coconePointUniqueUpToIso (colimit.isColimit (parallelPair b 0))

/-- The connecting morphism is defined in the original direct image complex,
using its first Godement quotient. -/
def connecting : (P).obj S.X₃ ⟶
    (directImageComplex R j (extendNat ((resolutionFunctor R X).obj S.X₁))).homology 1 :=
  (D).δ ≫ (firstCokernelIso R j S hS).hom ≫ (GodementDirectImageDegreeOne.iso R j S.X₁).inv

theorem comp_connecting : (P).map S.g ≫ connecting R j S hS = 0 := by
  let v := (firstCokernelIso R j S hS).hom ≫ (GodementDirectImageDegreeOne.iso R j S.X₁).inv
  change (D).L₀.g ≫ (D).δ ≫ v = 0
  calc
    _ = ((D).L₀.g ≫ (D).δ) ≫ v := (Category.assoc _ _ _).symm
    _ = 0 ≫ v := congrArg (fun f => f ≫ v) (D).L₀_g_δ
    _ = 0 := zero_comp

/-- The quotient of the pushed circle sections by the pushed real sections
embeds via the connecting morphism. -/
def ofCokernel : cokernel ((P).map S.g) ⟶
    (directImageComplex R j (extendNat ((resolutionFunctor R X).obj S.X₁))).homology 1 :=
  cokernel.desc _ (connecting R j S hS) (comp_connecting R j S hS)

theorem ofCokernel_mono : Mono (ofCokernel R j S hS) := by
  let q := cokernel.desc ((P).map S.g) (D).δ (D).L₀_g_δ
  haveI : Mono q := ((D).L₁'.exact_iff_mono_cokernel_desc).1 (D).L₁'_exact
  have H : ofCokernel R j S hS =
      q ≫ (firstCokernelIso R j S hS).hom ≫ (GodementDirectImageDegreeOne.iso R j S.X₁).inv := by
    apply (cancel_epi (cokernel.π ((P).map S.g))).1
    simp [ofCokernel, connecting, q]
  rw [H]
  infer_instance

#print axioms connecting
#print axioms ofCokernel_mono

end CodexAIGC.GodementDirectImageConnecting
