import CodexAIGCLogWeightDiagonalStalkIso
import CodexAIGCKoszulDiagonalSectionLocality
import CodexAIGCDiagonalActiveFaceCoefficients

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite

namespace CodexAIGC.DiagonalCycleBasisCriterion

open MixedHodge.PetersSteenbrink.Ch04 LogWeightPresheafComplex
  LogWeightDiagonalStalkRepresentatives PresheafExtendNatSectionNormalization
  DiagonalActiveFaceCoefficients KoszulDiagonalSectionGenerators

abbrev Coeff {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X} {x : X.space}
    (m : ℕ) (c : AdaptedChart D.component x) :=
  ↥(AdaptedChartActiveComponents.activeFaces c (m+1)) → ℂ

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℕ)
  (h₀ : ClosedUnderDerivative D (m : ℤ))
  (h₁ : ClosedUnderDerivative D ((m+1 : ℕ) : ℤ))
  (hW : ∀ (V : Set X.space) (p : ℕ) (a : LogarithmicForm D V p),
    LogWeightMembership D V p (m : ℤ) a →
      LogWeightMembership D V p ((m+1 : ℕ) : ℤ) a)
  (x : X.space) (c : AdaptedChart D.component x)

abbrev SC := LogWeightDiagonalStalkIso.rawSC D m h₀ h₁ hW x

/-- A concrete coefficient-to-cycle map has the original branch-combination
value whenever that combination is represented by an upper-weight section.
This is a representative formula, not an invertibility assumption. -/
def Normalizes (F : Coeff m c →ₗ[ℂ] (SC D m h₀ h₁ hW x).g.hom.ker) : Prop :=
  ∀ (a : Coeff m c) (U : Opens X.space) (hx : x ∈ U)
      (hU : (U : Set X.space) ⊆ c.chart.val.source)
      (b : logWeightSubmodule D U (m+1) ((m+1 : ℕ) : ℤ)),
    b.val = combination c U hU m (lift c a) →
      (F a).val = TopCat.Presheaf.germ ((rawGrade D m h₀ h₁ hW).X ((m+1 : ℕ) : ℤ)) U x hx
        (((cokernel.π (rawInclusion D m h₀ h₁ hW)).f ((m+1 : ℕ) : ℤ)).app (op U)
          ((termIso (natComplex D _ h₁) (m+1) U).inv b))

theorem bijective (V₀ : Opens X.space) (hx₀ : x ∈ V₀)
    (hV₀ : (V₀ : Set X.space) ⊆ c.chart.val.source)
    (F : Coeff m c →ₗ[ℂ] (SC D m h₀ h₁ hW x).g.hom.ker)
    (hF : Normalizes D m h₀ h₁ hW x c F) : Function.Bijective F := by
  have hinj : ∀ a, F a = 0 → a = 0 := by
    intro a ha
    obtain ⟨U,hxU,hUV,hweight⟩ :=
      KoszulDiagonalSectionLocality.combination_weight_locally c V₀ hx₀ hV₀ m (lift c a)
    have hU : (U : Set X.space) ⊆ c.chart.val.source := fun _ hy => hV₀ (hUV hy)
    rw [KoszulDiagonalSectionLocality.combination_restrict c V₀ hV₀ U hUV hU m] at hweight
    let b : logWeightSubmodule D U (m+1) ((m+1 : ℕ) : ℤ) :=
      ⟨combination c U hU m (lift c a),hweight⟩
    have hz : TopCat.Presheaf.germ ((rawGrade D m h₀ h₁ hW).X ((m+1 : ℕ) : ℤ)) U x hxU
        (((cokernel.π (rawInclusion D m h₀ h₁ hW)).f ((m+1 : ℕ) : ℤ)).app (op U)
          ((termIso (natComplex D _ h₁) (m+1) U).inv b)) = 0 :=
      (hF a U hxU hU b rfl).symm.trans (congrArg Subtype.val ha)
    obtain ⟨W,hxW,hWU,hlower⟩ := (germ_zero_iff_lower D m h₀ h₁ hW (m+1) U x hxU b).mp hz
    have hWc : (W : Set X.space) ⊆ c.chart.val.source := fun _ hy => hU (hWU hy)
    have hk := KoszulDiagonalSectionLocality.coefficients_zero_of_restrict_lower
      c U hU W hxW hWU hWc m (lift c a) (lift_inactive c a) hlower
    calc
      a = recover c (lift c a) := (recover_lift c a).symm
      _ = recover c 0 := congrArg (recover c) hk
      _ = 0 := by funext K; rfl
  constructor
  · intro a b hab
    apply sub_eq_zero.mp
    apply hinj (a-b)
    rw [map_sub, hab, sub_self]
  · intro z
    let z' : ((PresheafCokernelStalkRepresentatives.stalkComplex
        (rawGrade D m h₀ h₁ hW) x).d
          ((m+1 : ℕ) : ℤ) ((m+1+1 : ℕ) : ℤ)).hom.ker :=
      ⟨z.val, by
        have hz := z.property
        change ((PresheafCokernelStalkRepresentatives.stalkComplex
          (rawGrade D m h₀ h₁ hW) x).d
            ((m+1 : ℕ) : ℤ) (((m+1 : ℕ) : ℤ)+1)).hom z.val = 0 at hz
        change ((PresheafCokernelStalkRepresentatives.stalkComplex
          (rawGrade D m h₀ h₁ hW) x).d
            ((m+1 : ℕ) : ℤ) ((m+1+1 : ℕ) : ℤ)).hom z.val = 0
        simpa only [Int.natCast_add, Int.natCast_one] using hz⟩
    obtain ⟨V,hxV,a,hd,hz⟩ := exists_cycle_form D m h₀ h₁ hW x z'
    obtain ⟨U,hxU,hUV,hU,k,hk,hgen⟩ :=
      KoszulDiagonalSectionGenerators.local_generation c V hxV a.val a.property hd
    let j := homOfLE (show U ≤ V from hUV)
    let aU : logWeightSubmodule D U (m+1) ((m+1 : ℕ) : ℤ) :=
      (logWeightPresheaf D (m+1) ((m+1 : ℕ) : ℤ)).map j.op a
    let l : logWeightSubmodule D U (m+1) (m : ℤ) :=
      ⟨aU.val - combination c U hU m k,hgen⟩
    let l' : logWeightSubmodule D U (m+1) ((m+1 : ℕ) : ℤ) :=
      ⟨l.val,hW U (m+1) l.val l.property⟩
    let b := aU - l'
    let t := termIso (natComplex D _ h₁) (m+1) U
    let s := termIso (natComplex D _ h₀) (m+1) U
    let r := cokernel.π (rawInclusion D m h₀ h₁ hW)
    let P := ((r.f ((m+1 : ℕ) : ℤ)).app (op U)).hom.comp t.inv.hom
    have hi : ((rawInclusion D m h₀ h₁ hW).f ((m+1 : ℕ) : ℤ)).app (op U)
        (s.inv l) = t.inv l' := by
      apply (ModuleCat.mono_iff_injective t.hom).1 (by infer_instance)
      erw [PresheafExtendNatSectionNormalization.inclusion_value,
        hom_inv_value, hom_inv_value]
      apply Subtype.ext
      rfl
    have hπ : P l' = 0 := by
      change (r.f ((m+1 : ℕ) : ℤ)).app (op U) (t.inv l') = 0
      rw [← hi]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (fun f => f.f ((m+1 : ℕ) : ℤ))
          (cokernel.condition (rawInclusion D m h₀ h₁ hW))) (op U)) (s.inv l)
    have hab : P aU = P b := by
      calc
        P aU = P (b + l') := congrArg P (sub_add_cancel aU l').symm
        _ = P b + P l' := map_add P b l'
        _ = P b := by rw [hπ, add_zero]
    have hb : b.val = combination c U hU m (lift c (recover c k)) := by
      rw [lift_recover c k hk]
      change aU.val - (aU.val - combination c U hU m k) = _
      exact sub_sub_cancel _ _
    refine ⟨recover c k, Subtype.ext ?_⟩
    have hnorm := hF (recover c k) U hxU hU b hb
    have hres := germ_restrict D m h₀ h₁ hW (m+1) V U (show U ≤ V from hUV) x hxU hxV a
    exact hnorm.trans ((congrArg
      (TopCat.Presheaf.germ ((rawGrade D m h₀ h₁ hW).X ((m+1 : ℕ) : ℤ)) U x hxU) hab.symm).trans
        (hres.trans hz))

end CodexAIGC.DiagonalCycleBasisCriterion

#print axioms CodexAIGC.DiagonalCycleBasisCriterion.bijective
