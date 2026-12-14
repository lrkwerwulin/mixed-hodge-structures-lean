import CodexAIGCPresheafExtendNatSectionNormalization
import CodexAIGCPresheafCokernelStalkRepresentatives
import CodexAIGCLogWeightPresheafComplex
import CodexAIGCKoszulDiagonalSectionGenerators

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite

namespace CodexAIGC.LogWeightDiagonalStalkRepresentatives

open MixedHodge.PetersSteenbrink.Ch04 LogWeightPresheafComplex
  PresheafCokernelStalkRepresentatives PresheafExtendNatSectionNormalization

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X) (m : ℕ)
  (h₀ : ClosedUnderDerivative D (m : ℤ))
  (h₁ : ClosedUnderDerivative D ((m+1 : ℕ) : ℤ))
  (hW : ∀ (V : Set X.space) (p : ℕ) (a : LogarithmicForm D V p),
    LogWeightMembership D V p (m : ℤ) a →
      LogWeightMembership D V p ((m+1 : ℕ) : ℤ) a)

abbrev rawInclusion := intMap D h₀ h₁ hW
abbrev rawGrade := cokernel (rawInclusion D m h₀ h₁ hW)

theorem germ_restrict (p : ℕ) (V U : Opens X.space) (hUV : U ≤ V)
    (x : X.space) (hxU : x ∈ U) (hxV : x ∈ V)
    (a : logWeightSubmodule D V p ((m+1 : ℕ) : ℤ)) :
    TopCat.Presheaf.germ ((rawGrade D m h₀ h₁ hW).X (p : ℤ)) U x hxU
      (((cokernel.π (rawInclusion D m h₀ h₁ hW)).f (p : ℤ)).app (op U)
        ((termIso (natComplex D _ h₁) p U).inv
          ((logWeightPresheaf D p ((m+1 : ℕ) : ℤ)).map (homOfLE hUV).op a))) =
    TopCat.Presheaf.germ ((rawGrade D m h₀ h₁ hW).X (p : ℤ)) V x hxV
      (((cokernel.π (rawInclusion D m h₀ h₁ hW)).f (p : ℤ)).app (op V)
        ((termIso (natComplex D _ h₁) p V).inv a)) := by
  let j := homOfLE hUV
  let r := cokernel.π (rawInclusion D m h₀ h₁ hW)
  have ht : (termIso (natComplex D _ h₁) p U).inv
      ((logWeightPresheaf D p ((m+1 : ℕ) : ℤ)).map j.op a) =
      ((intComplex D _ h₁).X (p : ℤ)).map j.op
        ((termIso (natComplex D _ h₁) p V).inv a) := by
    exact ConcreteCategory.congr_hom
      (((natComplex D _ h₁).extendXIso ComplexShape.embeddingUpNat
        (i := p) (i' := (p : ℤ)) rfl).inv.naturality j.op) a
  rw [ht]
  have hr : ((r.f (p : ℤ)).app (op U))
      (((intComplex D _ h₁).X (p : ℤ)).map j.op
        ((termIso (natComplex D _ h₁) p V).inv a)) =
      ((rawGrade D m h₀ h₁ hW).X (p : ℤ)).map j.op
        (((r.f (p : ℤ)).app (op V))
          ((termIso (natComplex D _ h₁) p V).inv a)) :=
    ConcreteCategory.congr_hom ((r.f (p : ℤ)).naturality j.op)
      ((termIso (natComplex D _ h₁) p V).inv a)
  rw [hr]
  exact TopCat.Presheaf.germ_res_apply ((rawGrade D m h₀ h₁ hW).X (p : ℤ)) j x hxU _

theorem stalk_mem_range {A B : CochainComplex ((Opens X.space)ᵒᵖ ⥤ ModuleCat ℂ) ℤ}
    (i : A ⟶ B) (n : ℤ) (x : X.space) (b : (stalkComplex B x).X n)
    (hb : ((((TopCat.Presheaf.stalkFunctor (ModuleCat ℂ) x).mapHomologicalComplex
      (.up ℤ)).map (cokernel.π i)).f n) b = 0) :
    ∃ a : (stalkComplex A x).X n,
      ((((TopCat.Presheaf.stalkFunctor (ModuleCat ℂ) x).mapHomologicalComplex
        (.up ℤ)).map i).f n) a = b := by
  let F := HomologicalComplex.eval ((Opens X.space)ᵒᵖ ⥤ ModuleCat ℂ) (.up ℤ) n
  let E := TopCat.Presheaf.stalkFunctor (ModuleCat ℂ) x
  letI : E.Additive := inferInstanceAs
    ((TopCat.Presheaf.stalkFunctor (ModuleCat ℂ) x).Additive)
  letI : PreservesFiniteLimits E := by
    dsimp only [E, TopCat.Presheaf.stalkFunctor]
    letI : PreservesLimits
        ((Functor.whiskeringLeft (OpenNhds x)ᵒᵖ (Opens X.space)ᵒᵖ (ModuleCat ℂ)).obj
          (OpenNhds.inclusion x).op) := inferInstance
    exact comp_preservesFiniteLimits _ _
  letI : PreservesFiniteColimits E := inferInstanceAs
    (PreservesFiniteColimits (TopCat.Presheaf.stalkFunctor (ModuleCat ℂ) x))
  let S := ShortComplex.cokernelSequence i
  have hF : (S.map F).Exact := (ShortComplex.cokernelSequence_exact i).map F
  have hS : ((S.map F).map E).Exact := hF.map E
  exact (ShortComplex.moduleCat_exact_iff ((S.map F).map E)).1 hS b hb

/-- Every actual incoming-range vector in the quotient stalk is represented
by a lower-weight original logarithmic section on a neighborhood. -/
theorem exists_lower_form_of_kernel (p : ℕ) (x : X.space)
    (u : (stalkComplex (intComplex D _ h₁) x).X (p : ℤ))
    (hu : ((((TopCat.Presheaf.stalkFunctor (ModuleCat ℂ) x).mapHomologicalComplex
      (.up ℤ)).map (cokernel.π (rawInclusion D m h₀ h₁ hW))).f (p : ℤ)) u = 0) :
    ∃ (U : Opens X.space) (hx : x ∈ U) (a : logWeightSubmodule D U p (m : ℤ)),
      ((((TopCat.Presheaf.stalkFunctor (ModuleCat ℂ) x).mapHomologicalComplex
        (.up ℤ)).map (rawInclusion D m h₀ h₁ hW)).f (p : ℤ))
          (TopCat.Presheaf.germ ((intComplex D _ h₀).X (p : ℤ)) U x hx
            ((termIso (natComplex D _ h₀) p U).inv a)) = u := by
  obtain ⟨b,hb⟩ := stalk_mem_range (rawInclusion D m h₀ h₁ hW) (p : ℤ) x u hu
  obtain ⟨U,hx,a,ha⟩ := TopCat.Presheaf.exists_germ_eq ((intComplex D _ h₀).X (p : ℤ)) b
  refine ⟨U,hx,(termIso (natComplex D _ h₀) p U).hom a,?_⟩
  have hai : (termIso (natComplex D _ h₀) p U).inv
      ((termIso (natComplex D _ h₀) p U).hom a) = a :=
    ConcreteCategory.congr_hom (termIso (natComplex D _ h₀) p U).hom_inv_id a
  rw [hai, ha, hb]

/-- The vanishing of this original quotient germ is exactly an actual
lower-weight condition after restriction to a neighborhood. -/
theorem germ_zero_iff_lower (p : ℕ) (U : Opens X.space) (x : X.space) (hx : x ∈ U)
    (a : logWeightSubmodule D U p ((m+1 : ℕ) : ℤ)) :
    TopCat.Presheaf.germ ((rawGrade D m h₀ h₁ hW).X (p : ℤ)) U x hx
      (((cokernel.π (rawInclusion D m h₀ h₁ hW)).f (p : ℤ)).app (op U)
        ((termIso (natComplex D _ h₁) p U).inv a)) = 0 ↔
      ∃ (V : Opens X.space) (_ : x ∈ V) (hVU : V ≤ U),
        LogWeightMembership D V p (m : ℤ) (logFormRestrict D hVU p a.val) := by
  rw [germ_zero_iff_local_range]
  constructor
  · rintro ⟨V,hxV,hVU,b,hb⟩
    let b' := (termIso (natComplex D _ h₀) p V).hom b
    have hnat := congrArg (termIso (natComplex D _ h₁) p V).hom hb
    erw [PresheafExtendNatSectionNormalization.inclusion_value,
      restrict_value, hom_inv_value] at hnat
    have hval : b'.val = logFormRestrict D hVU p a.val :=
      congrArg (fun z : logWeightSubmodule D V p ((m+1 : ℕ) : ℤ) => z.val) hnat
    exact ⟨V,hxV,hVU,hval ▸ b'.property⟩
  · rintro ⟨V,hxV,hVU,hlower⟩
    let b : logWeightSubmodule D V p (m : ℤ) :=
      ⟨logFormRestrict D hVU p a.val,hlower⟩
    refine ⟨V,hxV,hVU,(termIso (natComplex D _ h₀) p V).inv b,?_⟩
    apply (ModuleCat.mono_iff_injective (termIso (natComplex D _ h₁) p V).hom).1
      (by infer_instance)
    erw [PresheafExtendNatSectionNormalization.inclusion_value,
      restrict_value, hom_inv_value, hom_inv_value]
    apply Subtype.ext
    rfl

/-- The actual raw graded stalk cycle is represented by an original
upper-weight logarithmic form, with derivative of actual lower weight. -/
theorem exists_cycle_form (x : X.space)
    (z : ((stalkComplex (rawGrade D m h₀ h₁ hW) x).d
      ((m+1 : ℕ) : ℤ) ((m+1+1 : ℕ) : ℤ)).hom.ker) :
    ∃ (U : Opens X.space) (hx : x ∈ U)
        (a : logWeightSubmodule D U (m+1) ((m+1 : ℕ) : ℤ)),
      LogWeightMembership D U (m+1+1) (m : ℤ) (logFormDerivative D U _ a.val) ∧
      TopCat.Presheaf.germ ((rawGrade D m h₀ h₁ hW).X ((m+1 : ℕ) : ℤ)) U x hx
        (((cokernel.π (rawInclusion D m h₀ h₁ hW)).f ((m+1 : ℕ) : ℤ)).app (op U)
          ((termIso (natComplex D _ h₁) (m+1) U).inv a)) = z.val := by
  obtain ⟨U,hx,a,⟨b,hb⟩,hz⟩ := exists_cycle_rep
    (rawInclusion D m h₀ h₁ hW) ((m+1 : ℕ) : ℤ) ((m+1+1 : ℕ) : ℤ) x z
  let a' := (termIso (natComplex D _ h₁) (m+1) U).hom a
  let b' := (termIso (natComplex D _ h₀) (m+1+1) U).hom b
  have hnat : ((natMap D h₀ h₁ hW).f (m+1+1)).app (op U) b' =
      ((natComplex D _ h₁).d (m+1) (m+1+1)).app (op U) a' := by
    erw [← PresheafExtendNatSectionNormalization.inclusion_value
      (natMap D h₀ h₁ hW) (m+1+1) U,
      hb, d_value]
  have hval : b'.val = logFormDerivative D U (m+1) a'.val := by
    have h := congrArg (fun a : logWeightSubmodule D U (m+1+1) ((m+1 : ℕ) : ℤ) => a.val) hnat
    rw [LogWeightPresheafComplex.inclusion_value,
      LogWeightPresheafComplex.differential_value] at h
    exact h
  refine ⟨U,hx,a',hval ▸ b'.property,?_⟩
  have ha : (termIso (natComplex D _ h₁) (m+1) U).inv a' = a :=
    ConcreteCategory.congr_hom (termIso (natComplex D _ h₁) (m+1) U).hom_inv_id a
  rw [ha]
  exact hz

/-- Applying the actual all-face local calculation to that representative
keeps the representative's original quotient germ. -/
theorem exists_cycle_combination (x : X.space) (c : AdaptedChart D.component x)
    (z : ((stalkComplex (rawGrade D m h₀ h₁ hW) x).d
      ((m+1 : ℕ) : ℤ) ((m+1+1 : ℕ) : ℤ)).hom.ker) :
    ∃ (V : Opens X.space) (hxV : x ∈ V)
        (a : logWeightSubmodule D V (m+1) ((m+1 : ℕ) : ℤ))
        (U : Opens X.space) (_ : x ∈ U) (hUV : U ≤ V)
        (hU : (U : Set X.space) ⊆ c.chart.val.source)
        (k : ↥(LogarithmicTopWeightSplit.faces c (m+1)) → Alt X 0),
      (∀ K, ¬ LogarithmicDiagonalConstants.active (LogarithmicTopWeightSplit.normals c)
        (c.chart.val x) K → k K = 0) ∧
      LogWeightMembership D U (m+1) (m : ℤ)
        (logFormRestrict D hUV (m+1) a.val -
          KoszulDiagonalSectionGenerators.combination c U hU m k) ∧
      TopCat.Presheaf.germ ((rawGrade D m h₀ h₁ hW).X ((m+1 : ℕ) : ℤ)) V x hxV
        (((cokernel.π (rawInclusion D m h₀ h₁ hW)).f ((m+1 : ℕ) : ℤ)).app (op V)
          ((termIso (natComplex D _ h₁) (m+1) V).inv a)) = z.val := by
  obtain ⟨V,hxV,a,hd,hz⟩ := exists_cycle_form D m h₀ h₁ hW x z
  obtain ⟨U,hxU,hUV,hU,k,hk,hgen⟩ :=
    KoszulDiagonalSectionGenerators.local_generation c V hxV a.val a.property hd
  exact ⟨V,hxV,a,U,hxU,hUV,hU,k,hk,hgen,hz⟩

end CodexAIGC.LogWeightDiagonalStalkRepresentatives

#print axioms CodexAIGC.LogWeightDiagonalStalkRepresentatives.exists_cycle_form
#print axioms CodexAIGC.LogWeightDiagonalStalkRepresentatives.exists_cycle_combination
#print axioms CodexAIGC.LogWeightDiagonalStalkRepresentatives.germ_zero_iff_lower
#print axioms CodexAIGC.LogWeightDiagonalStalkRepresentatives.exists_lower_form_of_kernel
#print axioms CodexAIGC.LogWeightDiagonalStalkRepresentatives.germ_restrict
