import CodexAIGCNativeObjectDerivedGlobalSectionsLongExact

/-! Prepared, unverified: actual higher-global-sections acyclicity propagates
through a genuine source short exact sequence by its constructed long exact sequence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

/-- Acyclic means actual positive object-derived global sections vanish. -/
def NativeGlobalSectionsAcyclic (S : ModuleSheaf R X) : Prop :=
  ∀ n : ℕ, IsZero ((nativeDerivedGlobalSections R X (n+1)).obj S)

lemma nativeGlobalSectionsAcyclic_quotient
    (S : ShortComplex (ModuleSheaf R X)) (hS : S.ShortExact)
    (h₁ : NativeGlobalSectionsAcyclic R X S.X₁)
    (h₂ : NativeGlobalSectionsAcyclic R X S.X₂) :
    NativeGlobalSectionsAcyclic R X S.X₃ := by
  intro n
  have he := nativeObjectDerivedGlobalSections_exact_after_g R X S hS (n+1)
  apply he.isZero_X₂_iff.mpr
  constructor
  · exact (h₂ n).eq_of_src _ _
  · exact (h₁ (n+1)).eq_of_tgt _ _

lemma nativeDerivedGlobalSections_zero_map_epi
    (S : ShortComplex (ModuleSheaf R X)) (hS : S.ShortExact)
    (h₁ : NativeGlobalSectionsAcyclic R X S.X₁) :
    Epi ((nativeDerivedGlobalSections R X 0).map S.g) := by
  apply (nativeObjectDerivedGlobalSections_exact_after_g R X S hS 0).epi_f_iff.mpr
  exact (h₁ 0).eq_of_tgt _ _

/-- The statement is about the actual Γ arrow, using the natural degree-zero
right-derived dictionary rather than an arbitrary object isomorphism. -/
lemma nativeGlobalSections_map_epi_of_acyclic_kernel
    (S : ShortComplex (ModuleSheaf R X)) (hS : S.ShortExact)
    (h₁ : NativeGlobalSectionsAcyclic R X S.X₁) :
    Epi ((nativeGlobalSections R X).map S.g) := by
  let e := nativeDerivedGlobalSectionsZeroIso R X
  letI := nativeDerivedGlobalSections_zero_map_epi R X S hS h₁
  have hh := e.hom.naturality S.g
  haveI : Epi ((nativeDerivedGlobalSections R X 0).map S.g ≫ (e.app S.X₃).hom) :=
    inferInstance
  exact epi_of_epi_fac hh.symm

end CodexAIGC.MixedHodge.NativeModuleSheaves
