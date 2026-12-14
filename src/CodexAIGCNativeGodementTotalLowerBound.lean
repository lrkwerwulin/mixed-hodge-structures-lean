import CodexAIGCNativeGodementDiagonalSupport

/-! Prepared and unverified: the actual signed total Godement complex
retains the lower bound of the original sheaf complex. This follows from
the genuine colimit inclusions of each zero term below that bound. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits CochainComplex
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

theorem integerBicomplex_term_isZero_below_diagonal
    (K : CochainComplex (SheafCategory R X) ℤ) (N n i j : ℤ)
    [K.IsStrictlyGE N] (hn : n < N) (hij : i+j=n) :
    IsZero ((((integerBicomplexFunctor R X).obj K).X i).X j) := by
  by_cases hi : i < N
  · exact integerBicomplex_term_isZero_of_horizontal R X K i j
      (K.isZero_of_isStrictlyGE N i hi)
  · exact CochainComplex.isZero_of_isStrictlyGE
      (((integerBicomplexFunctor R X).obj K).X i) 0 j (by omega)

instance totalResolution_isStrictlyGE
    (K : CochainComplex (SheafCategory R X) ℤ) (N : ℤ) [K.IsStrictlyGE N] :
    ((totalResolutionFunctor R X).obj K).IsStrictlyGE N := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro n hn
  rw [IsZero.iff_id_eq_zero]
  change 𝟙 ((((integerBicomplexFunctor R X).obj K).total (.up ℤ)).X n) = 0
  apply HomologicalComplex₂.total.hom_ext
  intro i j hij
  exact (integerBicomplex_term_isZero_below_diagonal R X K N n i j hn
    (show i+j=n from hij)).eq_of_src _ _

end CodexAIGC.MixedHodge.NativeGodement
