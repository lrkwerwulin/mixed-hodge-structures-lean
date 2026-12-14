import CodexAIGCSmoothSingularConstantFactorization
import CodexAIGCSmoothSingularRealParameterCochainHomotopy

/-! Actual affine contraction of a real normed space, including its
smoothness, proves positive-degree vanishing for native smooth singular
cochains. No contraction or positive acyclicity is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def euclideanAffineHomotopy (a : E) (p : E × ℝ) : E :=
  (1-p.2) • p.1 + p.2 • a

lemma euclideanAffineHomotopy_contMDiff (a : E) :
    ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E) ∞ (euclideanAffineHomotopy a) := by
  have h : ContDiff ℝ ∞ (euclideanAffineHomotopy a) :=
    ((contDiff_const.sub contDiff_snd).smul contDiff_fst).add
      (contDiff_snd.smul contDiff_const)
  rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
  exact h.contMDiff

lemma euclideanSmoothSingularCochain_isZero_homology (a : E) (n : ℕ) (hn : n ≠ 0) :
    IsZero ((smoothSingularCochainComplex (M := E) 𝓘(ℝ,E)).homology n) := by
  have hh := smoothSingularRealParameterCochainHomotopy_homologyMap_eq
    𝓘(ℝ,E) 𝓘(ℝ,E) (euclideanAffineHomotopy a) (euclideanAffineHomotopy_contMDiff a)
      id (fun _ => a) contMDiff_id contMDiff_const
        (fun x => by simp [euclideanAffineHomotopy])
        (fun x => by simp [euclideanAffineHomotopy]) n
  rw [smoothSingularCochainPullback_id,homologyMap_id,
    smoothSingularConstantCochain_homologyMap_zero 𝓘(ℝ,E) a n hn] at hh
  exact (IsZero.iff_id_eq_zero _).mpr hh

lemma euclideanSmoothSingularCochain_exactAt (a : E) (n : ℕ) (hn : n ≠ 0) :
    (smoothSingularCochainComplex (M := E) 𝓘(ℝ,E)).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact euclideanSmoothSingularCochain_isZero_homology a n hn

end CodexAIGC.MixedHodge.SmoothSingular
