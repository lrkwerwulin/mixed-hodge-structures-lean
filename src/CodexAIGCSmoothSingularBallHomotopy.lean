import CodexAIGCOpenTimeSmoothSingularHomotopy
import Mathlib.Analysis.Normed.Module.Convex

/-! The affine contraction of an open ball is defined only on the actual
open time domain where its value remains in that ball. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open TopologicalSpace Metric CategoryTheory
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def ballOpen (a : E) (r : ℝ) : Opens E := ⟨ball a r,isOpen_ball⟩

def ballAffineValue (a : E) (r : ℝ) (p : ballOpen a r × ℝ) : E :=
  (1-p.2) • (p.1:E) + p.2 • a

theorem ballAffineValue_contMDiff (a : E) (r : ℝ) :
    ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E) ∞ (ballAffineValue a r) := by
  exact ((contMDiff_const.sub contMDiff_snd).smul
    (contMDiff_subtype_val.comp contMDiff_fst)).add
      (contMDiff_snd.smul contMDiff_const)

def ballAffineTimeDomain (a : E) (r : ℝ) : Opens (ballOpen a r × ℝ) :=
  ⟨ballAffineValue a r ⁻¹' ball a r,
    isOpen_ball.preimage (ballAffineValue_contMDiff a r).continuous⟩

theorem ballAffineTimeDomain_contains (a : E) (r : ℝ) (hr : 0 < r)
    (x : ballOpen a r) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (x,t) ∈ ballAffineTimeDomain a r := by
  exact (convex_ball a r) x.2 (by simpa using hr)
    (sub_nonneg.mpr ht.2) ht.1 (by ring)

def ballAffineHomotopy (a : E) (r : ℝ) : ballAffineTimeDomain a r → ballOpen a r :=
  fun p => ⟨ballAffineValue a r p,p.2⟩

theorem ballAffineHomotopy_contMDiff (a : E) (r : ℝ) :
    ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E) ∞ (ballAffineHomotopy a r) := by
  apply (ContMDiff.subtypeVal_comp_iff ⟨ball a r,isOpen_ball⟩ _).mp
  exact (ballAffineValue_contMDiff a r).comp contMDiff_subtype_val

def ballSmoothSingularHomotopy (a : E) (r : ℝ) (hr : 0 < r) :
    SSet.Homotopy
      (smoothSingularMap (M := ballOpen a r) 𝓘(ℝ,E) 𝓘(ℝ,E) id contMDiff_id)
      (smoothSingularMap (M := ballOpen a r) 𝓘(ℝ,E) 𝓘(ℝ,E)
        (fun _ => (⟨a,by simpa [ballOpen] using hr⟩ : ballOpen a r)) contMDiff_const) := by
  apply openTimeSmoothSingularHomotopy 𝓘(ℝ,E) 𝓘(ℝ,E)
    (ballAffineTimeDomain a r) (ballAffineTimeDomain_contains a r hr)
    id (ballAffineHomotopy a r) (ballAffineHomotopy_contMDiff a r)
  · intro x
    rw [openTimeRawValue_of_mem _ _ _ _
      (ballAffineTimeDomain_contains a r hr x 0 ⟨le_rfl,zero_le_one⟩)]
    apply Subtype.ext
    simp [ballAffineHomotopy,ballAffineValue]
  · intro x
    rw [openTimeRawValue_of_mem _ _ _ _
      (ballAffineTimeDomain_contains a r hr x 1 ⟨zero_le_one,le_rfl⟩)]
    apply Subtype.ext
    simp [ballAffineHomotopy,ballAffineValue]

end CodexAIGC.MixedHodge.SmoothSingular


