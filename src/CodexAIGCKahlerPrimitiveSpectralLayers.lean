import CodexAIGCKahlerPrimitiveDecomposition
import CodexAIGCSl2PrimitiveSourceCompleteness

/-! Actual primitive Lefschetz layers are spectral spaces for L Lambda.
This is the algebraic separation needed to restrict the real decomposition
to true complex Hodge components. Prepared source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open Sl2Lefschetz
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

def primitiveLayerEigenvalue (n k r : ℕ) : ℝ :=
  (r:ℝ)*((n:ℝ)-(k:ℝ)+(r:ℝ)+1)

theorem framePrimitiveRaisingLayer_spectral (b : PairedFrame n M) (k r : ℕ)
    {x : ExteriorAlgebra ℝ M} (hx : x ∈ framePrimitiveRaisingLayer b k r) :
    frameLefschetzRaising b (frameLefschetzLowering b x) =
      primitiveLayerEigenvalue n k r • x := by
  obtain ⟨v,hv,rfl⟩ := hx
  by_cases hz : v=0
  · simp [hz,primitiveLayerEigenvalue]
  letI := LieRingModule.compLieHom (ExteriorAlgebra ℝ M) (frameRepresentation b)
  letI := LieModule.compLieHom (ExteriorAlgebra ℝ M) (frameRepresentation b)
  have hp : ⁅lambda,v⁆=0 := by
    change frameRepresentation b lambda v=0
    rw [frameRepresentation_lambda]
    exact hv.1
  have hw : ⁅Sl2Lefschetz.b,v⁆ = ((k:ℝ)-2*(r:ℝ)-(n:ℝ)) • v := by
    change frameRepresentation b Sl2Lefschetz.b v = _
    rw [frameRepresentation_b]
    have hmem := hv.2
    rw [← frameDegreeCartan_eigenspace_signedDegree b] at hmem
    have h := Module.End.mem_eigenspace_iff.mp hmem
    have hs : ((((k:ℤ)-2*(r:ℤ)):ℤ):ℝ)-(n:ℝ) = (k:ℝ)-2*(r:ℝ)-(n:ℝ) := by push_cast; ring
    rw [hs] at h
    exact h
  cases r with
  | zero =>
    simpa [primitiveLayerEigenvalue,pow_zero] using
      congrArg (frameLefschetzRaising b) (show frameLefschetzLowering b v=0 from hv.1)
  | succ r =>
    have h := book_lowering_raising_succ hz hp hw r
    change frameRepresentation b lambda (((frameRepresentation b ell)^(r+1)) v) =
      ((r+1:ℝ)*(-((k:ℝ)-2*((r+1:ℕ):ℝ)-(n:ℝ))-(r:ℝ))) •
        (((frameRepresentation b ell)^r) v) at h
    simp only [frameRepresentation_ell,frameRepresentation_lambda] at h
    rw [h,map_smul]
    rw [← Module.End.mul_apply,← pow_succ']
    congr 1
    simp only [primitiveLayerEigenvalue,Nat.cast_add,Nat.cast_one]
    ring

/-- On the genuinely allowed primitive layers the spectral parameter is
injective, including degrees above the middle. -/
theorem primitiveLayerEigenvalue_injective (n k : ℕ) :
    Function.Injective (fun r : {r : ℕ | (k:ℝ)-(n:ℝ) ≤ (r:ℝ)} =>
      primitiveLayerEigenvalue n k r) := by
  intro r s h
  apply Subtype.ext
  have hr := r.property
  have hs := s.property
  change (k:ℝ)-(n:ℝ) ≤ (r.val:ℝ) at hr
  change (k:ℝ)-(n:ℝ) ≤ (s.val:ℝ) at hs
  have hr0 : (0:ℝ) ≤ (r.val:ℝ) := Nat.cast_nonneg _
  have hs0 : (0:ℝ) ≤ (s.val:ℝ) := Nat.cast_nonneg _
  dsimp [primitiveLayerEigenvalue] at h
  have hsum : 0 < (n:ℝ)-(k:ℝ)+(r.val:ℝ)+(s.val:ℝ)+1 := by linarith
  have hprod : ((r.val:ℝ)-(s.val:ℝ))*
      ((n:ℝ)-(k:ℝ)+(r.val:ℝ)+(s.val:ℝ)+1)=0 := by nlinarith [h]
  have he : (r.val:ℝ)=(s.val:ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (ne_of_gt hsum))
  exact_mod_cast he

end CodexAIGC.MixedHodge.KahlerCovectorOperators