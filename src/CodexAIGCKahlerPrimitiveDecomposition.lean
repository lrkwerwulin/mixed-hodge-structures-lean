import CodexAIGCKahlerPrimitiveCovectors
import CodexAIGCKahlerSignedExteriorDegrees
import CodexAIGCSl2WeightPrimitiveDecomposition

/-! Actual real covector primitive layers L^r(ker Λ ∩ degree(k-2r)),
with negative degrees zero. Their span and independence are derived. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open Sl2Lefschetz
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

def framePrimitiveDegree (b : PairedFrame n M) (s : ℤ) :
    Submodule ℝ (ExteriorAlgebra ℝ M) :=
  (frameLefschetzLowering b).ker ⊓ signedExteriorDegree M s

def framePrimitiveRaisingLayer (b : PairedFrame n M) (k r : ℕ) :
    Submodule ℝ (ExteriorAlgebra ℝ M) :=
  (framePrimitiveDegree b ((k : ℤ) - 2 * (r : ℤ))).map ((frameLefschetzRaising b)^r)

theorem framePrimitiveDegree_high_eq_bot (b : PairedFrame n M) (k : ℕ) (hk : n < k) :
    framePrimitiveDegree b (k : ℤ) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  change x = 0
  change x ∈ (frameLefschetzLowering b).ker ⊓ signedExteriorDegree M (k : ℤ) at hx
  rw [signedExteriorDegree_nat] at hx
  let v : ⋀[ℝ]^k M := ⟨x, hx.2⟩
  have h := frame_primitive_high_degree_zero b k v hk hx.1
  exact congrArg Subtype.val h
theorem framePrimitiveRaisingLayer_book_eq (b : PairedFrame n M) (k r : ℕ) :
    letI := LieRingModule.compLieHom (ExteriorAlgebra ℝ M) (frameRepresentation b)
    letI := LieModule.compLieHom (ExteriorAlgebra ℝ M) (frameRepresentation b)
    bookWeightPrimitiveLayer (V := ExteriorAlgebra ℝ M) ((k : ℝ) - n) r =
      framePrimitiveRaisingLayer b k r := by
  letI := LieRingModule.compLieHom (ExteriorAlgebra ℝ M) (frameRepresentation b)
  letI := LieModule.compLieHom (ExteriorAlgebra ℝ M) (frameRepresentation b)
  have hL : raising (V := ExteriorAlgebra ℝ M) ell = frameLefschetzRaising b := by
    change frameRepresentation b ell = _
    exact frameRepresentation_ell b
  have hΛ : lowering (V := ExteriorAlgebra ℝ M) lambda = frameLefschetzLowering b := by
    change frameRepresentation b lambda = _
    exact frameRepresentation_lambda b
  have hB : LieModule.toEnd ℝ RealSl2 (ExteriorAlgebra ℝ M) Sl2Lefschetz.b =
      frameDegreeCartan b := by
    change frameRepresentation b Sl2Lefschetz.b = _
    exact frameRepresentation_b b
  have hscalar : (k : ℝ) - n - 2 * (r : ℝ) =
      (((k : ℤ) - 2 * (r : ℤ) : ℤ) : ℝ) - n := by
    push_cast
    ring
  simp only [bookWeightPrimitiveLayer, primitiveSpace, framePrimitiveRaisingLayer,
    framePrimitiveDegree, hL, hΛ, hB, hscalar,
    frameDegreeCartan_eigenspace_signedDegree]

theorem frame_primitive_layers_span (b : PairedFrame n M) (k : ℕ) :
    (⨆ r, framePrimitiveRaisingLayer b k r) = (⋀[ℝ]^k M) := by
  letI := LieRingModule.compLieHom (ExteriorAlgebra ℝ M) (frameRepresentation b)
  letI := LieModule.compLieHom (ExteriorAlgebra ℝ M) (frameRepresentation b)
  letI : FiniteDimensional ℝ (ExteriorAlgebra ℝ M) :=
    b.ExteriorAlgebra.finiteDimensional_of_finite
  have h := book_weight_primitive_decomposition_span (V := ExteriorAlgebra ℝ M) ((k : ℝ)-n)
  have hlayers : bookWeightPrimitiveLayer (V := ExteriorAlgebra ℝ M) ((k : ℝ)-n) =
      framePrimitiveRaisingLayer b k := by
    funext r
    exact framePrimitiveRaisingLayer_book_eq b k r
  have hB : LieModule.toEnd ℝ RealSl2 (ExteriorAlgebra ℝ M) Sl2Lefschetz.b =
      frameDegreeCartan b := by
    change frameRepresentation b Sl2Lefschetz.b = _
    exact frameRepresentation_b b
  rw [hlayers, hB, frameDegreeCartan_eigenspace_degree] at h
  exact h

theorem frame_primitive_layers_independent (b : PairedFrame n M) (k : ℕ) :
    iSupIndep (framePrimitiveRaisingLayer b k) := by
  letI := LieRingModule.compLieHom (ExteriorAlgebra ℝ M) (frameRepresentation b)
  letI := LieModule.compLieHom (ExteriorAlgebra ℝ M) (frameRepresentation b)
  letI : FiniteDimensional ℝ (ExteriorAlgebra ℝ M) :=
    b.ExteriorAlgebra.finiteDimensional_of_finite
  have h := book_weight_primitive_layers_independent (V := ExteriorAlgebra ℝ M) ((k : ℝ)-n)
  have hlayers : bookWeightPrimitiveLayer (V := ExteriorAlgebra ℝ M) ((k : ℝ)-n) =
      framePrimitiveRaisingLayer b k := by
    funext r
    exact framePrimitiveRaisingLayer_book_eq b k r
  rw [hlayers] at h
  exact h

theorem frame_primitive_decomposition (b : PairedFrame n M) (k : ℕ) :
    DirectSum.IsInternal (fun r : {r : ℕ | (k : ℝ) - n ≤ (r : ℝ)} =>
      (framePrimitiveRaisingLayer b k r.val).comap (⋀[ℝ]^k M).subtype) := by
  letI := LieRingModule.compLieHom (ExteriorAlgebra ℝ M) (frameRepresentation b)
  letI := LieModule.compLieHom (ExteriorAlgebra ℝ M) (frameRepresentation b)
  letI : FiniteDimensional ℝ (ExteriorAlgebra ℝ M) :=
    b.ExteriorAlgebra.finiteDimensional_of_finite
  have h := book_weight_primitive_decomposition (V := ExteriorAlgebra ℝ M) ((k : ℝ)-n)
  have hlayers : bookWeightPrimitiveLayer (V := ExteriorAlgebra ℝ M) ((k : ℝ)-n) =
      framePrimitiveRaisingLayer b k := by
    funext r
    exact framePrimitiveRaisingLayer_book_eq b k r
  have hB : LieModule.toEnd ℝ RealSl2 (ExteriorAlgebra ℝ M) Sl2Lefschetz.b =
      frameDegreeCartan b := by
    change frameRepresentation b Sl2Lefschetz.b = _
    exact frameRepresentation_b b
  rw [hlayers, hB, frameDegreeCartan_eigenspace_degree] at h
  exact h
end CodexAIGC.MixedHodge.KahlerCovectorOperators