import CodexAIGCSimplexAmbientFaceInsertion

/-! Cubical parametrizations use actual preimages of the extension
neighborhood. Affine face restrictions commute on those real domains. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

def ExtendedSimplex.cubeDomain {n : ℕ} (s : ExtendedSimplex (M := M) I n) :
    Opens (Fin n → ℝ) :=
  ⟨cubeSimplexPolynomial n ⁻¹' (s.neighborhood : Set (Fin (n+1) → ℝ)),
    s.neighborhood.isOpen.preimage (cubeSimplexPolynomial_contDiff n).continuous⟩

def ExtendedSimplex.cubeParameterMap {n : ℕ} (s : ExtendedSimplex (M := M) I n) :
    s.cubeDomain → s.neighborhood := fun x => ⟨cubeSimplexPolynomial n x,x.2⟩

theorem ExtendedSimplex.cubeParameterMap_contMDiff {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) :
    ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin (n+1) → ℝ) ∞ s.cubeParameterMap := by
  apply (ContMDiff.subtypeVal_comp_iff s.neighborhood _).mp
  exact (cubeSimplexPolynomial_contDiff n).contMDiff.comp contMDiff_subtype_val

theorem ExtendedSimplex.cubeDomain_lowerFace {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+1)) (i : Fin (n+1))
    (x : Fin n → ℝ) :
    i.insertNth (α := fun _ => ℝ) 0 x ∈ s.cubeDomain ↔ x ∈ (s.face i.succ).cubeDomain := by
  change cubeSimplexPolynomial (n+1) (i.insertNth (α := fun _ => ℝ) 0 x) ∈ s.neighborhood ↔
    simplexAmbientMap i.succ.succAbove (cubeSimplexPolynomial n x) ∈ s.neighborhood
  rw [simplexAmbientMap_lowerCubeFace]

theorem ExtendedSimplex.cubeDomain_upperZeroFace {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+1)) (x : Fin n → ℝ) :
    (0 : Fin (n+1)).insertNth (α := fun _ => ℝ) 1 x ∈ s.cubeDomain ↔
      x ∈ (s.face 0).cubeDomain := by
  change cubeSimplexPolynomial (n+1) ((0 : Fin (n+1)).insertNth (α := fun _ => ℝ) 1 x) ∈ s.neighborhood ↔
    simplexAmbientMap (0 : Fin (n+2)).succAbove (cubeSimplexPolynomial n x) ∈ s.neighborhood
  rw [simplexAmbientMap_upperCubeFace]

theorem ExtendedSimplex.cubeExtension_lowerFace {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+1)) (i : Fin (n+1))
    (x : Fin n → ℝ) (hx : i.insertNth (α := fun _ => ℝ) 0 x ∈ s.cubeDomain) :
    s.extension ⟨cubeSimplexPolynomial (n+1) (i.insertNth (α := fun _ => ℝ) 0 x),hx⟩ =
      (s.face i.succ).extension
        ⟨cubeSimplexPolynomial n x,(s.cubeDomain_lowerFace (n := n) i x).mp hx⟩ := by
  apply congrArg s.extension
  apply Subtype.ext
  exact simplexAmbientMap_lowerCubeFace n i x

theorem ExtendedSimplex.cubeExtension_upperZeroFace {n : ℕ}
    (s : ExtendedSimplex (M := M) I (n+1)) (x : Fin n → ℝ)
    (hx : (0 : Fin (n+1)).insertNth (α := fun _ => ℝ) 1 x ∈ s.cubeDomain) :
    s.extension ⟨cubeSimplexPolynomial (n+1) ((0 : Fin (n+1)).insertNth (α := fun _ => ℝ) 1 x),hx⟩ =
      (s.face 0).extension
        ⟨cubeSimplexPolynomial n x,(s.cubeDomain_upperZeroFace (n := n) x).mp hx⟩ := by
  apply congrArg s.extension
  apply Subtype.ext
  exact simplexAmbientMap_upperCubeFace n x

end CodexAIGC.MixedHodge.SmoothSingular

