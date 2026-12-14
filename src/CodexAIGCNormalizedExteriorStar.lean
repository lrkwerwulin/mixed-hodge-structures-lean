import CodexAIGCUpstreamExteriorHodgeStar
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Pi

/-! Prepared normalized top volume and true real inner-product exterior
pairing in an orthonormal basis. These lemmas supply actual data for the
Hodge star; no star-square or isometry property is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Module Set
open scoped InnerProductSpace
namespace CodexAIGC.MixedHodge.NormalizedExteriorStar
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [LinearOrder ι]

@[reducible] private def topIndexUnique (b : Basis ι ℝ E) :
    Unique (powersetCard ι (finrank ℝ E)) where
  default := ⟨Finset.univ,by simp [finrank_eq_card_basis b]⟩
  uniq s := Subtype.ext (Finset.eq_univ_of_card _ (by
    simpa only [powersetCard.mem_iff, finrank_eq_card_basis b] using s.property))

def normalizedVolume (b : Basis ι ℝ E) :
    ⋀[ℝ]^(finrank ℝ E) E ≃ₗ[ℝ] ℝ :=
  letI := topIndexUnique b
  (b.exteriorPower (finrank ℝ E)).equivFun.trans
    (LinearEquiv.funUnique (powersetCard ι (finrank ℝ E)) ℝ ℝ)

omit [FiniteDimensional ℝ E] in
lemma normalizedVolume_topVector (b : Basis ι ℝ E) :
    normalizedVolume b b.topVector = 1 := by
  classical
  letI := topIndexUnique b
  rw [← b.topVector_eq_exteriorPower (default : powersetCard ι (finrank ℝ E))]
  change (b.exteriorPower (finrank ℝ E)).repr ((b.exteriorPower (finrank ℝ E)) default) default = 1
  simp only [Basis.repr_self, Finsupp.single_eq_same]

omit [FiniteDimensional ℝ E] in
lemma inner_basis_dual (b : OrthonormalBasis ι ℝ E) (i : ι) :
    innerₗ E (b.toBasis i) = b.toBasis.dualBasis i := by
  apply LinearMap.ext
  intro v
  rw [innerₗ_apply_apply,Basis.dualBasis_apply]
  change ⟪b i,v⟫_ℝ = b.toBasis.repr v i
  rw [b.coe_toBasis_repr_apply,b.repr_apply_apply]

omit [FiniteDimensional ℝ E] in
lemma inner_bijective (b : OrthonormalBasis ι ℝ E) :
    Function.Bijective (innerₗ E) := by
  let e : E ≃ₗ[ℝ] Module.Dual ℝ E :=
    b.toBasis.equivFun.trans b.toBasis.dualBasis.equivFun.symm
  have he : innerₗ E = e.toLinearMap := by
    apply b.toBasis.ext
    intro i
    simpa [e] using inner_basis_dual b i
  rw [he]
  exact e.bijective

omit [FiniteDimensional ℝ E] in
lemma innerExterior_basis_dual (b : OrthonormalBasis ι ℝ E) (k : ℕ)
    (s : powersetCard ι k) :
    LinearMap.BilinForm.exteriorPower (innerₗ E) k (b.toBasis.exteriorPower k s) =
      (b.toBasis.exteriorPower k).dualBasis s := by
  have hm : exteriorPower.map k (innerₗ E) (b.toBasis.exteriorPower k s) =
      b.toBasis.dualBasis.exteriorPower k s := by
    rw [exteriorPower.basis_apply,exteriorPower.map_apply_ιMulti_family]
    have hfun : (innerₗ E) ∘ b.toBasis = b.toBasis.dualBasis := by
      funext i
      exact inner_basis_dual b i
    rw [hfun]
    exact (exteriorPower.basis_apply ℝ k b.toBasis.dualBasis s).symm
  rw [LinearMap.BilinForm.exteriorPower,LinearMap.comp_apply,hm]
  exact exteriorPower.pairingDual_apply_dualBasis_exteriorPower k b.toBasis s

def star (b : OrthonormalBasis ι ℝ E) {k l : ℕ} (hkl : k+l=finrank ℝ E) :
    ⋀[ℝ]^k E ≃ₗ[ℝ] ⋀[ℝ]^l E :=
  exteriorPower.hodgeStar (innerₗ E) (inner_bijective b) (normalizedVolume b.toBasis) hkl
end CodexAIGC.MixedHodge.NormalizedExteriorStar




