import CodexAIGCKahlerComplexPrimitiveInternal
import CodexAIGCKahlerHardLefschetzHodgeTypes
import CodexAIGCFieldComplexification

/-! Actual primitive layers are images of the actual lower exterior degree,
with the corrected degree k-2r. Prepared source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.KahlerCovectorOperators
open RealComplexification
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
local instance : LinearOrder (Fin n × Fin 2) := pairedFrameIndexLinearOrder n

def primitiveDegreeInDegree (b : PairedFrame n M) (j : ℕ) : Submodule ℝ (⋀[ℝ]^j M) :=
  (framePrimitiveDegree b (j:ℤ)).comap (⋀[ℝ]^j M).subtype

def degreePrimitiveRaising (b : PairedFrame n M) (j r k : ℕ) (h : k=j+2*r) :
    (⋀[ℝ]^j M) →ₗ[ℝ] (⋀[ℝ]^k M) :=
  (exteriorDegreeCast (raisingDegree j r) k (by rw [raisingDegree_eq,h])).toLinearMap.comp
    (degreeLefschetzRaisingPower b j r)

theorem degreePrimitiveRaising_coe (b : PairedFrame n M) (j r k : ℕ) (h : k=j+2*r)
    (x : ⋀[ℝ]^j M) :
    (degreePrimitiveRaising b j r k h x : ExteriorAlgebra ℝ M) =
      ((frameLefschetzRaising b)^r) (x : ExteriorAlgebra ℝ M) := by
  change (exteriorDegreeCast (raisingDegree j r) k (by rw [raisingDegree_eq,h]) (degreeLefschetzRaisingPower b j r x) :
    ExteriorAlgebra ℝ M) = _
  rw [exteriorDegreeCast_coe,degreeLefschetzRaisingPower_coe]

theorem primitiveLayerInDegree_eq_image (b : PairedFrame n M) (k : ℕ)
    (r : primitiveLayerIndex n k) (j : ℕ) (hk : k=j+2*r.val) :
    primitiveLayerInDegree b k r =
      (primitiveDegreeInDegree b j).map (degreePrimitiveRaising b j r.val k hk) := by
  have hi : ((k:ℤ)-2*(r.val:ℤ))=(j:ℤ) := by
    have hc : (k:ℤ)=(j:ℤ)+2*(r.val:ℤ) := by exact_mod_cast hk
    omega
  ext x
  constructor
  · intro hx
    change (x : ExteriorAlgebra ℝ M) ∈ (framePrimitiveDegree b ((k:ℤ)-2*(r.val:ℤ))).map
      ((frameLefschetzRaising b)^r.val) at hx
    obtain ⟨v,hv,he⟩ := hx
    rw [hi] at hv
    have hvj : v ∈ (⋀[ℝ]^j M) := by
      have h := hv.2
      rwa [signedExteriorDegree_nat] at h
    refine ⟨⟨v,hvj⟩,hv,?_⟩
    apply Subtype.ext
    rw [degreePrimitiveRaising_coe]
    exact he
  · rintro ⟨v,hv,rfl⟩
    change (degreePrimitiveRaising b j r.val k hk v : ExteriorAlgebra ℝ M) ∈
      (framePrimitiveDegree b ((k:ℤ)-2*(r.val:ℤ))).map ((frameLefschetzRaising b)^r.val)
    refine ⟨(v : ExteriorAlgebra ℝ M),?_,(degreePrimitiveRaising_coe b j r.val k hk v).symm⟩
    rw [hi]
    exact hv

theorem complexPrimitiveLayerInDegree_eq_image (b : PairedFrame n M) (k : ℕ)
    (r : primitiveLayerIndex n k) (j : ℕ) (hk : k=j+2*r.val) :
    complexPrimitiveLayerInDegree b k r =
      ((primitiveDegreeInDegree b j).baseChange ℂ).map
        ((degreePrimitiveRaising b j r.val k hk).baseChange ℂ) := by
  rw [complexPrimitiveLayerInDegree,primitiveLayerInDegree_eq_image b k r j hk,
    FieldComplexification.baseChange_map]

theorem primitiveDegreeInDegree_eq_kernel (b : PairedFrame n M) (j : ℕ) :
    primitiveDegreeInDegree b j =
      LinearMap.ker ((frameLefschetzLowering b).domRestrict (⋀[ℝ]^j M)) := by
  ext x
  simp only [primitiveDegreeInDegree,Submodule.mem_comap,framePrimitiveDegree,
    Submodule.mem_inf,LinearMap.mem_ker,signedExteriorDegree_nat,LinearMap.domRestrict_apply]
  exact and_iff_left x.property

end CodexAIGC.MixedHodge.KahlerCovectorOperators