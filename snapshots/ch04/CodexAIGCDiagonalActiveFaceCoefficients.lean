import CodexAIGCAdaptedChartActiveComponents
import CodexAIGCLogarithmicDiagonalConstants
import CodexAIGCLogarithmicZeroNormalDeterminant

noncomputable section
set_option autoImplicit false
open TopologicalSpace

namespace CodexAIGC.DiagonalActiveFaceCoefficients

open MixedHodge.PetersSteenbrink.Ch04 LogarithmicTopWeightSplit
  AdaptedChartActiveComponents AlternatingCoordinateExpansion
  AlternatingCoordinateWedgeCoefficient LogarithmicZeroNormalDeterminant

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X} {x : X.space}
  (c : AdaptedChart D.component x) {m : ℕ}

theorem active_iff_subset (K : ↥(faces c (m+1))) :
    LogarithmicDiagonalConstants.active (normals c) (c.chart.val x) K ↔
      K.val ⊆ activeCoordinates c := by
  change (∀ j ∈ coordinateSet (normals c K), c.chart.val x j = 0) ↔ _
  rw [coordinateSet_normals]
  constructor
  · intro h j hj
    exact Finset.mem_filter.mpr ⟨face_subset c K hj, h j hj⟩
  · intro h j hj
    exact (Finset.mem_filter.mp (h hj)).2

/-- Keep the actual underlying face, hence its original normal enumeration. -/
def faceOfActive (K : ↥(activeFaces c (m+1))) : ↥(faces c (m+1)) :=
  ⟨K.val, (Finset.mem_filter.mp K.property).1⟩

def activeFaceEquiv :
    {K : ↥(faces c (m+1)) //
      LogarithmicDiagonalConstants.active (normals c) (c.chart.val x) K} ≃
        ↥(activeFaces c (m+1)) where
  toFun K := ⟨K.val.val, Finset.mem_filter.mpr
    ⟨K.val.property, (active_iff_subset c K.val).mp K.property⟩⟩
  invFun K := ⟨faceOfActive c K, (active_iff_subset c (faceOfActive c K)).mpr
    (Finset.mem_filter.mp K.property).2⟩
  left_inv K := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv K := by apply Subtype.ext; rfl

theorem activeFaceEquiv_symm_val (K : ↥(activeFaces c (m+1))) :
    ((activeFaceEquiv c).symm K).val = faceOfActive c K := rfl

def extend (a : ↥(activeFaces c (m+1)) → ℂ) (K : ↥(faces c (m+1))) : ℂ := by
  classical
  exact if h : K.val ⊆ activeCoordinates c then
    a ⟨K.val, Finset.mem_filter.mpr ⟨K.property, h⟩⟩ else 0

def extension : (↥(activeFaces c (m+1)) → ℂ) →ₗ[ℂ] (↥(faces c (m+1)) → ℂ) where
  toFun := extend c
  map_add' a b := by
    classical
    funext K
    by_cases h : K.val ⊆ activeCoordinates c
    · simp only [extend, dif_pos h, Pi.add_apply]
    · simp only [extend, dif_neg h, Pi.add_apply, add_zero]
  map_smul' r a := by
    classical
    funext K
    by_cases h : K.val ⊆ activeCoordinates c
    · simp only [extend, dif_pos h, Pi.smul_apply, RingHom.id_apply]
    · simp only [extend, dif_neg h, Pi.smul_apply, RingHom.id_apply, smul_zero]

theorem extend_active (a : ↥(activeFaces c (m+1)) → ℂ)
    (K : ↥(activeFaces c (m+1))) : extend c a (faceOfActive c K) = a K := by
  classical
  have h : (faceOfActive c K).val ⊆ activeCoordinates c :=
    (Finset.mem_filter.mp K.property).2
  rw [extend, dif_pos h]
  apply congrArg a
  apply Subtype.ext
  rfl

theorem extend_inactive (a : ↥(activeFaces c (m+1)) → ℂ)
    (K : ↥(faces c (m+1)))
    (hK : ¬ LogarithmicDiagonalConstants.active (normals c) (c.chart.val x) K) :
    extend c a K = 0 := by
  classical
  have h : ¬ K.val ⊆ activeCoordinates c := fun h => hK ((active_iff_subset c K).mpr h)
  rw [extend, dif_neg h]

def lift (a : ↥(activeFaces c (m+1)) → ℂ) (K : ↥(faces c (m+1))) : Alt X 0 :=
  ContinuousAlternatingMap.constOfIsEmpty ℂ (Coordinates X) (Fin 0) (extend c a K)

def recover (k : ↥(faces c (m+1)) → Alt X 0) (K : ↥(activeFaces c (m+1))) : ℂ :=
  scalar (k (faceOfActive c K))

theorem lift_inactive (a : ↥(activeFaces c (m+1)) → ℂ)
    (K : ↥(faces c (m+1)))
    (hK : ¬ LogarithmicDiagonalConstants.active (normals c) (c.chart.val x) K) :
    lift c a K = 0 := by
  rw [lift, extend_inactive c a K hK]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem recover_lift (a : ↥(activeFaces c (m+1)) → ℂ) : recover c (lift c a) = a := by
  funext K
  change extend c a (faceOfActive c K) = a K
  exact extend_active c a K

private theorem const_scalar (k : Alt X 0) :
    ContinuousAlternatingMap.constOfIsEmpty ℂ (Coordinates X) (Fin 0) (scalar k) = k := by
  apply ContinuousAlternatingMap.ext
  intro v
  change k (fun i : Fin 0 => Fin.elim0 i) = k v
  exact congrArg k (Subsingleton.elim _ _)

theorem lift_recover (k : ↥(faces c (m+1)) → Alt X 0)
    (hk : ∀ K, ¬ LogarithmicDiagonalConstants.active (normals c) (c.chart.val x) K → k K = 0) :
    lift c (recover c k) = k := by
  classical
  funext K
  by_cases h : K.val ⊆ activeCoordinates c
  · let K' : ↥(activeFaces c (m+1)) :=
      ⟨K.val, Finset.mem_filter.mpr ⟨K.property, h⟩⟩
    have hK' : faceOfActive c K' = K := Subtype.ext rfl
    rw [lift, extend, dif_pos h]
    change ContinuousAlternatingMap.constOfIsEmpty ℂ (Coordinates X) (Fin 0)
      (scalar (k (faceOfActive c K'))) = k K
    rw [hK']
    exact const_scalar (k K)
  · have hK : ¬ LogarithmicDiagonalConstants.active (normals c) (c.chart.val x) K :=
      fun hK => h ((active_iff_subset c K).mp hK)
    rw [lift, extend, dif_neg h, hk K hK]
    apply ContinuousAlternatingMap.ext
    intro v
    rfl

end CodexAIGC.DiagonalActiveFaceCoefficients

#print axioms CodexAIGC.DiagonalActiveFaceCoefficients.active_iff_subset
#print axioms CodexAIGC.DiagonalActiveFaceCoefficients.activeFaceEquiv
#print axioms CodexAIGC.DiagonalActiveFaceCoefficients.extension
#print axioms CodexAIGC.DiagonalActiveFaceCoefficients.lift_inactive
#print axioms CodexAIGC.DiagonalActiveFaceCoefficients.recover_lift
#print axioms CodexAIGC.DiagonalActiveFaceCoefficients.lift_recover
