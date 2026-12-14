import CodexAIGCLogarithmicNormalExpansion
import CodexAIGCLogarithmicNormalDifferential
import CodexAIGCLogarithmicDeterminantAppend

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace CodexAIGC.LogarithmicTopWeightSplit

open MixedHodge.PetersSteenbrink.Ch04
  AlternatingCoordinateExpansion AlternatingCoordinateWedgeCoefficient
  CoordinateDeterminantWedge LogarithmicCoordinateWeight LogarithmicWeightChartExpansion
  LogarithmicFactorDerivative

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {x : X.space} (c : AdaptedChart D.component x)

def branches : Finset (Fin X.dimension) := Finset.univ.filter (fun j => j.val < c.branches)

def faces (m : ℕ) : Finset (Finset (Fin X.dimension)) :=
  (branches c).powerset.filter (fun K => K.card = m)

theorem face_subset {m : ℕ} (K : ↥(faces c m)) : K.val ⊆ branches c :=
  Finset.mem_powerset.1 (Finset.mem_filter.1 K.property).1

private theorem face_card {m : ℕ} (K : ↥(faces c m)) : K.val.card = m :=
  (Finset.mem_filter.1 K.property).2

private def enumeration {m : ℕ} (K : ↥(faces c m)) : Fin m ≃ ↥K.val :=
  (finCongr (face_card c K).symm).trans (Finset.equivFin K.val).symm

def normals {m : ℕ} (K : ↥(faces c m)) (i : Fin m) : Fin X.dimension :=
  (enumeration c K i).val

theorem normals_injective {m : ℕ} (K : ↥(faces c m)) : Function.Injective (normals c K) :=
  fun _ _ h => (enumeration c K).injective (Subtype.ext h)

theorem coordinateSet_normals {m : ℕ} (K : ↥(faces c m)) : coordinateSet (normals c K) = K.val := by
  ext j
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 h
    exact (enumeration c K i).property
  · intro h
    obtain ⟨i,hi⟩ := (enumeration c K).surjective ⟨j,h⟩
    exact Finset.mem_image.2 ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩

theorem normals_distinct {m : ℕ} : Function.Injective (fun K : ↥(faces c m) => coordinateSet (normals c K)) := by
  intro A B h
  change coordinateSet (normals c A) = coordinateSet (normals c B) at h
  rw [coordinateSet_normals, coordinateSet_normals] at h
  exact Subtype.ext h

private theorem top_filter {p : ℕ} (m : ℕ) (J : Fin p → Fin X.dimension) :
    (faces c (m+1)).filter (fun K => K ∈ allowed (tupleBranches c J) (m+1)) =
      allowed (tupleBranches c J) (m+1) \ allowed (tupleBranches c J) m := by
  ext K
  constructor
  · intro h
    obtain ⟨hf,hK⟩ := Finset.mem_filter.1 h
    have hcard : K.card = m+1 := (Finset.mem_filter.1 hf).2
    exact Finset.mem_sdiff.2 ⟨hK, fun h₀ => by have := (mem_allowed.1 h₀).2; omega⟩
  · intro h
    obtain ⟨hK, hlow⟩ := Finset.mem_sdiff.1 h
    obtain ⟨hsub,hcard⟩ := mem_allowed.1 hK
    have he : K.card = m+1 := by
      by_contra hne
      exact hlow (mem_allowed.2 ⟨hsub,by omega⟩)
    have hB : K ⊆ branches c := fun j hj =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _,(Finset.mem_filter.1 (hsub hj)).2⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hB,he⟩,hK⟩

/-- The terms of maximal weight in a coordinate expansion group into
analytic coefficients of the complementary degree, indexed by the
actual normal faces and their fixed ordered branch coordinates. -/
theorem from_series (q m : ℕ)
    (g : SortedIndex X.dimension (q+(m+1)) → Finset (Fin X.dimension) → Coordinates X → ℂ)
    {z₀ : Coordinates X}
    (hg : ∀ J K, K ∈ allowed (tupleBranches c J.val) (m+1) → AnalyticAt ℂ (g J K) z₀) :
    ∃ a : ↥(faces c (m+1)) → Coordinates X → Alt X q,
      (∀ K, AnalyticAt ℂ (a K) z₀) ∧
      ∀ z, LogarithmicNormalExpansion.sum (normals c (m := m+1)) a z =
        ∑ J : SortedIndex X.dimension (q+(m+1)),
          ∑ K ∈ allowed (tupleBranches c J.val) (m+1) \ allowed (tupleBranches c J.val) m,
            ((∏ i ∈ K, (z i)⁻¹) * g J K z) • determinant J.val := by
  classical
  let S := SortedIndex X.dimension (q+(m+1))
  let T := ↥(faces c (m+1))
  let term (J : S) (K : Finset (Fin X.dimension)) (z : Coordinates X) : Alt X (q+(m+1)) :=
    ((∏ i ∈ K, (z i)⁻¹) * g J K z) • determinant J.val
  have hc (K : T) (J : S) : ∃ b : Coordinates X → Alt X q, AnalyticAt ℂ b z₀ ∧
      ∀ z, append b (m+1) (normals c K) z =
        if K.val ∈ allowed (tupleBranches c J.val) (m+1) then term J K.val z else 0 := by
    by_cases hK : K.val ∈ allowed (tupleBranches c J.val) (m+1)
    · obtain ⟨b,hb,he⟩ := LogarithmicDeterminantAppend.from_coefficient_card c K.val
        (face_card c K) J.val J.property.injective (mem_allowed.1 hK).1
        (enumeration c K) (g J K.val) (hg J K.val hK)
      exact ⟨b,hb,fun z => by rw [if_pos hK]; exact he z⟩
    · refine ⟨fun _ => 0,analyticAt_const,fun z => ?_⟩
      rw [if_neg hK]
      simpa only [Finset.sum_empty] using
        LogarithmicNormalDifferential.append_sum (∅ : Finset Unit)
          (fun _ _ => (0 : Alt X q)) z (m+1) (normals c K)
  choose b hb he using hc
  let a (K : T) (z : Coordinates X) : Alt X q := ∑ J : S, b K J z
  refine ⟨a,fun K => Finset.analyticAt_fun_sum Finset.univ (fun J _ => hb K J),fun z => ?_⟩
  calc
    _ = ∑ K : T, ∑ J : S, if K.val ∈ allowed (tupleBranches c J.val) (m+1)
        then term J K.val z else 0 := by
      unfold LogarithmicNormalExpansion.sum
      apply Finset.sum_congr rfl
      intro K _
      change append (fun w => ∑ J : S, b K J w) (m+1) (normals c K) z = _
      rw [LogarithmicNormalDifferential.append_sum]
      exact Finset.sum_congr rfl (fun J _ => he K J z)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro J _
      let f (K : Finset (Fin X.dimension)) : Alt X (q+(m+1)) :=
        if K ∈ allowed (tupleBranches c J.val) (m+1) then term J K z else 0
      change (∑ K : T, f K.val) = _
      rw [Finset.sum_coe_sort (faces c (m+1)) f]
      unfold f
      rw [← Finset.sum_filter, top_filter]

#print axioms from_series
#print axioms normals_distinct

end CodexAIGC.LogarithmicTopWeightSplit
