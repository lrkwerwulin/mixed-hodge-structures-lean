import CodexAIGCSl2Representation
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Actual finite bases for primitive sl2 strings; no ambient splitting is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
variable {L V : Type*} [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup V] [Module ℝ V] [LieRingModule L V] [LieModule ℝ L V]
  [FiniteDimensional ℝ V]
namespace PrimitiveWeightVector
variable {h e f : L} {w : V} {μ : ℝ}

 def stringVector (m : ℕ) (i : Fin (m+1)) : V := ((raising f)^i.val) w

 omit [FiniteDimensional ℝ V] in
 theorem string_linearIndependent (P : PrimitiveWeightVector h e w μ)
    (t : IsSl2Triple h e f) (m : ℕ) (hm : μ=-(m:ℝ)) :
    LinearIndependent ℝ (stringVector (f := f) (w := w) m) := by
  apply (grading (V := V) h).eigenvectors_linearIndependent'
    (fun i : Fin (m+1) => μ+2*(i.val:ℝ))
  · intro i j hij
    apply Fin.ext
    have hv : (i.val:ℝ)=(j.val:ℝ) := by linarith
    exact_mod_cast hv
  · intro i
    exact ⟨Module.End.mem_eigenspace_iff.mpr (P.raising_weight t i.val),
      P.raising_ne_zero t hm (by omega)⟩

 def stringSpace (m : ℕ) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range (stringVector (f := f) (w := w) m))

 def stringBasis (P : PrimitiveWeightVector h e w μ)
    (t : IsSl2Triple h e f) (m : ℕ) (hm : μ=-(m:ℝ)) :
    Module.Basis (Fin (m+1)) ℝ (stringSpace (f := f) (w := w) m) :=
  Module.Basis.span (P.string_linearIndependent t m hm)

 omit [FiniteDimensional ℝ V] in
 @[simp] theorem stringBasis_apply_coe (P : PrimitiveWeightVector h e w μ)
    (t : IsSl2Triple h e f) (m : ℕ) (hm : μ=-(m:ℝ)) (i : Fin (m+1)) :
    (P.stringBasis t m hm i : V) = ((raising f)^i.val) w :=
  Module.Basis.coe_span_apply (P.string_linearIndependent t m hm) i

 omit [FiniteDimensional ℝ V] in
 theorem stringSpace_finrank (P : PrimitiveWeightVector h e w μ)
    (t : IsSl2Triple h e f) (m : ℕ) (hm : μ=-(m:ℝ)) :
    Module.finrank ℝ (stringSpace (f := f) (w := w) m)=m+1 := by
  simpa using Module.finrank_eq_card_basis (P.stringBasis t m hm)

 omit [FiniteDimensional ℝ V] in
 theorem stringVector_mem (m : ℕ) (i : Fin (m+1)) :
    stringVector (f := f) (w := w) m i ∈ stringSpace (f := f) (w := w) m :=
  Submodule.subset_span (Set.mem_range_self i)

 theorem raising_stringVector_mem (P : PrimitiveWeightVector h e w μ)
    (t : IsSl2Triple h e f) (m : ℕ) (hm : μ=-(m:ℝ)) (i : Fin (m+1)) :
    raising f (stringVector (f := f) (w := w) m i) ∈ stringSpace (f := f) (w := w) m := by
  by_cases hi : i.val<m
  · have heq : raising f (stringVector (f := f) (w := w) m i) =
        stringVector (f := f) (w := w) m ⟨i.val+1,by omega⟩ := by
      simp [stringVector,pow_succ',Module.End.mul_apply]
    rw [heq]
    exact stringVector_mem _ _
  · have hi' : i.val=m := by omega
    have heq : raising f (stringVector (f := f) (w := w) m i)=0 := by
      change raising f (((raising f)^i.val) w)=0
      rw [hi',← Module.End.mul_apply,← pow_succ']
      exact P.raising_top_succ_zero t hm
    rw [heq]
    exact Submodule.zero_mem _

 omit [FiniteDimensional ℝ V] in
 theorem lowering_stringVector_mem (P : PrimitiveWeightVector h e w μ)
    (t : IsSl2Triple h e f) (m : ℕ) (_hm : μ=-(m:ℝ)) (i : Fin (m+1)) :
    lowering e (stringVector (f := f) (w := w) m i) ∈ stringSpace (f := f) (w := w) m := by
  by_cases hi : i.val=0
  · simp [stringVector,hi,P.primitive]
  · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hi
    change lowering e (((raising f)^i.val) w) ∈ _
    rw [hj,P.lowering_raising_succ t]
    exact Submodule.smul_mem _ _ (stringVector_mem m ⟨j,by omega⟩)

 omit [FiniteDimensional ℝ V] in
 theorem grading_stringVector_mem (P : PrimitiveWeightVector h e w μ)
    (t : IsSl2Triple h e f) (m : ℕ) (i : Fin (m+1)) :
    grading h (stringVector (f := f) (w := w) m i) ∈ stringSpace (f := f) (w := w) m := by
  rw [stringVector,P.raising_weight t]
  exact Submodule.smul_mem _ _ (stringVector_mem m i)

 theorem raising_stringSpace_le (P : PrimitiveWeightVector h e w μ)
    (t : IsSl2Triple h e f) (m : ℕ) (hm : μ=-(m:ℝ)) :
    (stringSpace (f := f) (w := w) m).map (raising f) ≤ stringSpace (f := f) (w := w) m := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact P.raising_stringVector_mem t m hm i

 omit [FiniteDimensional ℝ V] in
 theorem lowering_stringSpace_le (P : PrimitiveWeightVector h e w μ)
    (t : IsSl2Triple h e f) (m : ℕ) (hm : μ=-(m:ℝ)) :
    (stringSpace (f := f) (w := w) m).map (lowering e) ≤ stringSpace (f := f) (w := w) m := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact P.lowering_stringVector_mem t m hm i

 omit [FiniteDimensional ℝ V] in
 theorem grading_stringSpace_le (P : PrimitiveWeightVector h e w μ)
    (t : IsSl2Triple h e f) (m : ℕ) :
    (stringSpace (f := f) (w := w) m).map (grading h) ≤ stringSpace (f := f) (w := w) m := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact P.grading_stringVector_mem t m i

end PrimitiveWeightVector
end CodexAIGC.MixedHodge.Sl2Lefschetz

