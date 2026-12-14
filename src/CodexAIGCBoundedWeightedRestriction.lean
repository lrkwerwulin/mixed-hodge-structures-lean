import CodexAIGCBoundedWeightedCochain
import CodexAIGCBoundedCoefficientComparisons

/-! Genuine restriction of weighted module dictionaries along a field map.
No comparison-preservation square is input. Prepared, not yet compiled. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S]

def restrict (f : K →+* S) (C : BoundedWeightedCochain S) : BoundedWeightedCochain K where
  weighted := {
    complex := ((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj C.weighted.complex
    weight i := {
      step a := {
        carrier := {x | x ∈ (C.weighted.weight i).step a}
        zero_mem' := ((C.weighted.weight i).step a).zero_mem
        add_mem' := fun hx hy => ((C.weighted.weight i).step a).add_mem hx hy
        smul_mem' := by
          intro k x hx
          change @SMul.smul S (C.weighted.complex.X i) inferInstance (f k) x ∈ (C.weighted.weight i).step a
          exact ((C.weighted.weight i).step a).smul_mem (f k) hx }
      monotone := by intro a b hab x hx; exact (C.weighted.weight i).monotone hab hx
      bounded := by
        obtain ⟨a,b,ha,hb⟩ := (C.weighted.weight i).bounded
        refine ⟨a,b,?_,?_⟩
        · ext x
          change x ∈ (C.weighted.weight i).step a ↔ x=0
          rw [ha]
          rfl
        · ext x
          change x ∈ (C.weighted.weight i).step b ↔ True
          rw [hb]
          rfl }
    weight_preserves := by
      intro i j a
      rintro x ⟨y,hy,rfl⟩
      exact C.weighted.weight_preserves i j a ⟨y,hy,rfl⟩ }
  boundedBelow := by
    obtain ⟨N,hN⟩ := C.boundedBelow
    letI := hN
    exact ⟨N,inferInstance⟩

def restrictFunctor (f : K →+* S) : BoundedWeightedCochain S ⥤ BoundedWeightedCochain K where
  obj C := restrict f C
  map g := {
    chainMap := ((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).map g.chainMap
    weight_preserves := by
      intro i a
      rintro x ⟨y,hy,rfl⟩
      exact g.weight_preserves i a ⟨y,hy,rfl⟩ }
  map_id C := by
    apply WeightedCochainComplex.Map.ext
    exact ((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).map_id _
  map_comp g h := by
    apply WeightedCochainComplex.Map.ext
    exact ((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).map_comp _ _

/-- Forgetting after the actual weighted restriction is the original
unfiltered restriction functor, not an assumed carrier comparison. -/
theorem restrict_forget_obj (f : K →+* S) (C : BoundedWeightedCochain S) :
    forget.obj (restrict f C) = (restrictBoundedCochain f).obj (forget.obj C) := rfl
end CodexAIGC.MixedHodge.BoundedWeightedCochain