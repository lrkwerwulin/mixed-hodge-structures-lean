import CodexAIGCPetersSteenbrinkCh04LefschetzGeometry
import CodexAIGCPetersSteenbrinkCh04Sec05FixedPart
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

/-- The original geometric fiber meets the incidence correspondence at the original
parameter point. Its image in the original variety has the pencil's linear equation. -/
theorem pencilFiber_hyperplane_locus (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) (x : P.original.variety.analytic.space) :
    (∃ y, (F.inclusion.compose P.blowdown).analyticMap y = x) ↔
      ((standardProjectiveModel P.embedding.dimension).lines
        (P.embedding.map.analyticMap x)).val ≤ LinearMap.ker (pencilFiberEquation P s.val) := by
  have hker : LinearMap.ker (parameterAnnihilator s.val) =
      ((standardProjectiveModel 1).lines s.val).val :=
    (Classical.choose_spec (exists_parameterAnnihilator s.val)).2
  calc
    _ ↔ ∃ z, P.blowdown.analyticMap z = x ∧ P.map.analyticMap z = s.val := by
      constructor
      · rintro ⟨y, hy⟩
        change P.blowdown.analyticMap (F.inclusion.analyticMap y) = x at hy
        rw [F.inclusion_analytic] at hy
        exact ⟨(F.analyticEquiv y).val, hy, (F.analyticEquiv y).property⟩
      · rintro ⟨z, hz, hs⟩
        let t : topologicalFiber P.map.analyticMap s.val := ⟨z, hs⟩
        refine ⟨F.analyticEquiv.symm t, ?_⟩
        change P.blowdown.analyticMap (F.inclusion.analyticMap (F.analyticEquiv.symm t)) = x
        rw [F.inclusion_analytic, F.analyticEquiv.apply_symm_apply]
        exact hz
    _ ↔ _ := (P.incidenceLocus x s.val).trans (by
      rw [← hker, Submodule.map_le_iff_le_comap]
      rfl)

/-- The first projection of the original projective incidence correspondence is a
closed immersion when restricted to the actual fiber over a parameter point. -/
theorem pencilFiber_blowdown_closed (P : LefschetzPencil) (s : P.regularOpen)
    (F : SmoothProjectiveFiber P.map s.val) :
    IsClosedImmersion (F.inclusion.compose P.blowdown).algebraic := by
  let k := F.inclusion.algebraic
  let b := P.blowdown.algebraic
  let j := P.incidenceEmbedding
  let p := ((standardProjectiveVariety 1).points s.val).val
  let p₀ := P.original.variety.toBase
  let p₁ := (standardProjectiveVariety 1).toBase
  letI : IsClosedImmersion k := smoothProjectiveFiber_inclusion_closed F
  letI : IsClosedImmersion j := P.incidenceClosed
  letI : IsSeparated p₀ := P.original.variety.separated
  have hOver : (k ≫ b) ≫ p₀ = F.fiber.variety.toBase :=
    (F.inclusion.compose P.blowdown).over
  have hFiber : k ≫ P.map.algebraic = F.fiber.variety.toBase ≫ p := by
    change F.inclusion.algebraic ≫ P.map.algebraic = F.fiber.variety.toBase ≫ p
    rw [F.inclusion_algebraic, Category.assoc, pullback.condition, ← Category.assoc, F.over]
  have hSecond : (k ≫ j) ≫ pullback.snd p₀ p₁ = F.fiber.variety.toBase ≫ p := by
    rw [Category.assoc, show j ≫ pullback.snd p₀ p₁ = P.map.algebraic from P.incidenceSecond,
      hFiber]
  have hm : Mono (k ≫ b) := by
    constructor
    intro Z a c h
    apply (cancel_mono k).mp
    apply (cancel_mono j).mp
    apply pullback.hom_ext
    · simpa only [Category.assoc, j, P.incidenceFirst, b] using h
    · have hbase : a ≫ F.fiber.variety.toBase = c ≫ F.fiber.variety.toBase := by
        simpa only [Category.assoc a (k ≫ b) p₀, Category.assoc c (k ≫ b) p₀, hOver]
          using congrArg (fun g ↦ g ≫ p₀) h
      calc
        ((a ≫ k) ≫ j) ≫ pullback.snd p₀ p₁ =
            a ≫ ((k ≫ j) ≫ pullback.snd p₀ p₁) := by simp only [Category.assoc]
        _ = c ≫ ((k ≫ j) ≫ pullback.snd p₀ p₁) := by
          rw [hSecond, ← Category.assoc, ← Category.assoc, hbase]
        _ = ((c ≫ k) ≫ j) ≫ pullback.snd p₀ p₁ := by simp only [Category.assoc]
  letI : IsProper ((k ≫ b) ≫ p₀) := by
    rw [hOver]
    exact projectiveVariety_proper F.fiber
  exact (IsClosedImmersion.iff_isProper_and_mono (k ≫ b)).mpr ⟨IsProper.of_comp (k ≫ b) p₀, hm⟩

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.pencilFiber_hyperplane_locus
#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch04.pencilFiber_blowdown_closed
