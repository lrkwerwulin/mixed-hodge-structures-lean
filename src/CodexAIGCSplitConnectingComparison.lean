import CodexAIGCMixedConeConnecting
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open CategoryTheory HomologicalComplex
namespace CodexAIGC.MixedHodge

/-- The differential of a lifted cycle lands in the injected left term. -/
theorem splitCycle_differential
    (S : ShortComplex (CochainComplex (ModuleCat.{u} ℚ) ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval _ _ n)).Splitting) (n : ℤ) :
    S.X₃.iCycles n ≫ (σ n).s ≫ S.X₂.d n (n+1) ≫ (σ (n+1)).r ≫ S.f.f (n+1) =
      S.X₃.iCycles n ≫ (σ n).s ≫ S.X₂.d n (n+1) := by
  have hr : (σ (n+1)).r ≫ S.f.f (n+1) = 𝟙 _ - S.g.f (n+1) ≫ (σ (n+1)).s :=
    (σ (n+1)).r_f
  have hs : (σ n).s ≫ S.g.f n = 𝟙 _ := (σ n).s_g
  have hz : S.X₃.iCycles n ≫ (σ n).s ≫ S.X₂.d n (n+1) ≫ S.g.f (n+1) = 0 := by
    rw [← S.g.comm]
    rw [← Category.assoc (σ n).s, hs]
    simp
  rw [hr]
  simp only [Preadditive.comp_sub,Category.comp_id]
  have hzs := congrArg (fun t => t ≫ (σ (n+1)).s) hz
  simp only [Category.assoc,Limits.zero_comp] at hzs
  rw [hzs]
  simp
/-- The genuine snake connection agrees with the split connecting chain map,
followed by mathlib's canonical cohomological shift comparison. -/
theorem splitConnecting_homology
    (S : ShortComplex (CochainComplex (ModuleCat.{u} ℚ) ℤ))
    (hS : S.ShortExact)
    (σ : ∀ n, (S.map (HomologicalComplex.eval _ _ n)).Splitting) (n : ℤ) :
    hS.δ n (n+1) rfl =
      HomologicalComplex.homologyMap (CochainComplex.homOfDegreewiseSplit S σ) n ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.up ℤ) 0).shiftIso
          1 n (n+1) (by omega)).hom.app S.X₁ := by
  have hl : S.X₃.liftCycles (S.X₃.iCycles n) (n+1) (by simp) (by simp) = 𝟙 _ := by
    apply (cancel_mono (S.X₃.iCycles n)).mp
    simp
  have hs : (σ n).s ≫ S.g.f n = 𝟙 (S.X₃.X n) := (σ n).s_g
  have hd := hS.δ_eq n (n+1) rfl (S.X₃.iCycles n) (by simp)
    (S.X₃.iCycles n ≫ (σ n).s) (by simp [Category.assoc,hs])
    (S.X₃.iCycles n ≫ (σ n).s ≫ S.X₂.d n (n+1) ≫ (σ (n+1)).r)
    (splitCycle_differential S σ n) (n+2) (by simp; omega)
  rw [hl,Category.id_comp] at hd
  rw [← cancel_epi (S.X₃.homologyπ n),hd]
  conv_rhs => rw [← Category.id_comp (S.X₃.homologyπ n),← hl]
  rw [Category.assoc,HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc,
    S.X₁.liftCycles_shift_homologyπ_assoc _ _ _ _ (n+1) (by omega) (n+2) (by simp; omega)]
  simp only [Category.assoc,Iso.inv_hom_id_app]
  congr 2
end CodexAIGC.MixedHodge

