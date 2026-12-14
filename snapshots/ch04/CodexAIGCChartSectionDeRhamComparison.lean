import CodexAIGCChartSectionDeRhamComplex
import CodexAIGCAdaptedChartPositiveComparison
import CodexAIGCAdaptedChartZeroComparison
import CodexAIGCSNCPuncturedChartNeighborhood

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Set
open scoped Manifold ContDiff ZeroObject

namespace CodexAIGC.ChartSectionDeRhamComparison

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms AnalyticRealAtlas

variable (X : AnalyticManifold)
local instance : ChartedSpace (Coordinates X) X.space := AnalyticRealAtlas.atlasChartedSpace X
local instance : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := AnalyticRealAtlas.atlasRealManifold X

open ChartSectionDeRhamComplex

private def omitSource (S : ShortComplex (ModuleCat ℂ)) : ShortComplex (ModuleCat ℂ) :=
  ShortComplex.mk (0 : (0 : ModuleCat ℂ) ⟶ S.X₂) S.g (by simp)

private def projection (S : ShortComplex (ModuleCat ℂ)) (h : S.f = 0) :
    S ⟶ omitSource S where
  τ₁ := 0
  τ₂ := 𝟙 _
  τ₃ := 𝟙 _
  comm₁₂ := by change 0 ≫ 0 = S.f ≫ 𝟙 _; simp [h]
  comm₂₃ := by change 𝟙 _ ≫ S.g = S.g ≫ 𝟙 _; simp

private theorem projection_quasiIso (S : ShortComplex (ModuleCat ℂ)) (h : S.f = 0) :
    ShortComplex.QuasiIso (projection S h) := by
  letI : Epi (projection S h).τ₁ := (isZero_zero (ModuleCat ℂ)).epi _
  letI : IsIso (projection S h).τ₂ := by
    change IsIso (𝟙 S.X₂)
    infer_instance
  letI : Mono (projection S h).τ₃ := by
    change Mono (𝟙 S.X₃)
    infer_instance
  exact ShortComplex.quasiIso_of_epi_of_isIso_of_mono _

private theorem compare_quasiIsoAt_zero (V : Opens X.space)
    (h0 : ShortComplex.QuasiIso (AdaptedChartZeroComparison.compare X V)) :
    QuasiIsoAt (compare X V) 0 := by
  rw [CochainComplex.quasiIsoAt₀_iff]
  let S := (holomorphic X V).sc' 0 0 1
  let T := (smooth X V).sc' 0 0 1
  let u : S ⟶ T := (shortComplexFunctor' _ (.up ℕ) 0 0 1).map (compare X V)
  let a := projection S ((holomorphic X V).shape 0 0 (by decide))
  let b := projection T ((smooth X V).shape 0 0 (by decide))
  let v : omitSource S ⟶ omitSource T := AdaptedChartZeroComparison.compare X V
  letI : ShortComplex.QuasiIso a := projection_quasiIso _ _
  letI : ShortComplex.QuasiIso b := projection_quasiIso _ _
  letI : ShortComplex.QuasiIso v := h0
  have h : u ≫ b = a ≫ v := by
    apply ShortComplex.hom_ext
    · change u.τ₁ ≫ 0 = 0 ≫ v.τ₁
      simp
    · change u.τ₂ ≫ 𝟙 _ = 𝟙 _ ≫ v.τ₂
      simp only [Category.comp_id,Category.id_comp]
      rfl
    · change u.τ₃ ≫ 𝟙 _ = 𝟙 _ ≫ v.τ₃
      simp only [Category.comp_id,Category.id_comp]
      rfl
  letI : ShortComplex.QuasiIso (u ≫ b) := by rw [h]; infer_instance
  exact ShortComplex.quasiIso_of_comp_right u b

variable {X}

private theorem compare_quasiIso_of_degrees (V : Opens X.space)
    (h0 : ShortComplex.QuasiIso (AdaptedChartZeroComparison.compare X V))
    (hpos : ∀ p, ShortComplex.QuasiIso (AdaptedChartPositiveComparison.compare X V p)) :
    QuasiIso (compare X V) := by
  constructor
  intro p
  cases p with
  | zero => exact compare_quasiIsoAt_zero X V h0
  | succ p =>
    apply (quasiIsoAt_iff' (compare X V) p (p+1) (p+2) (by simp) (by simp)).2
    let S := (holomorphic X V).sc' p (p+1) (p+2)
    let T := (smooth X V).sc' p (p+1) (p+2)
    let a : S ≅ AdaptedChartPositiveComparison.holomorphic X V p :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by
          change 𝟙 _ ≫ (AdaptedChartPositiveComparison.holomorphic X V p).f =
            (holomorphic X V).d p (p+1) ≫ 𝟙 _
          simp only [Category.id_comp,Category.comp_id,holomorphic,CochainComplex.of_d])
        (by
          change 𝟙 _ ≫ (AdaptedChartPositiveComparison.holomorphic X V p).g =
            (holomorphic X V).d (p+1) (p+2) ≫ 𝟙 _
          simp only [Category.id_comp,Category.comp_id]
          exact (CochainComplex.of_d
            (fun q : ℕ => ModuleCat.of ℂ (HolomorphicForm X V q))
            (fun q => ModuleCat.ofHom (formDerivative X V q)) (p+1)).symm)
    let b : T ≅ AdaptedChartPositiveComparison.smooth X V p :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by
          change 𝟙 _ ≫ (AdaptedChartPositiveComparison.smooth X V p).f =
            (smooth X V).d p (p+1) ≫ 𝟙 _
          simp only [Category.id_comp,Category.comp_id,smooth,CochainComplex.of_d])
        (by
          change 𝟙 _ ≫ (AdaptedChartPositiveComparison.smooth X V p).g =
            (smooth X V).d (p+1) (p+2) ≫ 𝟙 _
          simp only [Category.id_comp,Category.comp_id]
          exact (CochainComplex.of_d
            (fun q : ℕ => ModuleCat.of ℂ (SmoothComplexForm (M := V) (𝓘(ℝ,Coordinates X)) q))
            (fun q => ModuleCat.ofHom (complexExteriorDerivativeLinear (M := V) (𝓘(ℝ,Coordinates X)) q))
            (p+1)).symm)
    let u : S ⟶ T := (shortComplexFunctor' _ (.up ℕ) p (p+1) (p+2)).map (compare X V)
    let v := AdaptedChartPositiveComparison.compare X V p
    have h : u ≫ b.hom = a.hom ≫ v := by
      apply ShortComplex.hom_ext
      · change u.τ₁ ≫ 𝟙 _ = 𝟙 _ ≫ v.τ₁
        simp only [Category.comp_id,Category.id_comp] <;> rfl
      · change u.τ₂ ≫ 𝟙 _ = 𝟙 _ ≫ v.τ₂
        simp only [Category.comp_id,Category.id_comp] <;> rfl
      · change u.τ₃ ≫ 𝟙 _ = 𝟙 _ ≫ v.τ₃
        simp only [Category.comp_id,Category.id_comp] <;> rfl
    letI : ShortComplex.QuasiIso v := hpos p
    letI : ShortComplex.QuasiIso (u ≫ b.hom) := by rw [h]; infer_instance
    exact ShortComplex.quasiIso_of_comp_right u b.hom

/-- The original holomorphic realization is a quasi-isomorphism on each
adapted punctured polydisk. -/
theorem quasiIso {D : SimpleNormalCrossingDivisor X} {x : X.space}
    (c : AdaptedChart D.component x) {V : Opens X.space}
    (hV : (V : Set X.space) ⊆ c.chart.val.source)
    {r : ℝ} (hr : 0 < r)
    (g : V ≃ₜ ↥(PuncturedProductLocalComparison.domain
      (SNCPuncturedChartNeighborhood.activeCoordinates D c) (c.chart.val x) r))
    (hg : ∀ y : V, (g y).val = c.chart.val y.val) :
    QuasiIso (compare X V) := by
  let K := SNCPuncturedChartNeighborhood.activeCoordinates D c
  let z := c.chart.val x
  let U : Opens (Coordinates X) := ⟨PuncturedProductLocalComparison.domain K z r,
    PuncturedProductLocalComparison.isOpen_domain K z r⟩
  have hc : ∀ i ∈ K, z i = 0 := fun _ hi => SNCPuncturedChartNeighborhood.center_zero D c hi
  let e : V ≃ₜ U := g
  apply compare_quasiIso_of_degrees
  · exact AdaptedChartZeroComparison.quasiIso c.chart hV e hg
      (PuncturedProductLocalComparison.preconnected K z hc hr)
  · intro p
    apply AdaptedChartPositiveComparison.quasiIso c.chart hV e hg p
    · exact PuncturedProductLocalComparison.holomorphic_of_smooth K z hc hr
    · exact PuncturedProductLocalComparison.exists_holomorphic K z hc hr

#print axioms quasiIso

end CodexAIGC.ChartSectionDeRhamComparison
