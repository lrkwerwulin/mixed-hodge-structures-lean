import CodexAIGCPetersSteenbrinkCh04GysinFoundations

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Manifold ContDiff
namespace CodexAIGC.SmoothDeRhamPullback
open MixedHodge MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms

theorem commute (X Y : AnalyticManifold) (f : X.space ⟶ Y.space)
    (hf : IsHolomorphicMap X Y f) (p : ℕ) (a : SmoothForms Y ⊤ p)
    : smoothD X ⊤ p (smoothPullback X Y f hf p a) =
      smoothPullback X Y f hf (p+1) (smoothD Y ⊤ p a) := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  letI := atlasChartedSpace Y
  letI := atlasRealManifold Y
  have h := complexExteriorDerivative_pullback (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates Y))
    (fun x : (⊤ : Opens X.space) => (⟨f x.val,by simp⟩ : (⊤ : Opens Y.space)))
    (show ContMDiff (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates Y)) ∞ _ from by
      apply (ContMDiff.subtypeVal_comp_iff (⊤ : Opens Y.space) _).1
      exact (HolomorphicMapSmooth.smooth X Y f hf).comp contMDiff_subtype_val) a
  change smoothD X ⊤ p (smoothPullback X Y f hf p a) = smoothPullback X Y f hf (p+1) (smoothD Y ⊤ p a) at h
  exact h

theorem closed (X Y : AnalyticManifold) (f : X.space ⟶ Y.space)
    (hf : IsHolomorphicMap X Y f) (p : ℕ) (a : SmoothForms Y ⊤ p)
    (ha : smoothD Y ⊤ p a = 0) : smoothD X ⊤ p (smoothPullback X Y f hf p a) = 0 :=
  (commute X Y f hf p a).trans ((congrArg (smoothPullback X Y f hf (p+1)) ha).trans (map_zero _))

def natMap (X Y : AnalyticManifold) (f : X.space ⟶ Y.space)
    (hf : IsHolomorphicMap X Y f) : smoothGlobalNat Y ⟶ smoothGlobalNat X :=
  CochainComplex.ofHom (fun p => ModuleCat.ofHom (smoothPullback X Y f hf p)) (by
    intro p
    apply ModuleCat.hom_ext
    have h : (smoothD X ⊤ p).comp (smoothPullback X Y f hf p) =
        (smoothPullback X Y f hf (p+1)).comp (smoothD Y ⊤ p) :=
      LinearMap.ext (commute X Y f hf p)
    simpa only [smoothGlobalNat,CochainComplex.of_d,ModuleCat.hom_comp,ModuleCat.hom_ofHom] using h)

def map (X Y : AnalyticManifold) (f : X.space ⟶ Y.space)
    (hf : IsHolomorphicMap X Y f) : smoothGlobal Y ⟶ smoothGlobal X :=
  HomologicalComplex.extendMap (natMap X Y f hf) ComplexShape.embeddingUpNat

theorem smoothCycle_surjective (X : AnalyticManifold) (p : ℕ) (z : SmoothCycles X p) :
    ∃ (a : SmoothForms X ⊤ p) (ha : smoothD X ⊤ p a = 0), smoothCycle p a ha = z := by
  let e₀ := (smoothGlobalNat X).extendXIso ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f p = (p : ℤ) from rfl)
  let e₁ := (smoothGlobalNat X).extendXIso ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f (p+1) = (p : ℤ)+1 by simp)
  let a : SmoothForms X ⊤ p := e₀.hom.hom z.val
  have hz : ((smoothGlobal X).d (p : ℤ) ((p : ℤ)+1)).hom z.val = 0 := z.property
  have hd := (smoothGlobalNat X).extend_d_eq ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f p = (p : ℤ) from rfl)
    (show ComplexShape.embeddingUpNat.f (p+1) = (p : ℤ)+1 by simp)
  have hv₀ := ConcreteCategory.congr_hom hd z.val
  change ((smoothGlobal X).d (p : ℤ) ((p : ℤ)+1)).hom z.val =
    e₁.inv.hom (((smoothGlobalNat X).d p (p+1)).hom a) at hv₀
  have hd₀ : ((smoothGlobalNat X).d p (p+1)).hom = smoothD X ⊤ p := by
    simp only [smoothGlobalNat,CochainComplex.of_d,ModuleCat.hom_ofHom]
  have hv : ((smoothGlobal X).d (p : ℤ) ((p : ℤ)+1)).hom z.val =
      e₁.inv.hom (smoothD X ⊤ p a) :=
    hv₀.trans (congrArg e₁.inv.hom (LinearMap.congr_fun hd₀ a))
  have ha : smoothD X ⊤ p a = 0 := by
    have he := ConcreteCategory.congr_hom e₁.inv_hom_id (smoothD X ⊤ p a)
    exact he.symm.trans ((congrArg e₁.hom.hom hv.symm).trans
      ((congrArg e₁.hom.hom hz).trans (map_zero _)))
  refine ⟨a,ha,?_⟩
  apply Subtype.ext
  exact ConcreteCategory.congr_hom e₀.hom_inv_id z.val

theorem deRhamClass_surjective (X : AnalyticManifold) (p : ℕ)
    (x : ordinaryCohomology ℂ X.space p) :
    ∃ (a : SmoothForms X ⊤ p) (ha : smoothD X ⊤ p a = 0), deRhamClass X p a ha = x := by
  obtain ⟨q,hq⟩ := (deRhamComparison X p).surjective x
  obtain ⟨z,hz⟩ := (CochainDirectSum.zeroWeighted (smoothGlobal X)).cohomologyProjection_surjective (p : ℤ) q
  obtain ⟨a,ha,haz⟩ := smoothCycle_surjective X p z
  refine ⟨a,ha,?_⟩
  change deRhamComparison X p (smoothCohomologyClass X p (smoothCycle p a ha)) = x
  rw [haz]
  exact (congrArg (deRhamComparison X p) hz).trans hq

theorem map_f (X Y : AnalyticManifold) (f : X.space ⟶ Y.space)
    (hf : IsHolomorphicMap X Y f) (p : ℕ) :
    (map X Y f hf).f p =
      ((smoothGlobalNat Y).extendXIso ComplexShape.embeddingUpNat rfl).hom ≫
        ModuleCat.ofHom (smoothPullback X Y f hf p) ≫
          ((smoothGlobalNat X).extendXIso ComplexShape.embeddingUpNat rfl).inv :=
  HomologicalComplex.extendMap_f (natMap X Y f hf) ComplexShape.embeddingUpNat rfl

theorem cycle_map (X Y : AnalyticManifold) (f : X.space ⟶ Y.space)
    (hf : IsHolomorphicMap X Y f) (p : ℕ) (a : SmoothForms Y ⊤ p)
    (ha : smoothD Y ⊤ p a = 0) :
    (CochainCohomologySubspaces.zeroMap (smoothGlobal Y) (smoothGlobal X) (map X Y f hf)).cochainCyclesLinear p
      (smoothCycle p a ha) =
        smoothCycle p (smoothPullback X Y f hf p a) (closed X Y f hf p a ha) := by
  let eY := (smoothGlobalNat Y).extendXIso ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f p = (p : ℤ) from rfl)
  let eX := (smoothGlobalNat X).extendXIso ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f p = (p : ℤ) from rfl)
  apply Subtype.ext
  change ((map X Y f hf).f p).hom (eY.inv.hom a) = eX.inv.hom (smoothPullback X Y f hf p a)
  have hv := ConcreteCategory.congr_hom (map_f X Y f hf p) (eY.inv.hom a)
  exact hv.trans (congrArg (fun b => eX.inv.hom (smoothPullback X Y f hf p b))
    (ConcreteCategory.congr_hom eY.inv_hom_id a))

def cohomologyMap (X Y : AnalyticManifold) (f : X.space ⟶ Y.space)
    (hf : IsHolomorphicMap X Y f) (p : ℕ) :
    ordinaryCohomology ℂ Y.space p →ₗ[ℂ] ordinaryCohomology ℂ X.space p :=
  (deRhamComparison X p).toLinearMap.comp
    ((HomologicalComplex.homologyMap (map X Y f hf) p).hom.comp
      (deRhamComparison Y p).symm.toLinearMap)

theorem class_formula (X Y : AnalyticManifold) (f : X.space ⟶ Y.space)
    (hf : IsHolomorphicMap X Y f) (p : ℕ) (a : SmoothForms Y ⊤ p)
    (ha : smoothD Y ⊤ p a = 0) :
    cohomologyMap X Y f hf p (deRhamClass Y p a ha) =
      deRhamClass X p (smoothPullback X Y f hf p a) (closed X Y f hf p a ha) := by
  let fw := CochainCohomologySubspaces.zeroMap (smoothGlobal Y) (smoothGlobal X) (map X Y f hf)
  have hp := LinearMap.congr_fun (fw.cohomologyLinear_projection (p : ℤ)) (smoothCycle p a ha)
  rw [fw.cohomologyLinear_eq_homologyMap (p : ℤ)] at hp
  change deRhamComparison X p
    ((HomologicalComplex.homologyMap (map X Y f hf) p).hom
      ((deRhamComparison Y p).symm
        (deRhamComparison Y p (smoothCohomologyClass Y p (smoothCycle p a ha))))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg (deRhamComparison X p)
    (hp.trans (congrArg (smoothCohomologyClass X p) (cycle_map X Y f hf p a ha)))

theorem exists_map (X Y : AnalyticManifold) (f : X.space ⟶ Y.space)
    (hf : IsHolomorphicMap X Y f) (p : ℕ) :
    ∃! L : ordinaryCohomology ℂ Y.space p →ₗ[ℂ] ordinaryCohomology ℂ X.space p,
      ∀ (a : SmoothForms Y ⊤ p) (ha : smoothD Y ⊤ p a = 0),
        L (deRhamClass Y p a ha) =
          deRhamClass X p (smoothPullback X Y f hf p a) (closed X Y f hf p a ha) := by
  refine ⟨cohomologyMap X Y f hf p,class_formula X Y f hf p,?_⟩
  intro v hv
  apply LinearMap.ext
  intro x
  obtain ⟨a,ha,rfl⟩ := deRhamClass_surjective Y p x
  exact (hv a ha).trans (class_formula X Y f hf p a ha).symm

end CodexAIGC.SmoothDeRhamPullback
