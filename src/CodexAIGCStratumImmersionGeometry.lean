import CodexAIGCPetersSteenbrinkCh04Sec02Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace Filter
open scoped Topology
namespace CodexAIGC.StratumImmersionGeometry
open MixedHodge.PetersSteenbrink.Ch04

theorem closed {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    {I J : Finset (Fin D.count)} (hJI : J ⊆ I) :
    Topology.IsClosedEmbedding (stratumSubsetMap D hJI) := by
  let hset : intersectionSet D I ⊆ intersectionSet D J :=
    fun _ hx j hj => hx j (hJI hj)
  have hi : Topology.IsClosedEmbedding (Set.inclusion hset) :=
    Topology.IsClosedEmbedding.of_comp Topology.IsEmbedding.subtypeVal
      (intersectionSet_closed D I).isClosedEmbedding_subtypeVal
  exact ((intersectionModel D J).underlying.symm.isClosedEmbedding.comp hi).comp
    (intersectionModel D I).underlying.isClosedEmbedding

theorem factor_derivative {A B C : AnalyticManifold}
    (u : A.space ⟶ B.space) (g : B.space ⟶ C.space) (f : A.space ⟶ C.space)
    (hu : IsHolomorphicMap A B u) (hg : IsHolomorphicMap B C g)
    (hf : ∀ y, f y = g (u y)) (x : A.space) (e : Chart A) (j : Chart B) (k : Chart C)
    (he : x ∈ e.val.source) (hj : u x ∈ j.val.source) (hk : f x ∈ k.val.source) :
    fderiv ℂ (fun z => k.val (f (e.val.symm z))) (e.val x) =
      (fderiv ℂ (fun z => k.val (g (j.val.symm z))) (j.val (u x))).comp
        (fderiv ℂ (fun z => j.val (u (e.val.symm z))) (e.val x)) := by
  let φ : Coordinates A → Coordinates B := fun z => j.val (u (e.val.symm z))
  let ψ : Coordinates B → Coordinates C := fun z => k.val (g (j.val.symm z))
  have hze : e.val x ∈ e.val.target ∩ e.val.symm ⁻¹' u ⁻¹' j.val.source := by
    refine ⟨e.val.map_source he,?_⟩
    change u (e.val.symm (e.val x)) ∈ j.val.source
    rw [e.val.left_inv he]
    exact hj
  have hφ : AnalyticAt ℂ φ (e.val x) := hu e j _ hze
  have hφval : φ (e.val x) = j.val (u x) := by dsimp only [φ]; rw [e.val.left_inv he]
  have hψ : AnalyticAt ℂ ψ (φ (e.val x)) := by
    rw [hφval]
    apply hg j k
    refine ⟨j.val.map_source hj,?_⟩
    change g (j.val.symm (j.val (u x))) ∈ k.val.source
    rw [j.val.left_inv hj,← hf]
    exact hk
  have heq : (fun z => k.val (f (e.val.symm z))) =ᶠ[𝓝 (e.val x)] ψ ∘ φ := by
    have ho := e.val.isOpen_inter_preimage_symm (j.val.open_source.preimage u.hom.continuous)
    filter_upwards [ho.mem_nhds hze]
      with z hz
    dsimp only [Function.comp_apply,φ,ψ]
    rw [j.val.left_inv hz.2,hf]
  rw [heq.fderiv_eq,fderiv_comp (e.val x) hψ.differentiableAt hφ.differentiableAt]
  simp only [φ,ψ,e.val.left_inv he]

theorem immersion {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    {I J : Finset (Fin D.count)} (hJI : J ⊆ I) :
    IsHolomorphicImmersion (intersectionModel D I).analytic (intersectionModel D J).analytic
      (stratumSubsetMap D hJI) := by
  let A := intersectionModel D I
  let B := intersectionModel D J
  let u := stratumSubsetMap D hJI
  have hu := stratumSubsetMap_holomorphic D hJI
  refine ⟨hu,?_⟩
  intro x
  obtain ⟨e,k,he,hk,hinj⟩ := A.holomorphicImmersion.2 x
  obtain ⟨j,hj,hy⟩ := B.analytic.covers (u x)
  let j' : Chart B.analytic := ⟨j,hj⟩
  refine ⟨e,j',he,hy,?_⟩
  have hf : ∀ y, A.map y = B.map (u y) := by
    intro y
    change ((A.underlying y).val) =
      (B.underlying (B.underlying.symm _)).val
    rw [B.underlying.apply_symm_apply]
  have hd := factor_derivative u B.map A.map hu B.holomorphicImmersion.1 hf x e j' k he hy hk
  change Function.Injective (fderiv ℂ (fun z => k.val (A.map (e.val.symm z))) (e.val x)) at hinj
  rw [hd] at hinj
  intro a b hab
  exact hinj (congrArg (fderiv ℂ (fun z => k.val (B.map (j'.val.symm z))) (j'.val (u x))) hab)

end CodexAIGC.StratumImmersionGeometry
