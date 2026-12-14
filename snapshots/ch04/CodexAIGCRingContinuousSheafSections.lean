import CodexAIGCRingSheafificationRepresentatives
import CodexAIGCRingContinuousOpenCochains
import CodexAIGCOpenCoverLocallyFiniteShrinking
import CodexAIGCRingFlasqueGodementAcyclic
import CodexAIGCNativeCycleGlobalSectionsAcyclic
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.EMetricSpace.Paracompact

/-! Actual representatives and flasqueness of arbitrary-CommRing continuous
cochain sheaf terms. Open representatives retain their real ParacompactSpace
and NormalSpace hypotheses; metrizable spaces supply these on every open. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Topology
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.RingContinuousSingular
open NativeSingularCochains
open NativeModuleSheaves
open ContinuousSingular
open SmoothSingular
section
variable (R : Type) [CommRing R]
variable {M : Type} [TopologicalSpace M]

lemma continuousSingularSheafificationUnit_sections_surjective
    (A : Opens M) [ParacompactSpace A] [NormalSpace A] (n : ℕ) :
    Function.Surjective
      ((toSheafify (Opens.grothendieckTopology (TopCat.of M))
        ((continuousCochainPresheafComplex R M).X n)).app (op A)) := by
  classical
  let F := (continuousCochainPresheafComplex R M).X n
  let G : TopCat.Presheaf (ModuleCat.{0} R) (TopCat.of M) := sheafify (Opens.grothendieckTopology (TopCat.of M)) F
  let η := toSheafify (Opens.grothendieckTopology (TopCat.of M)) F
  intro s
  have hl := fun x : A => RingSheafification.ringSheafificationSection_localRepresentative F A s
    (x : M) x.property
  choose U hUt hxU a ha using hl
  have hUcover : ∀ x : A, ∃ j, (x : M) ∈ U j := fun x => ⟨x, hxU x⟩
  obtain ⟨V, hVcover, hVfinite, hVU⟩ := relativeCover_shrink A U hUcover
  let t := continuousRelativeLabelledCochain R A U V hVcover n a
  refine ⟨t, ?_⟩
  apply TopCat.Presheaf.section_ext
    ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} R)).obj F)
  intro x hx
  let xA : A := ⟨x, hx⟩
  obtain ⟨O, hxO, L, hLf, hLabels⟩ :=
    locallyFinite_shrunk_labels (fun j => (openInside A (U j) : Set A))
      (fun j => (V j : Set A)) hVfinite hVU xA
  let T : Set A := {j | j ∈ L ∧ x ∈ U j}
  have hTf : T.Finite := hLf.subset fun j hj => hj.1
  letI : Fintype T := hTf.fintype
  have hSame : ∀ j : T,
      F.germ (U j.1) x j.2.2 (a j.1) = F.germ (U xA) x (hxU xA) (a xA) := by
    intro j
    exact RingSheafification.ringSheafification_representative_germs F A (U j.1) (U xA)
      (hUt j.1) (hUt xA) x j.2.2 (hxU xA) s (a j.1) (a xA) (ha j.1) (ha xA)
  obtain ⟨B, hxB, hBUx, hBU, he⟩ := RingSheafification.ringPresheaf_finite_germ_comparison F x
    (fun j : T => U j.1) (fun j => j.2.2) (U xA) (hxU xA)
    (fun j => a j.1) (a xA) hSame
  let W := openImage A O ⊓ B
  have hxW : x ∈ W := ⟨(openImage_mem A O xA).2 hxO, hxB⟩
  have hWA : W ≤ A := inf_le_left.trans (openImage_le A O)
  have hWB : W ≤ B := inf_le_right
  have hWU : ∀ j, j ∈ T → W ≤ U j :=
    fun j hj => hWB.trans (hBU ⟨j, hj⟩)
  let β := F.map (homOfLE (hWB.trans hBUx)).op (a xA)
  have hcmp : ∀ j (hj : j ∈ T),
      (((openContinuousCochainPullback R (Opens.inclusion (hWU j hj))
        (continuous_inclusion (hWU j hj))).f n).hom) (a j) = β := by
    intro j hj
    have hh := congrArg (fun z => F.map (homOfLE hWB).op z) (he ⟨j, hj⟩)
    change ((F.map (homOfLE (hBU ⟨j, hj⟩)).op ≫ F.map (homOfLE hWB).op).hom) (a j) =
      ((F.map (homOfLE hBUx).op ≫ F.map (homOfLE hWB).op).hom) (a xA) at hh
    rw [← F.map_comp, ← F.map_comp] at hh
    exact hh
  have htW : F.map (homOfLE hWA).op t = β := by
    exact continuousRelativeLabelledCochain_restriction R A U V hVcover n a W hWA
      (fun j => j ∈ T) hWU
      (fun y hy j hyj => hLabels y ((openImage_mem A O y).1 hy.1) j hyj)
      β hcmp
  have hunitW : G.map (homOfLE hWA).op (η.app (op A) t) =
      G.map (homOfLE hWA).op s := by
    have hn := congrArg (fun f => f.hom t)
      (η.naturality (homOfLE hWA).op)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
    have htTyped : (F.map (homOfLE hWA).op).hom t = β := htW
    rw [htTyped] at hn
    have hn' := congrArg (fun f => f.hom (a xA))
      (η.naturality (homOfLE (hWB.trans hBUx)).op)
    have hs' := congrArg (fun z => G.map (homOfLE (hWB.trans hBUx)).op z) (ha xA)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn hn'
    change (G.map (homOfLE (hWB.trans hBUx)).op).hom ((η.app (op (U xA))).hom (a xA)) =
      (G.map (homOfLE (hUt xA)).op ≫ G.map (homOfLE (hWB.trans hBUx)).op).hom s at hs'
    rw [← G.map_comp] at hs'
    have htop : (homOfLE (hUt xA)).op ≫ (homOfLE (hWB.trans hBUx)).op =
        (homOfLE hWA).op := Subsingleton.elim _ _
    rw [htop] at hs'
    exact hn.symm.trans (hn'.trans hs')
  have hg := congrArg (fun z => G.germ W x hxW z) hunitW
  change G.germ A x hx ((η.app (op A)) t) = G.germ A x hx s
  rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at hg
  exact hg

end

section
variable (R : Type) [CommRing R]
variable {M : Type} [TopologicalSpace M]

theorem continuousSingularSheafRestriction_surjective
    [∀ U : Opens M, ParacompactSpace U] [∀ U : Opens M, NormalSpace U]
    (U V : Opens M) (h : U ≤ V) (n : ℕ) :
    Function.Surjective
      (((continuousCochainSheafComplex R M).X n).obj.map (homOfLE h).op) := by
  classical
  let F := (continuousCochainPresheafComplex R M).X n
  let η := toSheafify (Opens.grothendieckTopology (TopCat.of M)) F
  intro s
  obtain ⟨c, hc⟩ := continuousSingularSheafificationUnit_sections_surjective R U n s
  obtain ⟨d, hd⟩ := continuousSingularRawRestriction_surjective R U V h n c
  refine ⟨η.app (op V) d, ?_⟩
  have hn := congrArg (fun f => f.hom d) (η.naturality (homOfLE h).op)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
  have hd' : (F.map (homOfLE h).op).hom d = c := hd
  exact hn.symm.trans (by rw [hd']; exact hc)

theorem continuousSingularSheaf_isFlasque
    [∀ U : Opens M, ParacompactSpace U] [∀ U : Opens M, NormalSpace U] (n : ℕ) :
    TopCat.Sheaf.IsFlasque ((continuousCochainSheafComplex R M).X n) := by
  constructor
  intro U V i
  apply (ModuleCat.epi_iff_surjective _).2
  exact continuousSingularSheafRestriction_surjective R V.unop U.unop i.unop.le n

theorem metrizableContinuousSingularSheaf_isFlasque [MetrizableSpace M] (n : ℕ) :
    TopCat.Sheaf.IsFlasque ((continuousCochainSheafComplex R M).X n) := by
  letI := TopologicalSpace.metrizableSpaceMetric M
  letI : ∀ U : Opens M, NormalSpace U := fun U => inferInstance
  letI : ∀ U : Opens M, ParacompactSpace U := fun U => by
    letI := TopologicalSpace.metrizableSpaceMetric U
    infer_instance
  exact continuousSingularSheaf_isFlasque R n

end

section
variable (R : Type) [CommRing R]
variable {M : Type} [TopologicalSpace M]

def nativeContinuousSingularSheafBoundedComplex :
    CochainComplex.Plus (ModuleSheaf R (TopCat.of M)) :=
  ⟨(continuousCochainSheafComplex R M).extend ComplexShape.embeddingUpNat,
    ⟨0, inferInstance⟩⟩

variable [MetrizableSpace M]

theorem continuousSingularSheafTerm_globalSectionsAcyclic (n : ℕ) :
    NativeGlobalSectionsAcyclic R (TopCat.of M)
      ((continuousCochainSheafComplex R M).X n) := by
  letI : TopCat.Sheaf.IsFlasque ((continuousCochainSheafComplex R M).X n) :=
    metrizableContinuousSingularSheaf_isFlasque R n
  exact RingFlasque.ringFlasqueSheaf_globalSectionsAcyclic R ((continuousCochainSheafComplex R M).X n)

theorem nativeContinuousSingularSheafTerm_globalSectionsAcyclic (i : ℤ) :
    NativeGlobalSectionsAcyclic R (TopCat.of M)
      ((nativeContinuousSingularSheafBoundedComplex R (M := M)).obj.X i) := by
  let K := continuousCochainSheafComplex R M
  by_cases hi : 0 ≤ i
  · have he : ComplexShape.embeddingUpNat.f (Int.toNat i) = i := by
      simpa using Int.toNat_of_nonneg hi
    apply nativeGlobalSectionsAcyclic_of_iso R (TopCat.of M)
      (K.extendXIso ComplexShape.embeddingUpNat he).symm
    exact continuousSingularSheafTerm_globalSectionsAcyclic R (Int.toNat i)
  · apply nativeGlobalSectionsAcyclic_of_isZero
    exact K.isZero_extend_X ComplexShape.embeddingUpNat i (by
      intro j hj
      change (j : ℤ) = i at hj
      omega)

end

end CodexAIGC.MixedHodge.RingContinuousSingular

#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousSingularSheafificationUnit_sections_surjective
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousSingularSheafRestriction_surjective
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousSingularSheaf_isFlasque
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.metrizableContinuousSingularSheaf_isFlasque
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousSingularSheafTerm_globalSectionsAcyclic
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.nativeContinuousSingularSheafTerm_globalSectionsAcyclic
