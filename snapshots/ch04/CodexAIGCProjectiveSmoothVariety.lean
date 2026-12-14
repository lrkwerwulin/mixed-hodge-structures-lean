import CodexAIGCProjectiveAnalyticSpace
import CodexAIGCProjectivePointEquivalence

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Set Topology TopologicalSpace
open scoped CodexAIGC.ProjectiveLineCoordinates

namespace CodexAIGC.ProjectiveSmoothVariety

open MixedHodge.PetersSteenbrink.Ch04
open ProjectiveLineCoordinates
open ProjectiveSchemeGeometry (structureMap structureMap_smooth structureMap_isProper)
open ProjectiveSchemePoints (polynomialProj affineι affineι_over evaluate evaluate_C evaluate_X
  pointEquiv pointEquiv_on_affine)

attribute [local instance] Classical.propDecidable

abbrev P (n : ℕ) := MvPolynomial (Fin n) ℂ
abbrev Q (n : ℕ) := P n ⧸ (⊥ : Ideal (P n))

variable {n : ℕ}

def quotientEquiv (n : ℕ) : Q n ≃ₐ[ℂ] P n := AlgEquiv.quotientBot ℂ (P n)

def domain (i : Fin (n+1)) : Opens (ProjectiveAnalyticSpace.manifold n).space :=
  ⟨chartSource i, isOpen_chartSource i⟩

def evaluateQuotient (z : Fin n → ℂ) : Q n →ₐ[ℂ] ℂ :=
  (MvPolynomial.aeval z).comp (quotientEquiv n).toAlgHom

def evaluation (i : Fin (n+1)) (x : domain i) : Q n →ₐ[ℂ] ℂ :=
  evaluateQuotient (coordinates i x)

theorem aeval_toRingHom (z : Fin n → ℂ) : (MvPolynomial.aeval z).toRingHom = evaluate z := by
  exact MvPolynomial.ringHom_ext (fun r => by simp) (fun j => by simp)

theorem evaluation_value (i : Fin (n+1)) (x : domain i) (p : Q n) :
    evaluation i x p = evaluate (coordinates i x) (quotientEquiv n p) :=
  DFunLike.congr_fun (aeval_toRingHom (coordinates i x)) (quotientEquiv n p)

private theorem evaluation_bijective (i : Fin (n+1)) : Function.Bijective (evaluation i) := by
  constructor
  · intro x y h
    apply (ProjectiveLineCoordinates.chart i).injective
    funext j
    change coordinates i x j = coordinates i y j
    have he := DFunLike.congr_fun h ((quotientEquiv n).symm (MvPolynomial.X j))
    simpa only [evaluation_value, AlgEquiv.apply_symm_apply, evaluate_X] using he
  · intro f
    let z : Fin n → ℂ := fun j => f ((quotientEquiv n).symm (MvPolynomial.X j))
    have hf : MvPolynomial.aeval z = f.comp (quotientEquiv n).symm.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro j
      simp [z]
    refine ⟨line i z, ?_⟩
    change (MvPolynomial.aeval (coordinates i (line i z))).comp (quotientEquiv n).toAlgHom = f
    rw [coordinates_line, hf]
    apply AlgHom.ext
    intro p
    simp

private theorem analytic_evaluate {m : ℕ} {f : (Fin m → ℂ) → Fin n → ℂ} {U : Set (Fin m → ℂ)}
    (hf : AnalyticOnNhd ℂ f U) (p : P n) : AnalyticOnNhd ℂ (fun z => evaluate (f z) p) U := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [evaluate_C] using
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : Fin m → ℂ => r) U)
  | add p q hp hq =>
      convert hp.add hq using 1
      funext z
      exact map_add (evaluate (f z)) p q
  | mul_X p j hp => simpa only [map_mul, evaluate_X] using hp.mul (analyticOnNhd_pi_iff.1 hf j)

private theorem evaluation_embedding (i : Fin (n+1)) :
    IsEmbedding (fun x : domain i => fun p : Q n => evaluation i x p) := by
  let F := fun x : domain i => fun p : Q n => evaluation i x p
  let G := fun a : Q n → ℂ => fun j : Fin n => a ((quotientEquiv n).symm (MvPolynomial.X j))
  have hF : Continuous F := by
    apply continuous_pi
    intro p
    have h : Continuous (fun z : Fin n → ℂ => evaluate z (quotientEquiv n p)) :=
      continuousOn_univ.1 (analytic_evaluate (f := id) analyticOnNhd_id (quotientEquiv n p)).continuousOn
    simp only [F, evaluation_value]
    change Continuous (fun x : Domain (K := ℂ) i => evaluate (coordinates i x) (quotientEquiv n p))
    exact h.comp (continuous_coordinates i)
  have hG : Continuous G := continuous_pi fun j => continuous_apply ((quotientEquiv n).symm (MvPolynomial.X j))
  have H : G ∘ F = coordinates i := by
    funext x j
    simp only [G, F, Function.comp_apply, evaluation_value, AlgEquiv.apply_symm_apply, evaluate_X]
  have he : IsEmbedding (G ∘ F) := by
    rw [H]
    exact (homeomorph (K := ℂ) i).isEmbedding
  exact IsEmbedding.of_comp hF hG he

def quotientSpecIso (n : ℕ) : Spec (.of (P n)) ≅ Spec (.of (Q n)) :=
  Scheme.Spec.mapIso (quotientEquiv n).toRingEquiv.toCommRingCatIso.op

def inclusion (i : Fin (n+1)) : Spec (.of (Q n)) ⟶ polynomialProj n :=
  (quotientSpecIso n).inv ≫ affineι i

private theorem inclusion_over (i : Fin (n+1)) : inclusion i ≫ structureMap ℂ n =
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (Q n))) := by
  rw [inclusion, Category.assoc, affineι_over]
  change Spec.map (CommRingCat.ofHom (quotientEquiv n).symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* P n)) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg Spec.map
  apply congrArg CommRingCat.ofHom
  apply RingHom.ext
  intro r
  exact (quotientEquiv n).symm.commutes r

private theorem inclusion_point (i : Fin (n+1)) (x : domain i) :
    (pointEquiv n x.val).val = Spec.map (CommRingCat.ofHom (evaluation i x).toRingHom) ≫ inclusion i := by
  rw [pointEquiv_on_affine i x, inclusion, ← Category.assoc]
  change _ = (Spec.map (CommRingCat.ofHom (evaluation i x).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (quotientEquiv n).symm.toRingHom)) ≫ affineι i
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f => Spec.map (CommRingCat.ofHom f) ≫ affineι i)
  apply RingHom.ext
  intro p
  change evaluate (coordinates i x) p = evaluation i x ((quotientEquiv n).symm p)
  rw [evaluation_value, AlgEquiv.apply_symm_apply]

private theorem regular_analytic (i : Fin (n+1)) (r : Q n) (e : Chart (ProjectiveAnalyticSpace.manifold n)) :
    AnalyticOnNhd ℂ (fun z => if h : e.val.symm z ∈ domain i
      then evaluation i ⟨e.val.symm z, h⟩ r else 0)
      (chartDomain (ProjectiveAnalyticSpace.manifold n) (domain i) e) := by
  classical
  let g := ProjectiveAnalyticSpace.chart i
  let U := chartDomain (ProjectiveAnalyticSpace.manifold n) (domain i) e
  have hsource : g.val.source = (domain i : Set _) := ProjectiveAnalyticSpace.chart_source i
  have hU : U = e.val.target ∩ e.val.symm ⁻¹' g.val.source := by
    unfold U chartDomain
    rw [(domain i).isOpen.interior_eq, hsource]
  have hOpen : IsOpen U := hU.symm ▸ e.val.isOpen_inter_preimage_symm g.val.open_source
  have ha : AnalyticOnNhd ℂ (fun z => g.val (e.val.symm z)) U := by
    rw [hU]
    exact (ProjectiveAnalyticSpace.manifold n).analytic_transition e.val e.property g.val g.property
  intro z hz
  apply (analytic_evaluate ha (quotientEquiv n r) z hz).congr
  filter_upwards [hOpen.mem_nhds hz] with w hw
  have hw' : w ∈ e.val.target ∩ e.val.symm ⁻¹' g.val.source := hU ▸ hw
  have hx : e.val.symm w ∈ domain i := by
    have h := hw'.2
    change e.val.symm w ∈ g.val.source at h
    rwa [hsource] at h
  rw [dif_pos hx, evaluation_value]
  change evaluate (ProjectiveAnalyticSpace.rawChart i (e.val.symm w)) (quotientEquiv n r) = _
  rw [ProjectiveAnalyticSpace.rawChart_apply i _ hx]

def affineChart (i : Fin (n+1)) : AffineAnalyticChart (structureMap ℂ n)
    (ProjectiveAnalyticSpace.manifold n) (pointEquiv n) where
  ambient := n
  relations := ⊥
  embedding := inclusion i
  openImmersion := by unfold inclusion; infer_instance
  over := inclusion_over i
  domain := domain i
  evaluation := evaluation i
  evaluation_bijective := evaluation_bijective i
  euclideanTopology := evaluation_embedding i
  point_compatibility := inclusion_point i
  holomorphic_regular := regular_analytic i

/-- The chapter's smooth variety on the polynomial `Proj` over ℂ, with
the affine comparison on its complex points and coordinate atlas. -/
def variety (n : ℕ) : SmoothVariety := by
  classical
  haveI : Smooth (structureMap ℂ n) := structureMap_smooth ℂ n
  haveI : IsProper (structureMap ℂ n) := structureMap_isProper ℂ n
  exact {
    scheme := polynomialProj n
    toBase := structureMap ℂ n
    smooth := inferInstance
    finiteType := inferInstance
    separated := inferInstance
    analytic := ProjectiveAnalyticSpace.manifold n
    points := pointEquiv n
    affineCover := Finset.univ.image affineChart
    affine_covers := by
      intro L
      obtain ⟨i, hi⟩ := chartSource_covers L
      exact ⟨affineChart i, Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩, hi⟩ }

end CodexAIGC.ProjectiveSmoothVariety
