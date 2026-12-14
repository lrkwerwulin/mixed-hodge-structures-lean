import CodexAIGCPetersSteenbrinkCh02AlgebraicDeRham
import CodexAIGCPetersSteenbrinkCh02DeRhamBetti
import CodexAIGCNativeFlatHypercohomologyRestriction

/-! The comparison of algebraic and analytic de Rham complexes in 2.36.
The map is determined on the generators of the actual Kähler differentials. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open Ch04 NativeModuleSheaves NativeSheafCoefficients
attribute [local instance] Classical.propDecidable

variable {k : Type} [Field k] {S : Scheme.{0}}
variable (s : S ⟶ Spec (CommRingCat.of k)) (σ : k →+* ℂ)

/-- An analytification of the specified base change (S\times_k\mathbb C).
The scheme isomorphism respects the structure morphism to Spec C. -/
structure EmbeddedAnalytification where
  variety : SmoothVariety
  baseChange : variety.scheme ≅ pullback s (Scheme.Spec.map (CommRingCat.ofHom σ).op)
  over : baseChange.hom ≫ pullback.snd s (Scheme.Spec.map (CommRingCat.ofHom σ).op) = variety.toBase

namespace EmbeddedAnalytification

variable {s σ} (A : EmbeddedAnalytification s σ)

abbrev X := A.variety.analytic

def originalPoint (x : A.X.space) : complexBase ⟶ S :=
  (A.variety.points x).val ≫ A.baseChange.hom ≫ pullback.fst _ _

private def basePoint : complexBase := ⟨⊥, Ideal.isPrime_bot⟩

theorem zariskiPoint_continuous :
    Continuous (fun x : A.X.space => A.originalPoint x basePoint) := by
  sorry

/-- The analytic-to-Zariski map takes each actual complex point to its
image on the underlying scheme. -/
def zariskiMap : A.X.space ⟶ (S : TopCat) :=
  TopCat.ofHom ⟨_, A.zariskiPoint_continuous⟩

private theorem point_preimage_open_top (U : S.Opens)
    (x : (Opens.map A.zariskiMap).obj U) : (⊤ : complexBase.Opens) ≤ (A.originalPoint x.val) ⁻¹ᵁ U := by
  sorry

/-- Value of an algebraic section at the actual complex point. -/
def sectionValue (U : S.Opens) (a : S.presheaf.obj (op U))
    (x : (Opens.map A.zariskiMap).obj U) : ℂ :=
  (((A.originalPoint x.val).appLE U ⊤ (A.point_preimage_open_top U x)) ≫
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom a

private def sectionInCoordinates (U : S.Opens) (a : S.presheaf.obj (op U)) (e : Chart A.X)
    (z : Coordinates A.X) : ℂ :=
  if h : e.val.symm z ∈ (Opens.map A.zariskiMap).obj U then
    A.sectionValue U a ⟨e.val.symm z, h⟩ else 0

/-- The analytic form attached to (a_0\,da_1\wedge\cdots\wedge da_p)
is fixed by this alternating formula in every holomorphic chart. -/
theorem exists_analyticFormGenerator (U : S.Opens) (p : ℕ)
    (a₀ : S.presheaf.obj (op U)) (a : Fin p → S.presheaf.obj (op U)) :
    ∃! b : HolomorphicForm A.X ((Opens.map A.zariskiMap).obj U) p,
      ∀ (e : Chart A.X) z, z ∈ chartDomain A.X ((Opens.map A.zariskiMap).obj U) e →
        ∀ v : Fin p → Coordinates A.X,
          b.val e z v = A.sectionInCoordinates U a₀ e z *
            ∑ τ : Equiv.Perm (Fin p), (Equiv.Perm.sign τ : ℤ) *
              ∏ i : Fin p, fderiv ℂ (A.sectionInCoordinates U (a i) e) z (v (τ i)) := by
  sorry

def analyticFormGenerator (U : S.Opens) (p : ℕ)
    (a₀ : S.presheaf.obj (op U)) (a : Fin p → S.presheaf.obj (op U)) :=
  Classical.choose (A.exists_analyticFormGenerator U p a₀ a)

def analyticDirectImageNat :
    CochainComplex (ModuleSheaf k (S : TopCat)) ℕ := by
  let T := TopCat.Sheaf.pushforward (ModuleCat k) A.zariskiMap
  letI : T.IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat k) A.zariskiMap).isRightAdjoint
  exact (((restrict A.X.space σ) ⋙ T).mapHomologicalComplex (.up ℕ)).obj (holomorphicDeRhamNat A.X)

/-- The normalization uses the two actual sheafification units and
evaluation of regular functions at the complex points. -/
def IsAlgebraicAnalyticMap (g : schemeDeRhamNat k s ⟶ A.analyticDirectImageNat) : Prop :=
  ∀ (U : S.Opens) (p : ℕ) (a₀ : S.presheaf.obj (op U))
    (a : Fin p → S.presheaf.obj (op U)),
    letI := sectionAlgebra k s U
    let algUnit := (sheafificationAdjunction (Opens.grothendieckTopology (S : TopCat))
      (ModuleCat k)).unit.app (algebraicFormPresheaf k s p)
    let anUnit := (sheafificationAdjunction (Opens.grothendieckTopology A.X.space)
      (ModuleCat ℂ)).unit.app (holomorphicFormPresheaf A.X p)
    ((g.f p).hom.app (op U)).hom
        ((algUnit.app (op U)).hom (algebraicFormGenerator k (S.presheaf.obj (op U)) p a₀ a)) =
      (anUnit.app (op ((Opens.map A.zariskiMap).obj U))).hom (A.analyticFormGenerator U p a₀ a)

theorem exists_algebraicAnalyticMap :
    ∃! g : schemeDeRhamNat k s ⟶ A.analyticDirectImageNat, A.IsAlgebraicAnalyticMap g := by
  sorry

def algebraicAnalyticMap : schemeDeRhamNat k s ⟶ A.analyticDirectImageNat :=
  Classical.choose A.exists_algebraicAnalyticMap

end EmbeddedAnalytification
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
