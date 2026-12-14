import CodexAIGCPetersSteenbrinkCh02ProofLinear
import CodexAIGCGenericSpectralMaps

/-! Geometric proof obligations in 2.29, 2.43 and 2.46. The transfer
uses the actual cup product, Kähler class and trace. Spectral maps are
maps of the actual filtered Godement complexes. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.PetersSteenbrink.ProofStatements.Ch02.Geometry
open CategoryTheory CategoryTheory.Limits Ch04 NativeModuleSheaves NativeSheafCoefficients
open NativeSheafFilteredComplexData
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

def filtrationWeightedMap {C D : NativeFilteredCochain ℂ} (u : NativeFilteredCochain.Hom C D) :
    WeightedCochainComplex.Map C.toBifiltered.filtrationAsWeight D.toBifiltered.filtrationAsWeight where
  chainMap := u.chain
  weight_preserves i a := u.preserves i (-a)

def deRhamGodementBettiIso (X : AnalyticManifold) (n : ℤ) :
    ordinaryCohomology ℂ X.space n ≅ (filteredHolomorphicDeRham X).godementNative.complex.homology n :=
  complexBettiToDeRham X n ≪≫
    nativeGodementHypercohomologyComputedIso ℂ X.space (holomorphicDeRhamPlus X) n

def bettiDegreeCast (X : AnalyticManifold) {a b : ℕ} (h : a=b) :
    KahlerBetti X ℝ a →ₗ[ℝ] KahlerBetti X ℝ b :=
  (eqToHom (congrArg (KahlerBetti X ℝ) h)).hom

variable (X Y : AnalyticManifold) [CompactSpace X.space] [CompactSpace Y.space]

theorem p2_29_real_kahler_class (ω : KahlerForm X) :
    ∃ w : KahlerBetti X ℝ 2, kahlerCoefficientImage X ℝ 2 w = complexKahlerClass X ω := by sorry

/-- The degree-2n trace pairing with the actual fibre-volume factor
omega^(dim X-dim Y). Every degree transport is explicit. -/
def weightedTracePairing (f : X.space ⟶ Y.space) (w : KahlerBetti X ℝ 2)
    (hYX : Y.dimension ≤ X.dimension) (n : ℕ) (hn : n ≤ 2*Y.dimension)
    (a : KahlerBetti X ℝ n) (b : KahlerBetti Y ℝ (2*Y.dimension-n)) : ℝ :=
  let v := kahlerCup X ℝ n (2*Y.dimension-n) a ((bettiPullback ℝ f _).hom b)
  let v' := bettiDegreeCast X (show n+(2*Y.dimension-n)=2*Y.dimension by omega) v
  let v'' := lefschetzPower X ℝ w (2*Y.dimension) (X.dimension-Y.dimension) v'
  kahlerTrace X ℝ (bettiDegreeCast X
    (show 2*Y.dimension+2*(X.dimension-Y.dimension)=2*X.dimension by omega) v'')

theorem p2_29_trace_factor [ConnectedSpace Y.space] (ω : KahlerForm X)
    (w : KahlerBetti X ℝ 2) (hw : kahlerCoefficientImage X ℝ 2 w = complexKahlerClass X ω)
    (f : X.space ⟶ Y.space) (hs : Function.Surjective f) (hf : IsHolomorphicMap X Y f)
    (hYX : Y.dimension ≤ X.dimension) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (hn : n ≤ 2*Y.dimension)
        (a : KahlerBetti Y ℝ n) (b : KahlerBetti Y ℝ (2*Y.dimension-n)),
      weightedTracePairing X Y f w hYX n hn ((bettiPullback ℝ f n).hom a) b =
        c * kahlerTrace Y ℝ (bettiDegreeCast Y
          (show n+(2*Y.dimension-n)=2*Y.dimension by omega) (kahlerCup Y ℝ n _ a b)) := by sorry

/-- Poincaré duality determines the transfer by its pairing with all
complementary classes. It is not an arbitrarily chosen left inverse. -/
theorem p2_29_normalized_transfer (f : X.space ⟶ Y.space) (w : KahlerBetti X ℝ 2)
    (hYX : Y.dimension ≤ X.dimension) (n : ℕ) (hn : n ≤ 2*Y.dimension) :
    ∃! t : KahlerBetti X ℝ n →ₗ[ℝ] KahlerBetti Y ℝ n,
      ∀ a b, kahlerTrace Y ℝ (bettiDegreeCast Y
        (show n+(2*Y.dimension-n)=2*Y.dimension by omega) (kahlerCup Y ℝ n _ (t a) b)) =
          weightedTracePairing X Y f w hYX n hn a b := by sorry

/-- A filtered representative lifting the specified Betti pullback,
with injectivity already on E1. This is the analytic assertion needed
to replace the printed arbitrary-smooth-surjection argument. -/
theorem p2_29_filtered_pullback (ω : KahlerForm X)
    (f : X.space ⟶ Y.space) (hs : Function.Surjective f) (hf : IsHolomorphicMap X Y f) :
    ∃ u : NativeFilteredCochain.Hom (filteredHolomorphicDeRham Y).godementNative
        (filteredHolomorphicDeRham X).godementNative,
      (∀ p n : ℤ, Function.Injective ((filtrationWeightedMap u).spectralMap 1 (-p) n)) ∧
      ∀ n : ℤ, (HomologicalComplex.homologyMap u.chain n).hom.comp
          (deRhamGodementBettiIso Y n).hom.hom =
        (deRhamGodementBettiIso X n).hom.hom.comp (bettiPullback ℂ f n).hom := by sorry

theorem p2_43_resolution_compact (Z : VManifold) [CompactSpace Z.space]
    (A : AlmostKahlerVManifold Z) : CompactSpace A.resolution.space := by sorry

/-- The extension-of-reflexive-forms input cited as Steenbrink's
local calculation in the printed proof. -/
theorem p2_43_forms_comparison (Z : VManifold) (A : AlmostKahlerVManifold Z)
    (S : VRegularLocus Z) :
    let f : A.resolution.space ⟶ Z.space := TopCat.ofHom A.modification.map
    let F := TopCat.Sheaf.pushforward (ModuleCat ℂ) f
    letI : F.IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℂ) f).isRightAdjoint
    Nonempty (S.reflexiveDeRham ≅ (F.mapHomologicalComplex (.up ℕ)).obj
      (holomorphicDeRhamNat A.resolution)) := by sorry

theorem p2_43_filtered_pullback (Z : VManifold) [CompactSpace Z.space]
    (A : AlmostKahlerVManifold Z) (S : VRegularLocus Z) :
    let f : A.resolution.space ⟶ Z.space := TopCat.ofHom A.modification.map
    ∃ u : NativeFilteredCochain.Hom S.filteredReflexiveDeRham.godementNative
        (filteredHolomorphicDeRham A.resolution).godementNative,
      (∀ p n : ℤ, Function.Injective ((filtrationWeightedMap u).spectralMap 1 (-p) n)) ∧
      ∀ n : ℤ,
        (HomologicalComplex.homologyMap u.chain n).hom.comp
          ((nativeGodementHypercohomologyComputedIso ℂ Z.space S.reflexiveDeRhamPlus n).hom.hom.comp
            (S.bettiReflexiveComparison n)) =
        (deRhamGodementBettiIso A.resolution n).hom.hom.comp
          ((ordinaryComplexification A.resolution.space n).comp ((bettiPullback ℚ f n).hom.baseChange ℂ)) := by sorry

/-- Hartogs extension in the small-group case of 2.46, on actual
sheaves of holomorphic forms and the actual open-complement adjunction. -/
theorem p2_46_hartogs (B : AnalyticManifold) (Z : ClosedAnalyticSupport B)
    (c : ℕ) (hc : 2 ≤ c) (hZ : Z.HasPureCodimension c) (p : ℕ) :
    let j : TopCat.of Z.complement ⟶ B.space := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℂ) j).unit.app
      (holomorphicFormSheaf B p)) := by sorry

section Invariants
variable {G M N P : Type*} [Group G] [Fintype G]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P]

def fixedSpace (ρ : G →* Module.End ℂ M) : Submodule ℂ M where
  carrier := {x | ∀ g, ρ g x = x}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy g; simp [map_add,hx g,hy g]
  smul_mem' := by intro a x hx g; simp [map_smul,hx g]

def reynolds (ρ : G →* Module.End ℂ M) : Module.End ℂ M :=
  ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, ρ g

theorem p2_46_reynolds (ρ : G →* Module.End ℂ M) :
    (reynolds ρ).comp (reynolds ρ) = reynolds ρ ∧ LinearMap.range (reynolds ρ) = fixedSpace ρ := by sorry

def fixedMap (ρ : G →* Module.End ℂ M) (σ : G →* Module.End ℂ N)
    (f : M →ₗ[ℂ] N) (hf : ∀ g x, f (ρ g x) = σ g (f x)) : fixedSpace ρ →ₗ[ℂ] fixedSpace σ :=
  (f.comp (fixedSpace ρ).subtype).codRestrict _ (by
    intro x g
    change σ g (f x.val) = f x.val
    rw [← hf,x.property g])

theorem p2_46_invariants_exact (ρ : G →* Module.End ℂ M)
    (σ : G →* Module.End ℂ N) (τ : G →* Module.End ℂ P)
    (f : M →ₗ[ℂ] N) (g : N →ₗ[ℂ] P)
    (hf : ∀ h x, f (ρ h x) = σ h (f x))
    (hg : ∀ h x, g (σ h x) = τ h (g x)) (he : Function.Exact f g) :
    Function.Exact (fixedMap ρ σ f hf) (fixedMap σ τ g hg) := by sorry

/-- The local z1↦z1^e calculation: the coefficient character gains
one exponent exactly when the form contains dz1. -/
theorem p2_46_ramification_character (ζ : ℂˣ) (e : ℕ) (he : 0 < e)
    (hζ : orderOf ζ = e) (a ε : ℕ) : ζ^a * ζ^ε = 1 ↔ e ∣ a+ε := by sorry
end Invariants

end CodexAIGC.MixedHodge.PetersSteenbrink.ProofStatements.Ch02.Geometry
