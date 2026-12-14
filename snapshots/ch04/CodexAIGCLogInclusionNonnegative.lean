import CodexAIGCLogInclusionLocalComparison

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.LogInclusionNonnegative

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite TopologicalSpace
  MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
  LogInclusionPresheaf

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private abbrev A := (logarithmic D).extend ComplexShape.embeddingUpNat
private abbrev B := (punctured D).extend ComplexShape.embeddingUpNat

abbrev LocalLiftAt (n : ℤ) : Prop :=
  ∀ (U : Opens X.space) (x : X.space), x ∈ U →
    ∀ a : ((B D).X n).obj (op U),
      (∃ c : ((A D).X (n+1)).obj (op U),
        ((mapInt D).f (n+1)).app (op U) c = ((B D).d n (n+1)).app (op U) a) →
      ∃ (V : Opens X.space) (_ : x ∈ V) (h : V ≤ U) (b : ((B D).X (n-1)).obj (op V))
        (c : ((A D).X n).obj (op V)),
        ((B D).X n).map (homOfLE h).op a - ((B D).d (n-1) n).app (op V) b =
          ((mapInt D).f n).app (op V) c

theorem localLift_negative {n : ℤ} (hn : n < 0) : LocalLiftAt D n := by
  intro U x hx a _
  have hB : IsZero ((B D).X n) :=
    (punctured D).isZero_extend_X ComplexShape.embeddingUpNat n (fun p hp => by
      change (p : ℤ) = n at hp
      omega)
  let L := (evaluation (Opens X.space)ᵒᵖ (ModuleCat.{0} ℂ)).obj (op U)
  let C := ((B D).X n).obj (op U)
  have hC : IsZero C := L.map_isZero hB
  have he : 𝟙 C = (0 : C ⟶ C) := hC.eq_of_src _ _
  have hzero (a : C) : a = 0 := by simpa using ConcreteCategory.congr_hom he a
  exact ⟨U,hx,le_rfl,0,0,(hzero _).trans (hzero _).symm⟩

/-- The original quasi-isomorphism is reduced to the local lifts in the
nonnegative degrees of its raw quotient. -/
theorem quasiIso (hlocal : ∀ n : ℤ, 0 ≤ n → LocalLiftAt D n) :
    QuasiIso (logInclusion D) :=
  LogInclusionLocalComparison.quasiIso D (fun n =>
    if hn : 0 ≤ n then hlocal n hn else localLift_negative D (by omega))

#print axioms localLift_negative
#print axioms quasiIso

end CodexAIGC.LogInclusionNonnegative
