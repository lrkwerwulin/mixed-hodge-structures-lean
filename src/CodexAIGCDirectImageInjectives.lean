import CodexAIGCPetersSteenbrinkCh04DerivedCohomology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
namespace CodexAIGC.DirectImageInjectives
open MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
variable (R : Type) [CommRing R] {S T : TopCat.{0}} (f : S ⟶ T)

theorem preserves : (TopCat.Sheaf.pushforward (ModuleCat.{0} R) f).PreservesInjectiveObjects := by
  letI : RepresentablyFlat (Opens.map f) := by
    refine ⟨fun O => ?_⟩
    refine { nonempty := ⟨StructuredArrow.mk (homOfLE (show O ≤ (Opens.map f).obj ⊤ from le_top))⟩
             cone_objs := ?_,cone_maps := ?_ }
    · intro U V
      let A : StructuredArrow O (Opens.map f) :=
        StructuredArrow.mk (homOfLE (show O ≤ (Opens.map f).obj (U.right ⊓ V.right) from
          fun x hx => ⟨leOfHom U.hom hx,leOfHom V.hom hx⟩))
      exact ⟨A,StructuredArrow.homMk (homOfLE inf_le_left),
        StructuredArrow.homMk (homOfLE inf_le_right),trivial⟩
    · intro U V a b
      exact ⟨U,𝟙 U,by ext;exact Subsingleton.elim _ _⟩
  letI : PreservesFiniteLimits (TopCat.Sheaf.pullback (ModuleCat.{0} R) f) := by
    dsimp [TopCat.Sheaf.pullback]
    exact Functor.sheafPullbackConstruction.preservesFiniteLimits (Opens.map f) (ModuleCat.{0} R)
      (Opens.grothendieckTopology T) (Opens.grothendieckTopology S)
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} R) f)

theorem complex_kInjective (J : CochainComplex.Plus (ModuleSheaf R S))
    [∀ i : ℤ,Injective (J.obj.X i)] : (directImageComplex R f J.obj).IsKInjective := by
  let F := TopCat.Sheaf.pushforward (ModuleCat.{0} R) f
  letI : F.PreservesInjectiveObjects := preserves R f
  obtain ⟨n,hn⟩ := directImage_bounded R f J
  letI := hn
  letI (i : ℤ) : Injective ((directImageComplex R f J.obj).X i) := by
    change Injective (F.obj (J.obj.X i))
    infer_instance
  exact CochainComplex.isKInjective_of_injective (directImageComplex R f J.obj) n

end CodexAIGC.DirectImageInjectives
