import CodexAIGCNeighborhoodSectionRestriction
import CodexAIGCStacksCompactSections

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.ProperBaseChange

variable {X : TopCat.{0}} {R : Type} [CommRing R]
variable (A : X.Sheaf (ModuleCat.{0} R)) (K : Set X)

/-- The germ of a section of the inverse image, viewed in the ambient stalk. -/
private def ambientGerm (a : (restriction A K).obj.obj (op ⊤)) (x : K) : A.presheaf.stalk x.val :=
  (CodexAIGC.SheafPullbackStalk.iso R (subsetInclusion K) A x).hom
    (TopCat.Presheaf.Γgerm (restriction A K).obj x a)

private theorem localAmbientRepresentation
    (a : (restriction A K).obj.obj (op ⊤)) (x : K) :
    ∃ (U : Opens X) (_ : x.val ∈ U) (s : A.obj.obj (op U)),
      ∀ (y : K) (hy : y.val ∈ U), ambientGerm A K a y = A.presheaf.germ U y.val hy s := by
  let i := subsetInclusion K
  let B : TopCat.Presheaf (ModuleCat R) (TopCat.of K) := (restriction A K).obj
  let η := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) i).unit.app A
  obtain ⟨V, hxV, t, ht⟩ := A.presheaf.exists_germ_eq (ambientGerm A K a x)
  let V' := (Opens.map i).obj V
  let t' := η.hom.app (op V) t
  have hcompare (y : K) (hy : y.val ∈ V) :
      (CodexAIGC.SheafPullbackStalk.iso R i A y).hom (B.germ V' y hy t') =
        A.presheaf.germ V y.val hy t := by
    exact ConcreteCategory.congr_hom (CodexAIGC.SheafPullbackStalk.germ_normalized R i A y V hy) t
  have hsame : B.germ V' x hxV t' = B.germ ⊤ x (by simp) a := by
    apply (ConcreteCategory.bijective_of_isIso (CodexAIGC.SheafPullbackStalk.iso R i A x).hom).1
    exact (hcompare x hxV).trans ht
  obtain ⟨W, hxW, u, v, hw⟩ := B.germ_eq x hxV (by simp) t' a hsame
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp W.2
  let U : Opens X := ⟨O, hO⟩ ⊓ V
  let r : U ⟶ V := homOfLE inf_le_right
  have hO' (y : K) : y.val ∈ O ↔ y ∈ W := by
    change y ∈ Subtype.val ⁻¹' O ↔ y ∈ W.carrier
    rw [hOW]
  refine ⟨U, ⟨(hO' x).2 hxW, hxV⟩, A.obj.map r.op t, ?_⟩
  intro y hy
  have hyW : y ∈ W := (hO' y).1 hy.1
  have hyV : y.val ∈ V := hy.2
  have he : B.germ V' y hyV t' = B.germ ⊤ y (by simp) a :=
    B.germ_ext W hyW u v hw
  calc
    _ = A.presheaf.germ V y.val hyV t :=
      (congrArg (fun σ => (CodexAIGC.SheafPullbackStalk.iso R i A y).hom σ) he.symm).trans
        (hcompare y hyV)
    _ = _ := (A.presheaf.germ_res_apply r y.val hy t).symm

/-- On a compact subset of a Hausdorff space, the inverse-image section
comes from an ambient section on one open neighborhood. -/
theorem surjective_colimitRestrict [T2Space X] (hK : IsCompact K) :
    Function.Surjective (colimitRestrict A K) := by
  classical
  intro a
  let σ (x : X) : A.presheaf.stalk x := if hx : x ∈ K then ambientGerm A K a ⟨x, hx⟩ else 0
  have hσ (x : X) (hx : x ∈ K) :
      ∃ (V : Opens X) (_ : x ∈ V) (s : A.obj.obj (op V)),
        ∀ y, ∀ _ : y ∈ K, ∀ hy : y ∈ V, σ y = A.presheaf.germ V y hy s := by
    obtain ⟨V, hxV, s, hs⟩ := localAmbientRepresentation A K a ⟨x, hx⟩
    exact ⟨V, hxV, s, fun y hy hyV => (dif_pos hy).trans (hs ⟨y, hy⟩ hyV)⟩
  obtain ⟨V, hKV, s, hs⟩ := Stacks.Topology.exists_opens_germ_eq_of_isCompact A hK σ hσ
  let U : OpenNeighborhood K := ⟨V, hKV⟩
  refine ⟨colimit.ι (neighborhoodSections A K) (op U) s, ?_⟩
  refine (ConcreteCategory.congr_hom (colimitRestrict_ι A K U) s).trans ?_
  apply TopCat.Presheaf.section_ext (restriction A K)
  intro y _
  apply (ConcreteCategory.bijective_of_isIso (CodexAIGC.SheafPullbackStalk.iso R (subsetInclusion K) A y).hom).1
  calc
    _ = A.presheaf.germ V y.val (hKV y.property) s :=
      ConcreteCategory.congr_hom (restrictNeighborhoodSection_germ A K U y) s
    _ = ambientGerm A K a y := (hs y.val y.property).symm.trans (dif_pos y.property)

/-- The degree-zero compact restriction comparison for the native module sheaf. -/
theorem isIso_colimitRestrict [T2Space X] (hK : IsCompact K) : IsIso (colimitRestrict A K) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    ⟨injective_colimitRestrict A K, surjective_colimitRestrict A K hK⟩

#print axioms localAmbientRepresentation
#print axioms isIso_colimitRestrict

end CodexAIGC.ProperBaseChange
