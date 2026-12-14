import CodexAIGCOpenEmbeddingSheafAdjunction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.OpenSheafCounit

variable (R : Type) [CommRing R] {S T : TopCat.{0}} {f : S ⟶ T}
  (hf : Topology.IsOpenEmbedding f)

private theorem opens_unit_isIso (U : Opens S) :
    IsIso (hf.isOpenMap.adjunction.unit.app U) := by
  have h : U = (Opens.map f).obj (hf.functor.obj U) := by
    ext x
    change x ∈ U ↔ f x ∈ f '' (U : Set S)
    constructor
    · exact fun hx => ⟨x,hx,rfl⟩
    · rintro ⟨y,hy,he⟩
      exact (hf.injective he) ▸ hy
  have e : hf.isOpenMap.adjunction.unit.app U = (eqToIso h).hom := Subsingleton.elim _ _
  rw [e]
  infer_instance

private theorem explicit_counit_app
    (A : TopCat.Sheaf (ModuleCat R) S) (U : Opens S) :
    ((OpenEmbeddingSheafAdjunction.adj R hf).counit.app A).hom.app (op U) =
      A.obj.map (hf.isOpenMap.adjunction.unit.app U).op := by
  let a := Adjunction.whiskerLeft (ModuleCat R) hf.isOpenMap.adjunction.op
  have hh := Adjunction.map_restrictFullyFaithful_counit_app
    (L := hf.sheafPullback (ModuleCat R)) (R := TopCat.Sheaf.pushforward (ModuleCat R) f)
    a (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology T) (ModuleCat R))
    (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology S) (ModuleCat R))
    (Iso.refl _) (Iso.refl _) A
  have h : ((OpenEmbeddingSheafAdjunction.adj R hf).counit.app A).hom = a.counit.app A.obj :=
    hh.trans (by
      simp only [Iso.refl_inv,NatTrans.id_app]
      change 𝟙 _ ≫ ((Functor.whiskeringLeft (Opens S)ᵒᵖ (Opens T)ᵒᵖ (ModuleCat R)).obj
        hf.functor.op).map (𝟙 _) ≫ a.counit.app A.obj = _
      rw [CategoryTheory.Functor.map_id,Category.id_comp,Category.id_comp])
  simpa only [a,Adjunction.whiskerLeft_counit_app_app,Adjunction.op,NatTrans.op] using
    NatTrans.congr_app h (op U)

include hf in
/-- The actual pullback-pushforward counit is an isomorphism for an open
embedding, checked on the underlying sheaf sections. -/
theorem isIso (A : TopCat.Sheaf (ModuleCat R) S) :
    IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).counit.app A) := by
  let b := OpenEmbeddingSheafAdjunction.adj R hf
  let a := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f
  let F := sheafToPresheaf (Opens.grothendieckTopology S) (ModuleCat R)
  letI : F.ReflectsIsomorphisms :=
    (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology S) (ModuleCat R)).reflectsIsomorphisms
  haveI (U : (Opens S)ᵒᵖ) : IsIso (((b.counit.app A).hom).app U) := by
    change IsIso (((b.counit.app A).hom).app (op U.unop))
    rw [explicit_counit_app R hf]
    letI := opens_unit_isIso hf U.unop
    infer_instance
  haveI : IsIso (F.map (b.counit.app A)) :=
    NatIso.isIso_of_isIso_app ((b.counit.app A).hom)
  haveI : IsIso (b.counit.app A) := isIso_of_reflects_iso (b.counit.app A) F
  rw [← Adjunction.leftAdjointUniq_hom_app_counit a b]
  infer_instance

#print axioms isIso

end CodexAIGC.OpenSheafCounit
