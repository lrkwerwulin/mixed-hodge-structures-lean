import CodexAIGCSNCComplementConnected
import CodexAIGCSNCComplementDense
import Mathlib.Topology.LocallyConstant.Algebra

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.SNCComplementLocallyConstant

open TopologicalSpace MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private def inclusion (V : Opens X.space) : C((V ⊓ D.openComplement : Opens X.space), V) :=
  ⟨fun y => ⟨y.val, y.property.1⟩, continuous_subtype_val.subtype_mk _⟩

private theorem constant_on {V W : Opens X.space} (hWV : W ≤ V)
    (hW : IsConnected ((W ⊓ D.openComplement : Opens X.space) : Set X.space))
    {R : Type} (f : LocallyConstant (V ⊓ D.openComplement : Opens X.space) R)
    (a b : (V ⊓ D.openComplement : Opens X.space)) (ha : a.val ∈ W) (hb : b.val ∈ W) :
    f a = f b := by
  let U := W ⊓ D.openComplement
  have hUV : U ≤ V ⊓ D.openComplement := inf_le_inf hWV le_rfl
  let j : C(U, (V ⊓ D.openComplement : Opens X.space)) :=
    ⟨fun z => ⟨z.val, hUV z.property⟩, continuous_subtype_val.subtype_mk _⟩
  letI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hW.isPreconnected
  exact (f.comap j).apply_eq_of_preconnectedSpace ⟨a.val, ha, a.property.2⟩ ⟨b.val, hb, b.property.2⟩

private theorem exists_extension {R : Type} (V : Opens X.space)
    (f : LocallyConstant (V ⊓ D.openComplement : Opens X.space) R) :
    ∃ g : LocallyConstant V R, ∀ a, g (inclusion D V a) = f a := by
  classical
  choose W hx hWV hc using fun x : V => SNCComplementConnected.neighborhoods D x.val V x.property
  have he (x : V) : ∃ y : (V ⊓ D.openComplement : Opens X.space), y.val ∈ W x := by
    obtain ⟨z, hz⟩ := (hc x).nonempty
    exact ⟨⟨z, hWV x hz.1, hz.2⟩, hz.1⟩
  choose y hy using he
  let g (x : V) := f (y x)
  have hg : IsLocallyConstant g := (IsLocallyConstant.iff_exists_open g).2 (by
    intro x
    refine ⟨Subtype.val ⁻¹' (W x : Set X.space), (W x).isOpen.preimage continuous_subtype_val, hx x, ?_⟩
    intro x' hx'
    obtain ⟨T, _, hT, hC⟩ := SNCComplementConnected.neighborhoods D x'.val (W x ⊓ W x')
      ⟨hx', hx x'⟩
    obtain ⟨w, hw⟩ := hC.nonempty
    let w' : (V ⊓ D.openComplement : Opens X.space) := ⟨w, hWV x (hT hw.1).1, hw.2⟩
    exact (constant_on D (hWV x') (hc x') f (y x') w' (hy x') (hT hw.1).2).trans
      (constant_on D (hWV x) (hc x) f w' (y x) (hT hw.1).1 (hy x)))
  refine ⟨⟨g, hg⟩, fun a => ?_⟩
  let x := inclusion D V a
  exact constant_on D (hWV x) (hc x) f (y x) a (hy x) (hx x)

/-- Restriction of locally constant sections to the actual SNC complement
is an isomorphism on every original open set. -/
def restrictionIso (V : Opens X.space) (R : Type) [CommRing R] [TopologicalSpace R] [T2Space R] :
    LocallyConstant V R ≃ₗ[R] LocallyConstant (V ⊓ D.openComplement : Opens X.space) R := by
  let r : LocallyConstant V R →ₗ[R] LocallyConstant (V ⊓ D.openComplement : Opens X.space) R :=
    LocallyConstant.comapₗ R (inclusion D V)
  refine LinearEquiv.ofBijective r ⟨?_, ?_⟩
  · intro a b h
    have hd : Dense ((Subtype.val : V → X.space) ⁻¹' (D.openComplement : Set X.space)) :=
      (SNCComplementDense.complement D).preimage V.isOpen.isOpenMap_subtype_val
    apply LocallyConstant.ext
    intro x
    have eq : Set.EqOn a b ((Subtype.val : V → X.space) ⁻¹' (D.openComplement : Set X.space)) :=
      fun z hz => LocallyConstant.congr_fun h ⟨z.val, z.property, hz⟩
    exact congrFun (Continuous.ext_on hd a.isLocallyConstant.continuous b.isLocallyConstant.continuous eq) x
  · intro f
    obtain ⟨g, hg⟩ := exists_extension D V f
    exact ⟨g, LocallyConstant.ext hg⟩

#print axioms restrictionIso

end CodexAIGC.SNCComplementLocallyConstant
