import CodexAIGCClosedImmersionAnalyticRange
import Mathlib.Algebra.Algebra.Pi
import Mathlib.AlgebraicGeometry.Morphisms.Separated

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.AffineAnalyticPoints

namespace CodexAIGC.ProductRingPointFamilies

variable {I : Type}

abbrev spec (I : Type) := Spec (CommRingCat.of (I → ℂ))

abbrev evaluation (i : I) : (I → ℂ) →ₐ[ℂ] ℂ :=
  Pi.evalAlgHom ℂ (fun _ : I => ℂ) i

abbrev point (i : I) : complexBase ⟶ spec I :=
  (affinePoint (I → ℂ) (evaluation i)).val

/-- Morphisms over a separated base map out of a product-ring spectrum
are determined by their restrictions to the coordinate points. -/
theorem hom_ext_of_evaluation {X S : Scheme} (p : X ⟶ S) [IsSeparated p]
    {f g : spec I ⟶ X} (hBase : f ≫ p = g ≫ p)
    (hEval : ∀ i : I, point i ≫ f = point i ≫ g) : f = g := by
  let Z := Over.mk (f ≫ p)
  let W := Over.mk p
  let F : Z ⟶ W := Over.homMk f rfl
  let G : Z ⟶ W := Over.homMk g hBase.symm
  let s := (equalizer.ι F G).left
  letI : IsSeparated W.hom := inferInstanceAs (IsSeparated p)
  letI : IsClosedImmersion s :=
    inferInstanceAs (IsClosedImmersion (equalizer.ι F G).left)
  obtain ⟨J, E, hE⟩ := (IsClosedImmersion.Spec_iff (f := s)).mp inferInstance
  let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  have hvan (i : I) : ∀ a ∈ J, evaluation i a = 0 := by
    let V := Over.mk (point i ≫ f ≫ p)
    let v : V ⟶ Z := Over.homMk (point i) rfl
    have hv : v ≫ F = v ≫ G := by
      ext : 1
      exact hEval i
    let b := equalizer.lift v hv
    have hb : b.left ≫ s = point i :=
      congrArg (fun a : V ⟶ Z => a.left) (equalizer.lift_ι v hv)
    let q := b.left ≫ E.hom
    have hq : q ≫ j = point i := by
      change (b.left ≫ E.hom) ≫ _ = _
      rw [Category.assoc, ← hE, hb]
    have hqBase : q ≫ toComplexBase ((I → ℂ) ⧸ J) = 𝟙 _ := by
      rw [← quotient_over_complex J, ← Category.assoc, hq]
      exact (affinePoint (I → ℂ) (evaluation i)).property
    exact (affinePoint_factors_quotient_iff (I → ℂ) (evaluation i) J).mp ⟨⟨q, hqBase⟩, hq⟩
  have hJ : J = ⊥ := by
    apply le_antisymm _ bot_le
    intro a ha
    apply Ideal.mem_bot.mpr
    exact funext fun i => hvan i a ha
  have hjBij : Function.Bijective (Ideal.Quotient.mk J) := by
    refine ⟨?_, Ideal.Quotient.mk_surjective⟩
    intro a b h
    have hab : Ideal.Quotient.mk J (a - b) = 0 := by rw [map_sub, h, sub_self]
    apply sub_eq_zero.mp
    rwa [Ideal.Quotient.eq_zero_iff_mem, hJ, Ideal.mem_bot] at hab
  let eqv := RingEquiv.ofBijective (Ideal.Quotient.mk J) hjBij
  letI : IsIso j := by
    change IsIso (Spec.map eqv.toCommRingCatIso.hom)
    infer_instance
  haveI : IsIso s := by
    rw [hE]
    infer_instance
  have hcond : s ≫ f = s ≫ g :=
    congrArg (fun a : equalizer F G ⟶ W => a.left) (equalizer.condition F G)
  exact (cancel_epi s).mp hcond

theorem specMap_comp_toComplexBase {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ toComplexBase A = toComplexBase B := by
  change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) = Spec.map (CommRingCat.ofHom (algebraMap ℂ B))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun h : ℂ →+* B => Spec.map (CommRingCat.ofHom h))
    (RingHom.ext fun z => φ.commutes z)

variable {X : SmoothVariety} (c : AffineAnalyticChart X.toBase X.analytic X.points)
variable (x : I → c.domain)

/-- A family of points in one affine chart as a single morphism from the
spectrum of the product of the complex coordinate rings of the indices. -/
def chartFamily : spec I ⟶ X.scheme :=
  Spec.map (CommRingCat.ofHom (Pi.algHom ℂ (fun _ : I => ℂ) (fun i => c.evaluation (x i))).toRingHom) ≫
    c.embedding

theorem chartFamily_over : chartFamily c x ≫ X.toBase = toComplexBase (I → ℂ) := by
  unfold chartFamily
  rw [Category.assoc, c.over, specMap_comp_toComplexBase]

theorem point_chartFamily (i : I) : point i ≫ chartFamily c x = (X.points (x i).val).val := by
  let α := Pi.algHom ℂ (fun _ : I => ℂ) (fun i => c.evaluation (x i))
  have h : point i ≫ Spec.map (CommRingCat.ofHom α.toRingHom) =
      Spec.map (CommRingCat.ofHom (c.evaluation (x i)).toRingHom) := by
    change Spec.map (CommRingCat.ofHom (evaluation i).toRingHom) ≫ _ = _
    rw [← Spec.map_comp]
    rfl
  calc
    point i ≫ chartFamily c x = (point i ≫ Spec.map (CommRingCat.ofHom α.toRingHom)) ≫ c.embedding :=
      (Category.assoc _ _ _).symm
    _ = Spec.map (CommRingCat.ofHom (c.evaluation (x i)).toRingHom) ≫ c.embedding :=
      congrArg (fun p => p ≫ c.embedding) h
    _ = _ := (c.point_compatibility (x i)).symm

#print axioms hom_ext_of_evaluation
#print axioms chartFamily_over
#print axioms point_chartFamily

end CodexAIGC.ProductRingPointFamilies
