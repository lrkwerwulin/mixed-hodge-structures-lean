import CodexAIGCPetersSteenbrinkCh04Foundations
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Topology
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace CodexAIGC.AffineAnalyticPoints

variable (A : Type) [CommRing A] [Algebra ℂ A]

/-- The structure morphism of an affine complex scheme over the given
complex base. -/
abbrev toComplexBase : Spec (CommRingCat.of A) ⟶ complexBase :=
  Scheme.Spec.map (CommRingCat.ofHom (algebraMap ℂ A)).op

/-- An algebra homomorphism produces the same complex point as the scheme
map given by the contravariant spectrum functor. -/
def affinePoint (e : A →ₐ[ℂ] ℂ) : ComplexPoint (toComplexBase A) :=
  ⟨Spec.map (CommRingCat.ofHom e.toRingHom), by
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) = 𝟙 _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have he : e.toRingHom.comp (algebraMap ℂ A) = RingHom.id ℂ := by
      ext z
      exact e.commutes z
    rw [he, CommRingCat.ofHom_id, Spec.map_id]⟩

theorem affinePoint_injective : Function.Injective (affinePoint A) := by
  intro e d h
  have h' : Spec.map (CommRingCat.ofHom e.toRingHom) =
      Spec.map (CommRingCat.ofHom d.toRingHom) := congrArg Subtype.val h
  have hd := congrArg CommRingCat.Hom.hom (Spec.map_injective h')
  exact AlgHom.ext fun a => DFunLike.congr_fun hd a

theorem affinePoint_surjective : Function.Surjective (affinePoint A) := by
  intro p
  obtain ⟨φ, hφ⟩ := Spec.map_surjective p.val
  have hbase : Spec.map φ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) =
      𝟙 (Spec (CommRingCat.of ℂ)) := by
    rw [hφ]
    exact p.property
  have he : Spec.map (CommRingCat.ofHom (φ.hom.comp (algebraMap ℂ A))) =
      Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_id, Spec.map_id]
    exact hbase
  have hc := congrArg CommRingCat.Hom.hom (Spec.map_injective he)
  let e : A →ₐ[ℂ] ℂ :=
    { φ.hom with
      commutes' := fun z => DFunLike.congr_fun hc z }
  exact ⟨e, Subtype.ext hφ⟩

def affinePointEquiv : (A →ₐ[ℂ] ℂ) ≃ ComplexPoint (toComplexBase A) :=
  Equiv.ofBijective (affinePoint A) ⟨affinePoint_injective A, affinePoint_surjective A⟩

/-- Factoring a complex point through an affine quotient is equivalent to
its evaluation annihilating the defining ideal. -/
theorem affinePoint_factors_quotient_iff (e : A →ₐ[ℂ] ℂ) (J : Ideal A) :
    (∃ p : ComplexPoint (toComplexBase (A ⧸ J)),
      p.val ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) = (affinePoint A e).val) ↔
      ∀ a ∈ J, e a = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨d, rfl⟩ := affinePoint_surjective (A ⧸ J) p
    change Spec.map (CommRingCat.ofHom d.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) =
      Spec.map (CommRingCat.ofHom e.toRingHom) at hp
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at hp
    have he := congrArg CommRingCat.Hom.hom (Spec.map_injective hp)
    intro a ha
    have hz := DFunLike.congr_fun he a
    change d (Ideal.Quotient.mk J a) = e a at hz
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero] at hz
    exact hz.symm
  · intro h
    let d := Ideal.Quotient.liftₐ J e h
    refine ⟨affinePoint (A ⧸ J) d, ?_⟩
    change Spec.map (CommRingCat.ofHom d.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) =
      Spec.map (CommRingCat.ofHom e.toRingHom)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have he : d.toRingHom.comp (Ideal.Quotient.mk J) = e.toRingHom := by
      exact congrArg AlgHom.toRingHom (Ideal.Quotient.liftₐ_comp J e h)
    rw [he]

variable {X : SmoothVariety} (c : AffineAnalyticChart X.toBase X.analytic X.points)

abbrev chartRing :=
  (MvPolynomial (Fin c.ambient) ℂ) ⧸ c.relations

/-- An existing analytic chart contains precisely the complex points
admitting a factorization through its algebraic open immersion. -/
theorem mem_chart_iff_factors (x : X.analytic.space) :
    x ∈ c.domain ↔ ∃ p : ComplexPoint (toComplexBase (chartRing c)),
      p.val ≫ c.embedding = (X.points x).val := by
  constructor
  · intro hx
    exact ⟨affinePoint _ (c.evaluation ⟨x, hx⟩), (c.point_compatibility ⟨x, hx⟩).symm⟩
  · rintro ⟨p, hp⟩
    obtain ⟨e, rfl⟩ := affinePoint_surjective _ p
    obtain ⟨z, hz⟩ := c.evaluation_bijective.2 e
    have he : X.points z.val = X.points x := by
      apply Subtype.ext
      rw [c.point_compatibility z, hz]
      exact hp
    have hx : z.val = x := X.points.injective he
    exact hx ▸ z.property

/-- Algebraic vanishing of an arbitrary ideal in a fixed affine chart is a
closed set in the actual Euclidean topology of that chart. -/
theorem isClosed_chartVanishing (J : Ideal (chartRing c)) :
    IsClosed {x : c.domain | ∀ a ∈ J, c.evaluation x a = 0} := by
  have h (a : J) :
      IsClosed {x : c.domain | c.evaluation x a.val = 0} :=
    isClosed_eq ((continuous_apply a.val).comp c.euclideanTopology.continuous) continuous_const
  have he : {x : c.domain | ∀ a ∈ J, c.evaluation x a = 0} =
      ⋂ a : J, {x : c.domain | c.evaluation x a.val = 0} := by
    ext x
    simp
  rw [he]
  exact isClosed_iInter h

theorem analyticMap_injective_of_mono {Y : SmoothVariety}
    (f : VarietyMorphism X Y) [Mono f.algebraic] : Function.Injective f.analyticMap := by
  intro x y h
  apply X.points.injective
  apply Subtype.ext
  apply (cancel_mono f.algebraic).mp
  rw [← f.point_compatibility x, ← f.point_compatibility y, h]

#print axioms affinePointEquiv
#print axioms affinePoint_factors_quotient_iff
#print axioms mem_chart_iff_factors
#print axioms isClosed_chartVanishing
#print axioms analyticMap_injective_of_mono

end CodexAIGC.AffineAnalyticPoints
