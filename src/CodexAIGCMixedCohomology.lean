import CodexAIGCMixedUniversal

/-! Algebraic cohomology of a pair of differentials in finite-dimensional rational
mixed Hodge structures. This does not assert the geometric mixed Hodge complex theorem. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u

namespace CodexAIGC.MixedHodge

open CategoryTheory

structure MixedHodgeComplexPair where
  prev : MixedHodgeCat.{u}
  middle : MixedHodgeCat.{u}
  next : MixedHodgeCat.{u}
  dPrev : prev ⟶ middle
  dNext : middle ⟶ next
  square_zero : dNext.linear.comp dPrev.linear = 0

namespace MixedHodgeComplexPair

def incoming (C : MixedHodgeComplexPair.{u}) :=
  C.dNext.kernelLift C.dPrev C.square_zero

def cycles (C : MixedHodgeComplexPair.{u}) : MixedHodgeCat.{u} where
  carrier := ModuleCat.of ℚ (LinearMap.ker C.dNext.linear)
  hodge := C.dNext.kernel

def cohomology (C : MixedHodgeComplexPair.{u}) : MixedHodgeCat.{u} where
  carrier := ModuleCat.of ℚ ((LinearMap.ker C.dNext.linear) ⧸ LinearMap.range C.incoming.linear)
  hodge := C.incoming.cokernel

def projection (C : MixedHodgeComplexPair.{u}) : C.cycles ⟶ C.cohomology :=
  C.incoming.cokernelProjection

theorem incoming_range (C : MixedHodgeComplexPair.{u}) :
    LinearMap.range C.incoming.linear =
      (LinearMap.range C.dPrev.linear).comap (LinearMap.ker C.dNext.linear).subtype := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    exact Subtype.ext ha

@[simp] theorem cohomology_weight_step (C : MixedHodgeComplexPair.{u}) (n : ℤ) :
    C.cohomology.hodge.weight.step n =
      ((C.middle.hodge.weight.step n).comap (LinearMap.ker C.dNext.linear).subtype).map
        (LinearMap.range C.incoming.linear).mkQ := rfl

@[simp] theorem cohomology_hodge_step (C : MixedHodgeComplexPair.{u}) (p : ℤ) :
    C.cohomology.hodge.hodge.step p =
      ((C.middle.hodge.hodge.step p).comap
        ((LinearMap.ker C.dNext.linear).subtype.baseChange ℂ)).map
          ((LinearMap.range C.incoming.linear).mkQ.baseChange ℂ) := rfl

@[simp] theorem projection_incoming (C : MixedHodgeComplexPair.{u}) :
    C.projection.linear.comp C.incoming.linear = 0 := by
  ext x
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩

structure Map (C D : MixedHodgeComplexPair.{u}) where
  prev : C.prev ⟶ D.prev
  middle : C.middle ⟶ D.middle
  next : C.next ⟶ D.next
  prev_commutes : middle.linear.comp C.dPrev.linear = D.dPrev.linear.comp prev.linear
  next_commutes : D.dNext.linear.comp middle.linear = next.linear.comp C.dNext.linear

namespace Map

variable {C D E : MixedHodgeComplexPair.{u}}

def cyclesMap (f : Map C D) : C.cycles ⟶ D.cycles :=
  D.dNext.kernelLift (f.middle.comp C.dNext.kernelInclusion) (by
    ext x
    change D.dNext.linear (f.middle.linear x.val) = 0
    have h := congrArg (fun t => t x.val) f.next_commutes
    have hx : C.dNext.linear x.val = 0 := x.property
    simpa only [LinearMap.comp_apply, hx, map_zero] using h)

theorem cyclesMap_incoming (f : Map C D) :
    f.cyclesMap.linear.comp C.incoming.linear = D.incoming.linear.comp f.prev.linear := by
  ext x
  apply Subtype.ext
  exact congrArg (fun t => t x) f.prev_commutes

def cohomologyMap (f : Map C D) : C.cohomology ⟶ D.cohomology :=
  C.incoming.cokernelDesc (D.projection.comp f.cyclesMap) (by
    change (D.projection.linear.comp f.cyclesMap.linear).comp C.incoming.linear = 0
    rw [LinearMap.comp_assoc, f.cyclesMap_incoming, ← LinearMap.comp_assoc,
      D.projection_incoming, LinearMap.zero_comp])

theorem cohomologyMap_projection (f : Map C D) :
    f.cohomologyMap.linear.comp C.projection.linear =
      D.projection.linear.comp f.cyclesMap.linear :=
  C.incoming.cokernelDesc_factorization_linear _ _

def id (C : MixedHodgeComplexPair.{u}) : Map C C where
  prev := MixedHodgeMorphism.id C.prev.hodge
  middle := MixedHodgeMorphism.id C.middle.hodge
  next := MixedHodgeMorphism.id C.next.hodge
  prev_commutes := by ext x; rfl
  next_commutes := by ext x; rfl

def comp (g : Map D E) (f : Map C D) : Map C E where
  prev := g.prev.comp f.prev
  middle := g.middle.comp f.middle
  next := g.next.comp f.next
  prev_commutes := by
    change (g.middle.linear.comp f.middle.linear).comp C.dPrev.linear =
      E.dPrev.linear.comp (g.prev.linear.comp f.prev.linear)
    rw [LinearMap.comp_assoc, f.prev_commutes, ← LinearMap.comp_assoc,
      g.prev_commutes, LinearMap.comp_assoc]
  next_commutes := by
    change E.dNext.linear.comp (g.middle.linear.comp f.middle.linear) =
      (g.next.linear.comp f.next.linear).comp C.dNext.linear
    rw [← LinearMap.comp_assoc, g.next_commutes, LinearMap.comp_assoc,
      f.next_commutes, ← LinearMap.comp_assoc]

@[simp] theorem cyclesMap_id (C : MixedHodgeComplexPair.{u}) :
    (id C).cyclesMap = MixedHodgeMorphism.id C.cycles.hodge := by
  apply MixedHodgeMorphism.linear_ext
  ext x
  rfl

@[simp] theorem cyclesMap_comp (g : Map D E) (f : Map C D) :
    (g.comp f).cyclesMap = g.cyclesMap.comp f.cyclesMap := by
  apply MixedHodgeMorphism.linear_ext
  ext x
  rfl

@[simp] theorem cohomologyMap_id (C : MixedHodgeComplexPair.{u}) :
    (id C).cohomologyMap = MixedHodgeMorphism.id C.cohomology.hodge := by
  apply MixedHodgeMorphism.linear_ext
  ext x
  obtain ⟨a, rfl⟩ := (LinearMap.range C.incoming.linear).mkQ_surjective x
  exact congrArg (fun t => t a) ((id C).cohomologyMap_projection)

@[simp] theorem cohomologyMap_comp (g : Map D E) (f : Map C D) :
    (g.comp f).cohomologyMap = g.cohomologyMap.comp f.cohomologyMap := by
  apply MixedHodgeMorphism.linear_ext
  have hg := g.cohomologyMap_projection
  have hf := f.cohomologyMap_projection
  have hgf := (g.comp f).cohomologyMap_projection
  ext x
  obtain ⟨a, rfl⟩ := (LinearMap.range C.incoming.linear).mkQ_surjective x
  have h : (g.comp f).cohomologyMap.linear.comp C.projection.linear =
      (g.cohomologyMap.linear.comp f.cohomologyMap.linear).comp C.projection.linear := by
    rw [hgf, cyclesMap_comp]
    change E.projection.linear.comp (g.cyclesMap.linear.comp f.cyclesMap.linear) = _
    rw [← LinearMap.comp_assoc, ← hg, LinearMap.comp_assoc,
      ← hf, ← LinearMap.comp_assoc]
  exact congrArg (fun t => t a) h

end Map
end MixedHodgeComplexPair
end CodexAIGC.MixedHodge
