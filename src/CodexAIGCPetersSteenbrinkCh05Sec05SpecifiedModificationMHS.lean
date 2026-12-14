import CodexAIGCPetersSteenbrinkCh05Sec05ModificationFunctoriality

/-!
# Peters–Steenbrink V, 5.53: the isomorphism specified by fixed MHS data

Every mixed Hodge structure below is a fixed input. The existing
Proposition553MHSGoal supplies an isomorphism in the actual MHS category
whose forward linear map is the prescribed modification pullback. We
choose that isomorphism and prove that the specified map determines it
uniquely. The existing forgetful functor identifies its underlying
isomorphism and hence its inverse with any prescribed rational comparison.

The identity and composition statements use the previously established
canonicalBettiMap laws. They close the MHS comparison hypotheses under
these operations; they do not assert those hypotheses for arbitrary MHS
or construct the canonical geometric mixed Hodge structure.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open CategoryTheory

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

namespace ProperCompactificationModification

variable {U : ComplexVariety} {AU : Analytification U}
  {C D E : AlgebraicCompactification U AU}

/-- Choose an MHS isomorphism with the prescribed forward linear map.
Its existence is supplied by the fixed-structure comparison hypothesis. -/
def specifiedMHSIso
    (f : ProperCompactificationModification C D) (n : ℤ)
    {HC : MixedStructureOnRelative C.boundaryInclusion n}
    {HD : MixedStructureOnRelative D.boundaryInclusion n}
    (h : f.Proposition553MHSGoal n HC HD) :
    compactSupportMixedObject HC ≅ compactSupportMixedObject HD :=
  Classical.choose h

/-- The chosen isomorphism has exactly the specified relative pullback. -/
@[simp] theorem specifiedMHSIso_hom_linear
    (f : ProperCompactificationModification C D) (n : ℤ)
    {HC : MixedStructureOnRelative C.boundaryInclusion n}
    {HD : MixedStructureOnRelative D.boundaryInclusion n}
    (h : f.Proposition553MHSGoal n HC HD) :
    (f.specifiedMHSIso n h).hom.linear = (f.canonicalBettiMap n).hom :=
  Classical.choose_spec h

/-- On the two fixed MHS objects, the forward linear map determines the
MHS isomorphism. No uniqueness of the mixed Hodge structures is asserted. -/
theorem specifiedMHSIso_unique
    (f : ProperCompactificationModification C D) (n : ℤ)
    {HC : MixedStructureOnRelative C.boundaryInclusion n}
    {HD : MixedStructureOnRelative D.boundaryInclusion n}
    (h : f.Proposition553MHSGoal n HC HD)
    (e : compactSupportMixedObject HC ≅ compactSupportMixedObject HD)
    (he : e.hom.linear = (f.canonicalBettiMap n).hom) :
    e = f.specifiedMHSIso n h := by
  apply Iso.ext
  exact fieldMixedHodgeMorphism_ext
    (he.trans (f.specifiedMHSIso_hom_linear n h).symm)

/-- Equal prescribed rational maps give equal chosen isomorphisms on
the same fixed MHS objects, even when their modification data differ. -/
theorem specifiedMHSIso_congr
    (f g : ProperCompactificationModification C D) (n : ℤ)
    {HC : MixedStructureOnRelative C.boundaryInclusion n}
    {HD : MixedStructureOnRelative D.boundaryInclusion n}
    (hf : f.Proposition553MHSGoal n HC HD)
    (hg : g.Proposition553MHSGoal n HC HD)
    (hmap : f.canonicalBettiMap n = g.canonicalBettiMap n) :
    f.specifiedMHSIso n hf = g.specifiedMHSIso n hg := by
  apply Iso.ext
  apply fieldMixedHodgeMorphism_ext
  calc
    (f.specifiedMHSIso n hf).hom.linear = (f.canonicalBettiMap n).hom :=
      f.specifiedMHSIso_hom_linear n hf
    _ = (g.canonicalBettiMap n).hom :=
      congrArg (fun k : compactSupportBetti C n ⟶ compactSupportBetti D n => k.hom) hmap
    _ = (g.specifiedMHSIso n hg).hom.linear :=
      (g.specifiedMHSIso_hom_linear n hg).symm

/-- Forgetting the chosen MHS isomorphism gives any rational isomorphism
whose forward map is the same prescribed modification pullback. -/
theorem specifiedMHSIso_forget_eq
    (f : ProperCompactificationModification C D) (n : ℤ)
    {HC : MixedStructureOnRelative C.boundaryInclusion n}
    {HD : MixedStructureOnRelative D.boundaryInclusion n}
    (h : f.Proposition553MHSGoal n HC HD)
    (e : compactSupportBetti C n ≅ compactSupportBetti D n)
    (he : e.hom = f.canonicalBettiMap n) :
    (FieldMixedHodgeCat.forget (K := ℚ)).mapIso (f.specifiedMHSIso n h) = e := by
  apply Iso.ext
  apply ModuleCat.hom_ext
  change (f.specifiedMHSIso n h).hom.linear = e.hom.hom
  rw [specifiedMHSIso_hom_linear, he]

/-- The inverse linear map is also forced by the same rational comparison;
no independent inverse or compatibility assumption is introduced. -/
theorem specifiedMHSIso_inv_linear
    (f : ProperCompactificationModification C D) (n : ℤ)
    {HC : MixedStructureOnRelative C.boundaryInclusion n}
    {HD : MixedStructureOnRelative D.boundaryInclusion n}
    (h : f.Proposition553MHSGoal n HC HD)
    (e : compactSupportBetti C n ≅ compactSupportBetti D n)
    (he : e.hom = f.canonicalBettiMap n) :
    (f.specifiedMHSIso n h).inv.linear = e.inv.hom := by
  change ((FieldMixedHodgeCat.forget (K := ℚ)).mapIso
    (f.specifiedMHSIso n h)).inv.hom = e.inv.hom
  rw [f.specifiedMHSIso_forget_eq n h e he]

/-- The identity modification is compatible with one fixed MHS because
its prescribed cohomology map is the identity. -/
theorem proposition553MHSGoal_identity
    (C : AlgebraicCompactification U AU) (n : ℤ)
    (HC : MixedStructureOnRelative C.boundaryInclusion n) :
    (identity C).Proposition553MHSGoal n HC HC := by
  refine ⟨Iso.refl (compactSupportMixedObject HC), ?_⟩
  rw [canonicalBettiMap_identity]
  ext x
  rfl

/-- If both successive prescribed pullbacks are isomorphisms for the
fixed MHS, their composite is one for the fixed endpoint structures. -/
theorem proposition553MHSGoal_comp
    (f : ProperCompactificationModification C D)
    (g : ProperCompactificationModification D E) (n : ℤ)
    {HC : MixedStructureOnRelative C.boundaryInclusion n}
    {HD : MixedStructureOnRelative D.boundaryInclusion n}
    {HE : MixedStructureOnRelative E.boundaryInclusion n}
    (hf : f.Proposition553MHSGoal n HC HD)
    (hg : g.Proposition553MHSGoal n HD HE) :
    (f.comp g).Proposition553MHSGoal n HC HE := by
  obtain ⟨ef, hef⟩ := hf
  obtain ⟨eg, heg⟩ := hg
  refine ⟨ef ≪≫ eg, ?_⟩
  change eg.hom.linear.comp ef.hom.linear = ((f.comp g).canonicalBettiMap n).hom
  rw [hef, heg, canonicalBettiMap_comp]
  ext x
  rfl

/-- Any choice satisfying the identity comparison is the identity MHS
isomorphism on the one fixed structure. -/
@[simp] theorem specifiedMHSIso_identity
    (C : AlgebraicCompactification U AU) (n : ℤ)
    (HC : MixedStructureOnRelative C.boundaryInclusion n)
    (h : (identity C).Proposition553MHSGoal n HC HC) :
    (identity C).specifiedMHSIso n h = Iso.refl (compactSupportMixedObject HC) := by
  symm
  apply (identity C).specifiedMHSIso_unique n h
  rw [canonicalBettiMap_identity]
  ext x
  rfl

/-- The chosen MHS comparisons obey the same order as the actual
cohomology pullbacks: C to D and then D to E. The composite hypothesis may
be the one supplied by proposition553MHSGoal_comp or any proof of it. -/
theorem specifiedMHSIso_comp
    (f : ProperCompactificationModification C D)
    (g : ProperCompactificationModification D E) (n : ℤ)
    {HC : MixedStructureOnRelative C.boundaryInclusion n}
    {HD : MixedStructureOnRelative D.boundaryInclusion n}
    {HE : MixedStructureOnRelative E.boundaryInclusion n}
    (hf : f.Proposition553MHSGoal n HC HD)
    (hg : g.Proposition553MHSGoal n HD HE)
    (hfg : (f.comp g).Proposition553MHSGoal n HC HE) :
    (f.comp g).specifiedMHSIso n hfg =
      f.specifiedMHSIso n hf ≪≫ g.specifiedMHSIso n hg := by
  symm
  apply (f.comp g).specifiedMHSIso_unique n hfg
  change (g.specifiedMHSIso n hg).hom.linear.comp
    (f.specifiedMHSIso n hf).hom.linear = ((f.comp g).canonicalBettiMap n).hom
  rw [specifiedMHSIso_hom_linear, specifiedMHSIso_hom_linear,
    canonicalBettiMap_comp]
  ext x
  rfl

end ProperCompactificationModification
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
