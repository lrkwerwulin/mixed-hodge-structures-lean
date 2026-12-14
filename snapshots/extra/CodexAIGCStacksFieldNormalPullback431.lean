import CodexAIGCStacksNormalMorphismCore431
import CodexAIGCStacksEtaleNeighborhood431
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
SPDX-License-Identifier: Apache-2.0

The actual field-base-change normality needed by the complete original057J
neighbourhood construction. For the original category morphism phi, its
actual RingHom supplies the scalar action on the original field K. Each
point of the canonical pullback satisfies the original038M stalk test.
The same stalk's normal-ring condition gives a domain and integral closure,
so the same pullback scheme is normal. The canonical map is then rewritten
to the actual phi; no new normality, tensor theorem or scalar-compatibility
premise is introduced.

The second full mathematical statement is exactly the original private
normal-pullback lemma from NormalMorphismIrreducibleOpen, made public for
reuse. Its proof uses the actual field-base-change producer just established
and retains the original residue-field factorization, opens and four
categorical pullback comparisons. The original general06DG theorem is not
an input to this source. No hypothesis is substituted for a desired result.

This is source-only work. The geometric-normal definition/API parent still
needs independent review before a source freeze; Lean/native checks are
pending. This does not discharge055W or claim full057J/057K or Ch04.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The original geometric-normal stalk test implies normality after the
actual field morphism phi; the scalar map is constructed from phi itself. -/
theorem isNormal_pullback_specMap_of_isGeometricallyNormal
    {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (hf : IsGeometricallyNormal f) :
    IsNormal (pullback f (Spec.map φ) : Scheme.{u}) := by
  letI : Algebra k K := φ.hom.toAlgebra
  have hφ : CommRingCat.ofHom (algebraMap k K) = φ := by
    apply CommRingCat.hom_ext
    exact RingHom.algebraMap_toAlgebra φ.hom
  have hcanon : IsNormal
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}) := by
    refine (isNormal_iff_stalk_normal _).2 ?_
    intro z
    have hn : IsNormalRing
        ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).presheaf.stalk z) :=
      hf ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base z) K z rfl
    obtain ⟨hd, hic⟩ := hn.of_isLocalRing
    exact ⟨hd, hic⟩
  simpa only [hφ] using hcanon

/-- The base change along a `K`-point of the source of an elementary étale neighbourhood of an
open in a normal family is normal. -/
theorem isNormal_pullback_of_isNormal_hom {Y S : Scheme.{u}} (h : Y ⟶ S)
    (hnormal : Scheme.Hom.IsNormal h) (s : S) (U : EtaleNeighborhood S s)
    (V : (pullback h U.toBase).Opens) (K : Type u) [Field K]
    (q : Spec (.of K) ⟶ U.scheme) :
    IsNormal (pullback (V.ι ≫ pullback.snd h U.toBase) q : Scheme.{u}) := by
  obtain ⟨⟨s₀, φ⟩, hqS⟩ :=
    (Scheme.SpecToEquivOfField K S).symm.surjective (q ≫ U.toBase)
  have hqS' : Spec.map φ ≫ S.fromSpecResidueField s₀ = q ≫ U.toBase := by
    simpa [Scheme.SpecToEquivOfField] using hqS
  have hKnormal : IsNormal (Spec (.of K)) := isNormal_spec_of_isIntegrallyClosed K
  have hfibre : IsNormal
      (pullback (h.fiberToSpecResidueField s₀) (Spec.map φ) : Scheme.{u}) :=
    isNormal_pullback_specMap_of_isGeometricallyNormal (h.fiberToSpecResidueField s₀) φ
      (hnormal.isGeometricallyNormal_fiber s₀)
  have hbase : IsNormal (pullback (pullback.snd h U.toBase) q : Scheme.{u}) := by
    have e₁ := pullbackLeftPullbackSndIso h (S.fromSpecResidueField s₀) (Spec.map φ)
    have e₂ : pullback h (Spec.map φ ≫ S.fromSpecResidueField s₀) ≅
        pullback h (q ≫ U.toBase) :=
      pullback.congrHom (f₁ := h) (f₂ := h) (g₁ := Spec.map φ ≫ S.fromSpecResidueField s₀)
        (g₂ := q ≫ U.toBase) rfl hqS'
    have e₃ := pullbackLeftPullbackSndIso h U.toBase q
    have : IsNormal
        (pullback (pullback.snd h (S.fromSpecResidueField s₀)) (Spec.map φ) : Scheme.{u}) :=
      hfibre
    exact isNormal_of_iso (e₃ ≪≫ e₂.symm ≪≫ e₁.symm)
  have e₄ := pullbackRightPullbackFstIso (pullback.snd h U.toBase) q V.ι
  have : IsNormal (pullback V.ι (pullback.fst (pullback.snd h U.toBase) q) : Scheme.{u}) := by
    have : IsOpenImmersion
        (pullback.snd V.ι (pullback.fst (pullback.snd h U.toBase) q)) :=
      MorphismProperty.pullback_snd V.ι _ inferInstance
    exact isNormal_of_isOpenImmersion
      (pullback.snd V.ι (pullback.fst (pullback.snd h U.toBase) q))
  exact isNormal_of_iso e₄.symm

end AlgebraicGeometry

#print axioms AlgebraicGeometry.isNormal_pullback_specMap_of_isGeometricallyNormal
#print axioms AlgebraicGeometry.isNormal_pullback_of_isNormal_hom
