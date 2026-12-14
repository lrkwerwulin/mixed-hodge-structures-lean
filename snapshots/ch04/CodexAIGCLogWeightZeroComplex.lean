import CodexAIGCLogWeightZeroDegree

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.LogWeightZeroComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex
  MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private abbrev weightZero : CochainComplex (ModuleSheaf ℂ X.space) ℤ :=
  logWeightSubcomplex D 0

private abbrev inclusion : weightZero D ⟶ logarithmicDeRham D :=
  (logWeightSubcomplex D 0).arrow

private theorem exists_component (n : ℤ) :
    ∃ e : (holomorphicDeRham X).X n ≅ (weightZero D).X n,
      e.hom ≫ (inclusion D).f n = (ordinaryToLog D).f n := by
  by_cases hn : 0 ≤ n
  · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact LogWeightZeroDegree.exists_iso D p
  have hn' (p : ℕ) : ComplexShape.embeddingUpNat.f p ≠ n := by
    change (p : ℤ) ≠ n
    omega
  have hO : IsZero ((holomorphicDeRham X).X n) :=
    (holomorphicDeRhamNat X).isZero_extend_X ComplexShape.embeddingUpNat n hn'
  have hL : IsZero ((logarithmicDeRham D).X n) :=
    (logarithmicDeRhamNat D).isZero_extend_X ComplexShape.embeddingUpNat n hn'
  let E := HomologicalComplex.eval (ModuleSheaf ℂ X.space) (.up ℤ) n
  letI : Mono ((inclusion D).f n) := inferInstanceAs (Mono (E.map (inclusion D)))
  have hW : IsZero ((weightZero D).X n) := IsZero.of_mono ((inclusion D).f n) hL
  exact ⟨hO.isoZero ≪≫ hW.isoZero.symm, hO.eq_of_src _ _⟩

/-- The original ordinary inclusion identifies the entire ordinary de Rham
complex with the actual zero step of the logarithmic weight filtration. -/
theorem exists_iso : ∃ e : holomorphicDeRham X ≅ weightZero D, e.hom ≫ inclusion D = ordinaryToLog D := by
  choose e he using exists_component D
  let f : holomorphicDeRham X ⟶ weightZero D :=
    { f := fun n => (e n).hom
      comm' := by
        intro i j _
        let E := HomologicalComplex.eval (ModuleSheaf ℂ X.space) (.up ℤ) j
        letI : Mono ((inclusion D).f j) := inferInstanceAs (Mono (E.map (inclusion D)))
        apply (cancel_mono ((inclusion D).f j)).1
        rw [Category.assoc, ← (inclusion D).comm, ← Category.assoc, he i,
          Category.assoc, he j]
        exact (ordinaryToLog D).comm i j }
  letI (n : ℤ) : IsIso (f.f n) := (e n).isIso_hom
  letI : IsIso f := HomologicalComplex.Hom.isIso_of_components f
  refine ⟨asIso f, ?_⟩
  apply HomologicalComplex.hom_ext
  intro n
  exact he n

#print axioms exists_iso

end CodexAIGC.LogWeightZeroComplex
