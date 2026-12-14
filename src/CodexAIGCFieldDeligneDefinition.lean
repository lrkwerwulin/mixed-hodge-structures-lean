import CodexAIGCFieldComplexification

/-!
# The Deligne subspaces (Chapter 3, Lemma-Definition 3.4)

The formula and its functoriality are formalized here. Their direct sum,
projection isomorphisms and triangular conjugation remain separate theorems.
The natural number index `j` denotes the book's summation index `j + 2`.
-/

noncomputable section

namespace CodexAIGC.MixedHodge

open FieldComplexification

variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
variable {V V' : Type*}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']

namespace FieldMixedHodgeStructure

/-- The terms below weight `p+q-1` in the Deligne formula. -/
def deligneLower (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    Submodule ℂ (Carrier (K:=K) V) :=
  ⨆ j : ℕ, conjSubmodule (H.hodge.step (q - (j : ℤ) - 1)) ⊓
    H.weight.fieldComplexify.step (p + q - (j : ℤ) - 2)

def deligneEnvelope (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    Submodule ℂ (Carrier (K:=K) V) :=
  (conjSubmodule (H.hodge.step q) ⊓ H.weight.fieldComplexify.step (p + q)) ⊔
    H.deligneLower p q

/-- Deligne's actual `I^(p,q)`, defined in the original complexification. -/
def deligneComponent (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    Submodule ℂ (Carrier (K:=K) V) :=
  H.hodge.step p ⊓ H.weight.fieldComplexify.step (p + q) ⊓ H.deligneEnvelope p q

theorem deligneComponent_le_hodge (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    H.deligneComponent p q ≤ H.hodge.step p := inf_le_left.trans inf_le_left

theorem deligneComponent_le_weight (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    H.deligneComponent p q ≤ H.weight.fieldComplexify.step (p + q) :=
  inf_le_left.trans inf_le_right

/-- Every correction term lies at least two weights below the leading weight. -/
theorem deligneLower_le_weight (H : FieldMixedHodgeStructure K V) (p q : ℤ) :
    H.deligneLower p q ≤ H.weight.fieldComplexify.step (p + q - 2) := by
  apply iSup_le
  intro j
  exact inf_le_right.trans (H.weight.fieldComplexify.monotone (by omega))

end FieldMixedHodgeStructure

namespace FieldMixedHodgeMorphism

variable {H : FieldMixedHodgeStructure K V} {H' : FieldMixedHodgeStructure K V'}

theorem weight_complex_map_le (f : FieldMixedHodgeMorphism H H') (n : ℤ) :
    (H.weight.fieldComplexify.step n).map (f.linear.baseChange ℂ) ≤
      H'.weight.fieldComplexify.step n := by
  have h := Submodule.baseChange_mono ℂ (f.weight_preserves n)
  simpa only [IncreasingFiltration.fieldComplexify_step, baseChange_map] using h

theorem conj_hodge_map_le (f : FieldMixedHodgeMorphism H H') (p : ℤ) :
    (conjSubmodule (H.hodge.step p)).map (f.linear.baseChange ℂ) ≤
      conjSubmodule (H'.hodge.step p) := by
  rw [← conjSubmodule_map]
  exact Submodule.map_mono (f.hodge_preserves p)

theorem deligneLower_map_le (f : FieldMixedHodgeMorphism H H') (p q : ℤ) :
    (H.deligneLower p q).map (f.linear.baseChange ℂ) ≤ H'.deligneLower p q := by
  unfold FieldMixedHodgeStructure.deligneLower
  rw [Submodule.map_iSup]
  apply iSup_mono
  intro j
  exact (Submodule.map_inf_le _).trans
    (inf_le_inf (f.conj_hodge_map_le _) (f.weight_complex_map_le _))

theorem deligneEnvelope_map_le (f : FieldMixedHodgeMorphism H H') (p q : ℤ) :
    (H.deligneEnvelope p q).map (f.linear.baseChange ℂ) ≤ H'.deligneEnvelope p q := by
  unfold FieldMixedHodgeStructure.deligneEnvelope
  rw [Submodule.map_sup]
  apply sup_le_sup
  · exact (Submodule.map_inf_le _).trans
      (inf_le_inf (f.conj_hodge_map_le q) (f.weight_complex_map_le (p + q)))
  · exact f.deligneLower_map_le p q

/-- Preservation follows from the explicit formula; no splitting hypothesis is used. -/
theorem deligneComponent_map_le (f : FieldMixedHodgeMorphism H H') (p q : ℤ) :
    (H.deligneComponent p q).map (f.linear.baseChange ℂ) ≤
      H'.deligneComponent p q := by
  unfold FieldMixedHodgeStructure.deligneComponent
  apply (Submodule.map_inf_le _).trans
  apply inf_le_inf
  · exact (Submodule.map_inf_le _).trans
      (inf_le_inf (f.hodge_preserves p) (f.weight_complex_map_le (p + q)))
  · exact f.deligneEnvelope_map_le p q

end FieldMixedHodgeMorphism

end CodexAIGC.MixedHodge
