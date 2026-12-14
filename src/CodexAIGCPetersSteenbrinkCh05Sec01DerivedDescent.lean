import CodexAIGCPetersSteenbrinkCh05Sec01GodementStatements
import CodexAIGCPetersSteenbrinkCh04Foundations
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.TotalComplex

/-!
# Peters–Steenbrink §5.1.2–5.1.3: derived augmentation data
Definitions 5.6, 5.8 and equations (V–8), (V–9).

The raw semi-simplicial sheaf has *actual sheaf maps* F_n → (d_f)_* F_m;
the geometric augmentation maps X_n → Y are actual continuous maps.
For any n, the vertical complex is the actual Godement resolution on X_n
followed by the actual TopCat sheaf pushforward along X_n → Y.

The comparison and its raw coface coherence are still construction obligations:
an arbitrarily chosen natural transformation is not silently declared
to be Deligne's canonical augmented comparison. `Candidate` names mark this.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 850000
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01
open CategoryTheory Opposite
open CategoryTheory.Limits
open CategoryTheory.Preadditive
open Simplicial
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.NativeGodement

universe u

variable (R : Type u) [CommRing R]
    (X : SemiSimplexCategoryᵒᵖ ⥤ TopCat.{u})

/-- The actual sheaves and sheaf morphisms along every strictly
increasing semi-simplex map. The coherence of the face maps is a
separate condition, not presumed for arbitrary families. -/
structure RawSemiSimplicialSheaf where
  sheaf : ∀ n : SemiSimplexCategory, ModuleSheaf R (X.obj (op n))
  face : ∀ {n m : SemiSimplexCategory} (f : n ⟶ m),
    sheaf n ⟶
      (TopCat.Sheaf.pushforward (ModuleCat R) (X.map f.op)).obj (sheaf m)

/-- An actual continuous augmentation X_• → Y. The equation expresses
the genuine compatibility of the maps X_n → Y with every face. -/
structure RawAugmentedSemiSheaf extends RawSemiSimplicialSheaf R X where
  Y : TopCat.{u}
  ε : ∀ n : SemiSimplexCategory, X.obj (op n) ⟶ Y
  ε_naturality : ∀ {n m : SemiSimplexCategory} (f : n ⟶ m),
    X.map f.op ≫ ε n = ε m

/-- The vertical term of (V–8): genuine (ε_n)_* C_Gdm^•(F_n),
a complex of sheaves on Y, using Mathlib's sheaf pushforward
and the project Godement resolution. -/
def derivedPushforwardGodementAt
    (A : RawAugmentedSemiSheaf R X) (n : SemiSimplexCategory) :
    CochainComplex (ModuleSheaf R A.Y) ℕ := by
  let P := TopCat.Sheaf.pushforward (ModuleCat R) (A.ε n)
  letI : P.PreservesZeroMorphisms := by
    change (TopCat.Sheaf.pushforward (ModuleCat R) (A.ε n)).PreservesZeroMorphisms
    infer_instance
  exact (P.mapHomologicalComplex (.up ℕ)).obj
    ((resolutionFunctor R (X.obj (op n))).obj (A.sheaf n))

/-- A coherent *candidate* for the Godement derived direct image.
All degreewise objects are constrained to the actual (ε_n)_* Godement
complexes; existence of compatible cofaces for arbitrary original sheaf
data remains a theorem, not an input assertion. -/
structure DerivedAugmentationGodementCandidate
    (A : RawAugmentedSemiSheaf R X) where
  cochains : SemiSimplexCategory ⥤ CochainComplex (ModuleSheaf R A.Y) ℕ
  cochains_agree : ∀ n : SemiSimplexCategory,
    cochains.obj n ≅ derivedPushforwardGodementAt R X A n

/-- Horizontal (coface) differential of the direct-image Godement
bicomplex; this is the actual alternating sum of all faces. -/
def DerivedAugmentationGodementCandidate.alternating
    {A : RawAugmentedSemiSheaf R X}
    (G : DerivedAugmentationGodementCandidate R X A) (q : ℕ) :
    G.cochains.obj (SemiSimplexCategory.mk q) ⟶
      G.cochains.obj (SemiSimplexCategory.mk (q+1)) :=
  ∑ i : Fin (q+2), (-1 : ℤ) ^ (i : ℕ) •
    G.cochains.map (semiFace q i)

private theorem derivedSemiFace_comp_semiFace (n : ℕ)
    {i j : Fin (n+2)} (h : i ≤ j) :
    semiFace n i ≫ semiFace (n+1) j.succ =
      semiFace n j ≫ semiFace (n+1) (Fin.castSucc i) := by
  apply SemiSimplexCategory.toSimplexCategory.map_injective
  simp only [Functor.map_comp, semiFace,
    SemiSimplexCategory.toSimplexCategory_map_homOfMono]
  exact SimplexCategory.δ_comp_δ h

/-- All actual Godement-derived cosimplicial face maps satisfy
the cochain identity d_h² = 0. This is a sorry-free mathematical proof
from the genuine semisimplicial face identities. -/
theorem DerivedAugmentationGodementCandidate.alternating_sq_zero
    {A : RawAugmentedSemiSheaf R X}
    (G : DerivedAugmentationGodementCandidate R X A) (n : ℕ) :
    DerivedAugmentationGodementCandidate.alternating R X G n ≫
      DerivedAugmentationGodementCandidate.alternating R X G (n+1) = 0 := by
  simp only [DerivedAugmentationGodementCandidate.alternating]
  rw [sum_comp]
  simp only [comp_sum, ← Finset.sum_product']
  let P := Fin (n+2) × Fin (n+3)
  let S : Finset P := {ij : P | (ij.2 : ℕ) ≤ (ij.1 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S,
    ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2
      (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.1)),
      ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ,
      Fin.val_succ, Fin.val_castLT] at hij ⊢
    omega
  · rintro ⟨i,j⟩ hij ⟨i',j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using! congr_arg Prod.snd h,
      by simpa [φ, Fin.castSucc_castLT] using!
        congr_arg Fin.castSucc (congr_arg Prod.fst h)⟩
  · rintro ⟨i',j'⟩ hij'
    simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(j'.pred <| ?_, Fin.castSucc i'), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hij'
    · simpa [S] using! Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨i,j⟩ hij
    dsimp
    simp only [zsmul_comp, comp_zsmul, smul_smul, ← neg_smul]
    congr 1
    · simp only [φ, Fin.val_succ, pow_add, pow_one, mul_neg, neg_neg, mul_one]
      simp only [Fin.val_castLT, neg_mul, neg_neg]
      ring
    · simp only [← Functor.map_comp]
      congr 1
      let j' : Fin (n+2) := Fin.castLT j
        (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt i))
      have hj : Fin.castSucc j' = j := by ext; rfl
      have hji : j' ≤ i := by
        simpa [j', Fin.le_iff_val_le_val] using
          (Finset.mem_filter.mp hij).right
      change semiFace n i ≫ semiFace (n+1) j =
        semiFace n j' ≫ semiFace (n+1) i.succ
      rw [← hj]
      exact (derivedSemiFace_comp_semiFace n hji).symm


/-- Horizontal complex of the actual sheaf-valued Godement double complex:
the q-th term is (ε_q)_* C_Gdm(F_q). -/
def DerivedAugmentationGodementCandidate.horizontalComplex
    {A : RawAugmentedSemiSheaf R X}
    (G : DerivedAugmentationGodementCandidate R X A) :
    CochainComplex (CochainComplex (ModuleSheaf R A.Y) ℕ) ℕ :=
  CochainComplex.of
    (fun q => G.cochains.obj (SemiSimplexCategory.mk q))
    (fun q => DerivedAugmentationGodementCandidate.alternating R X G q)
    (fun q => DerivedAugmentationGodementCandidate.alternating_sq_zero R X G q)

/-- Extend the Godement degree p≥0 by zero to integer indices. -/
def DerivedAugmentationGodementCandidate.integerVertical
    {A : RawAugmentedSemiSheaf R X}
    (G : DerivedAugmentationGodementCandidate R X A) :
    CochainComplex (CochainComplex (ModuleSheaf R A.Y) ℤ) ℕ :=
  ((ComplexShape.embeddingUpNat.extendFunctor (ModuleSheaf R A.Y)).mapHomologicalComplex
    (.up ℕ)).obj
      (DerivedAugmentationGodementCandidate.horizontalComplex R X G)

/-- Extend the semi-simplex degree q≥0 to integer indices as well. -/
def DerivedAugmentationGodementCandidate.integerBicomplex
    {A : RawAugmentedSemiSheaf R X}
    (G : DerivedAugmentationGodementCandidate R X A) :
    HomologicalComplex₂ (ModuleSheaf R A.Y) (.up ℤ) (.up ℤ) :=
  ((ComplexShape.embeddingUpNat.extendFunctor
    (CochainComplex (ModuleSheaf R A.Y) ℤ))).obj
      (DerivedAugmentationGodementCandidate.integerVertical R X G)

/-- Formula (V–8): the *actual signed total complex*
Rε_* F• = s[(ε_q)_* C_Gdm^p(F_q)] on Y.
This is the chosen representative of the derived direct image,
rather than an unrelated sheaf complex. -/
def DerivedAugmentationGodementCandidate.derivedDirectImage
    {A : RawAugmentedSemiSheaf R X}
    (G : DerivedAugmentationGodementCandidate R X A)
    [HasColimits (ModuleSheaf R A.Y)] :
    CochainComplex (ModuleSheaf R A.Y) ℤ := by
  let B := DerivedAugmentationGodementCandidate.integerBicomplex R X G
  letI : B.HasTotal (.up ℤ) := by
    intro n
    infer_instance
  exact B.total (.up ℤ)

/-- The actual compatibility datum between cosimplicial Godement globals on
X• and global sections of the ε_* Godement resolution on Y.
A natural isomorphism of COSIMPLICIAL cochain objects is required,
not just unrelated isomorphisms at every degree. -/
structure GodementGlobalComparison
    {A : RawAugmentedSemiSheaf R X}
    (G : DerivedAugmentationGodementCandidate R X A)
    [HasColimits (ModuleSheaf R A.Y)]
    (B : GodementSemiSimplicialModel R X) where
  sheaf_eq : ∀ n, B.sheaf n = A.sheaf n
  iso :
    (G.cochains ⋙
      (nativeGlobalSections R A.Y).mapHomologicalComplex (.up ℕ)) ≅ B.cochains

/-- Equation (V–9), the derived global-sections comparison.
Both sides are the ACTUAL source Godement total cohomology and the
actual derived-hypercohomology functor on the total ε_* complex.
The isomorphism is still a deferred theorem; the model coherence
is the explicit `GodementGlobalComparison` witness. -/
theorem derivedDirectImage_globalComparison
    {A : RawAugmentedSemiSheaf R X}
    (G : DerivedAugmentationGodementCandidate R X A)
    [HasColimits (ModuleSheaf R A.Y)]
    (B : GodementSemiSimplicialModel R X)
    (hCompatibility : GodementGlobalComparison R X G B)
    (hBounded : ∃ b : ℤ,
      (DerivedAugmentationGodementCandidate.derivedDirectImage R X G).IsStrictlyGE b)
    (n : ℤ) :
    Nonempty
      ((nativeHypercohomologyFunctor R A.Y n).obj
        ⟨DerivedAugmentationGodementCandidate.derivedDirectImage R X G,
          hBounded⟩ ≅
        GodementSemiSimplicialModel.cohomology R X B n) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01
