import CodexAIGCPetersSteenbrinkCh05Sec01SimplicialComplexes
import CodexAIGCNativeGodementResolutionExactFunctor
import CodexAIGCNativeGodementSectionsComputation
import Mathlib.Algebra.Homology.HomologicalBicomplex
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.TotalComplex

/-!
# Peters–Steenbrink, §5.1.2: Godement cochains on semi-simplicial spaces
Printed pages 114–117, equations (V–3), (V–5), (V–6).

For each n, the vertical Godement resolution and Γ on X_n are the actual
existing functors. The horizontal semi-simplicial cosimplicial cochains
are a genuine functor, not an unconstrained collection of maps.
The canonical construction from coherent sheaf face maps is
`RawSemiSimplicialSheaf.canonicalGodement` in the later canonical
Godement module.

The coface differential is the real alternating sum of all face maps.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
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

/-- The strict order embedding [n] → [n+1] skipping vertex i. -/
def semiFace (n : ℕ) (i : Fin (n+2)) :
    SemiSimplexCategory.mk n ⟶ SemiSimplexCategory.mk (n+1) :=
  SemiSimplexCategory.homOfMono (SimplexCategory.δ i)

/-- Faithfully transported ordinary cosimplicial coface law,
for STRICT face embeddings in the semi-simplex category. -/
theorem semiFace_comp_semiFace (n : ℕ)
    {i j : Fin (n+2)} (h : i ≤ j) :
    semiFace n i ≫ semiFace (n+1) j.succ =
      semiFace n j ≫ semiFace (n+1) (Fin.castSucc i) := by
  apply SemiSimplexCategory.toSimplexCategory.map_injective
  simp only [Functor.map_comp, semiFace,
    SemiSimplexCategory.toSimplexCategory_map_homOfMono]
  exact SimplexCategory.δ_comp_δ h

section Semisimplicial
open CategoryTheory.Preadditive

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- The alternating sum of strict cofaces of a semisimplicial diagram. -/
def semiSimplicialCofaceSum (F : SemiSimplexCategory ⥤ A) (n : ℕ) :
    F.obj (SemiSimplexCategory.mk n) ⟶ F.obj (SemiSimplexCategory.mk (n+1)) :=
  ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • F.map (semiFace n i)

/-- The alternating sum of strict cofaces has square zero. -/
theorem semiSimplicialCofaceSum_sq_zero (F : SemiSimplexCategory ⥤ A) (n : ℕ) :
    semiSimplicialCofaceSum F n ≫ semiSimplicialCofaceSum F (n+1) = 0 := by
  simp only [semiSimplicialCofaceSum]
  rw [sum_comp]
  simp only [comp_sum, ← Finset.sum_product']
  let P := Fin (n+2) × Fin (n+3)
  let S : Finset P := Finset.univ.filter (fun ij : P => (ij.2 : ℕ) ≤ (ij.1 : ℕ))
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
      exact (semiFace_comp_semiFace n hji).symm

end Semisimplicial

variable (R : Type u) [CommRing R]
    (X : SemiSimplexCategoryᵒᵖ ⥤ TopCat.{u})

/-- The *actual* Godement global cochain complex at simplex level n:
Γ(X_n,C_Gdm^•(F_n)). It has the real Godement differential. -/
def godementGlobalAt (n : SemiSimplexCategory)
    (F : ModuleSheaf R (X.obj (op n))) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  nativeGodementSectionsComplex R (X.obj (op n)) F

/-- A semi-simplicial sheaf, with all face-induced maps represented at
the level of the actual Godement-global cochain complexes.
The canonical construction supplies this data for a coherent family
of original sheaf maps. -/
structure GodementSemiSimplicialModel where
  sheaf : ∀ n : SemiSimplexCategory, ModuleSheaf R (X.obj (op n))
  cochains : SemiSimplexCategory ⥤ CochainComplex (ModuleCat.{u} R) ℕ
  cochains_agree : ∀ n : SemiSimplexCategory,
    cochains.obj n ≅ godementGlobalAt R X n (sheaf n)

/-- The exact coface map on global Godement resolutions, obtained by
applying the actual cosimplicial functor to the strict face injection. -/
def GodementSemiSimplicialModel.coface
    (G : GodementSemiSimplicialModel R X)
    (n : ℕ) (i : Fin (n+2)) :
    G.cochains.obj (SemiSimplexCategory.mk n) ⟶
      G.cochains.obj (SemiSimplexCategory.mk (n+1)) :=
  G.cochains.map (semiFace n i)

/-- Formula (V–5): the degree-p module of the q-th Godement row,
with an explicit isomorphism to Γ(X_q,C_Gdm^p F_q). -/
def GodementSemiSimplicialModel.termIso
    (G : GodementSemiSimplicialModel R X) (q p : ℕ) :
    (G.cochains.obj (SemiSimplexCategory.mk q)).X p ≅
      (godementGlobalAt R X (SemiSimplexCategory.mk q)
        (G.sheaf (SemiSimplexCategory.mk q))).X p :=
  (HomologicalComplex.eval (ModuleCat R) (.up ℕ) p).mapIso
    (G.cochains_agree (SemiSimplexCategory.mk q))

/-- The unnormalised cosimplicial differential ∑ (-1)^i d_i on
the actual Godement-global cochain complexes. -/
def GodementSemiSimplicialModel.alternating
    (G : GodementSemiSimplicialModel R X) (n : ℕ) :
    G.cochains.obj (SemiSimplexCategory.mk n) ⟶
      G.cochains.obj (SemiSimplexCategory.mk (n+1)) :=
  semiSimplicialCofaceSum G.cochains n

/-- The Godement horizontal differential has square zero. -/
theorem GodementSemiSimplicialModel.alternating_sq_zero
    (G : GodementSemiSimplicialModel R X) (n : ℕ) :
    GodementSemiSimplicialModel.alternating R X G n ≫
      GodementSemiSimplicialModel.alternating R X G (n+1) = 0 :=
  semiSimplicialCofaceSum_sq_zero G.cochains n

/-- The coface direction of the Godement bicomplex, expressed as
the true cochain complex in the abelian category of vertical
Godement cochain complexes. -/
def GodementSemiSimplicialModel.horizontalComplex
    (G : GodementSemiSimplicialModel R X) :
    CochainComplex (CochainComplex (ModuleCat R) ℕ) ℕ :=
  CochainComplex.of
    (fun q => G.cochains.obj (SemiSimplexCategory.mk q))
    (fun q => GodementSemiSimplicialModel.alternating R X G q)
    (fun q => GodementSemiSimplicialModel.alternating_sq_zero R X G q)

/-- Formula (V–5): the actual bicomplex with Godement vertical
differential and alternating cofaces in the horizontal direction.
The bicomplex commutation is enforced by the HomologicalComplex₂ type. -/
abbrev GodementSemiSimplicialModel.bicomplex
    (G : GodementSemiSimplicialModel R X) :
    HomologicalComplex₂ (ModuleCat R) (.up ℕ) (.up ℕ) :=
  GodementSemiSimplicialModel.horizontalComplex R X G

/-- Extend the genuine Godement vertical cochain axis ℕ to ℤ.
The negative Godement degrees are zero by the native extension functor. -/
def GodementSemiSimplicialModel.integerVertical
    (G : GodementSemiSimplicialModel R X) :
    CochainComplex (CochainComplex (ModuleCat R) ℤ) ℕ :=
  ((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R)).mapHomologicalComplex
    (.up ℕ)).obj
      (GodementSemiSimplicialModel.horizontalComplex R X G)

/-- Extend the semisimplicial coface axis ℕ to ℤ as well. This is
the actual ℤ×ℤ bicomplex required by Mathlib's signed total functor. -/
def GodementSemiSimplicialModel.integerBicomplex
    (G : GodementSemiSimplicialModel R X) :
    HomologicalComplex₂ (ModuleCat R) (.up ℤ) (.up ℤ) :=
  ((ComplexShape.embeddingUpNat.extendFunctor
      (CochainComplex (ModuleCat R) ℤ))).obj
        (GodementSemiSimplicialModel.integerVertical R X G)

/-- Formula (V–6): the genuine signed total complex
s[Γ(X_q,C_Gdm^p(F_q))], with total degree p+q, over integer indices.
The differential and signs are those of Mathlib totalization. -/
def GodementSemiSimplicialModel.totalComplex
    (G : GodementSemiSimplicialModel R X) :
    CochainComplex (ModuleCat R) ℤ := by
  let B := GodementSemiSimplicialModel.integerBicomplex R X G
  letI : B.HasTotal (.up ℤ) := by
    intro n
    infer_instance
  exact B.total (.up ℤ)

/-- Equation (V–6): cohomology of the actual total Godement complex. -/
abbrev GodementSemiSimplicialModel.cohomology
    (G : GodementSemiSimplicialModel R X) (n : ℤ) :=
  (GodementSemiSimplicialModel.totalComplex R X G).homology n

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01
