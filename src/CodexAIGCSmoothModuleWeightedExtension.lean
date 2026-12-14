import CodexAIGCManifoldSmoothFunctionFormSheaf
import CodexAIGCSheafSupportExtension
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A smooth function supported in an open set turns a local module
section into a section extendible by zero. The extension is constructed
by the genuine sheaf condition of the underlying additive sheaf. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Topology
open CategoryTheory TopCat TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

def smoothFunctionOnOpen (U : Opens M) (φ : SmoothFunction (M := M) I) :
    (smoothFunctionRingSheaf (M := M) I).obj.obj (op U) :=
  ⟨fun x => φ (x : M), φ.contMDiff.comp contMDiff_subtype_val⟩

omit [IsManifold I ∞ M] in
theorem exists_smooth_weighted_extension
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I))
    (U : Opens M) (φ : SmoothFunction (M := M) I)
    (hsupport : tsupport (φ : M → ℝ) ⊆ (U : Set M))
    (s : A.val.obj (op U)) :
    ∃ t : A.val.obj (op (⊤ : Opens M)),
      A.val.map (homOfLE (le_top : U ≤ ⊤)).op t =
        smoothFunctionOnOpen I U φ • s ∧
      A.val.map (homOfLE (le_top :
        (⟨(tsupport (φ : M → ℝ))ᶜ,(isClosed_tsupport (φ : M → ℝ)).isOpen_compl⟩ : Opens M) ≤ ⊤)).op t = 0 := by
  let V : Opens M := ⟨(tsupport (φ : M → ℝ))ᶜ,(isClosed_tsupport (φ : M → ℝ)).isOpen_compl⟩
  have hcover : (⊤ : Opens M) ≤ U ⊔ V := by
    intro x _
    by_cases hx : x ∈ tsupport (φ : M → ℝ)
    · exact Or.inl (hsupport hx)
    · exact Or.inr hx
  have hφ : (smoothFunctionRingSheaf (M := M) I).obj.map
      (Opens.infLELeft U V).op (smoothFunctionOnOpen I U φ) = 0 := by
    apply Subtype.ext
    funext x
    change φ (x : M) = 0
    by_contra hx
    exact x.property.2 (subset_tsupport (φ : M → ℝ) hx)
  have hz : A.val.map (Opens.infLELeft U V).op
      (smoothFunctionOnOpen I U φ • s) = 0 := by
    rw [A.val.map_smul,hφ,zero_smul]
  let FA : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of M) :=
    (SheafOfModules.toSheaf (smoothFunctionRingSheaf I)).obj A
  have hzFA : FA.obj.map (Opens.infLELeft U V).op
      (show FA.obj.obj (op U) from smoothFunctionOnOpen I U φ • s) = 0 := hz
  exact SheafSupportExtension.exists_extension_by_zero (X := TopCat.of M) FA
    U V ⊤ le_top le_top hcover
    (show FA.obj.obj (op U) from smoothFunctionOnOpen I U φ • s) hzFA

omit [IsManifold I ∞ M] in
theorem smoothModuleHom_restriction
    {A B : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)} (f : A ⟶ B)
    {U V : Opens M} (h : U ≤ V) (s : A.val.obj (op V)) :
    f.val.app (op U) (A.val.map (homOfLE h).op s) =
      B.val.map (homOfLE h).op (f.val.app (op V) s) := by
  exact CategoryTheory.congr_fun (f.val.naturality (homOfLE h).op) s

omit [IsManifold I ∞ M] in
theorem exists_smooth_weighted_lift
    {A B : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)} (f : A ⟶ B)
    (y : B.val.obj (op (⊤ : Opens M))) (U : Opens M)
    (φ : SmoothFunction (M := M) I)
    (hsupport : tsupport (φ : M → ℝ) ⊆ (U : Set M))
    (s : A.val.obj (op U))
    (hlift : f.val.app (op U) s = B.val.map (homOfLE (le_top : U ≤ ⊤)).op y) :
    ∃ t : A.val.obj (op (⊤ : Opens M)),
      f.val.app (op ⊤) t = smoothFunctionOnOpen I ⊤ φ • y ∧
      A.val.map (homOfLE (le_top :
        (⟨(tsupport (φ : M → ℝ))ᶜ,(isClosed_tsupport (φ : M → ℝ)).isOpen_compl⟩ : Opens M) ≤ ⊤)).op t = 0 := by
  let V : Opens M := ⟨(tsupport (φ : M → ℝ))ᶜ,(isClosed_tsupport (φ : M → ℝ)).isOpen_compl⟩
  obtain ⟨t,htU,htV⟩ := exists_smooth_weighted_extension I A U φ hsupport s
  refine ⟨t,?_,htV⟩
  let FB : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of M) :=
    (SheafOfModules.toSheaf (smoothFunctionRingSheaf I)).obj B
  apply TopCat.Sheaf.eq_of_locally_eq₂ FB (homOfLE (le_top : U ≤ ⊤))
    (homOfLE (le_top : V ≤ ⊤))
  · intro x _
    by_cases hx : x ∈ tsupport (φ : M → ℝ)
    · exact Or.inl (hsupport hx)
    · exact Or.inr hx
  · change B.val.map (homOfLE (le_top : U ≤ ⊤)).op (f.val.app (op ⊤) t) = _
    rw [← smoothModuleHom_restriction I f le_top,htU]
    rw [map_smul,hlift]
    change smoothFunctionOnOpen I U φ • B.val.map (homOfLE (le_top : U ≤ ⊤)).op y =
      B.val.map (homOfLE (le_top : U ≤ ⊤)).op (smoothFunctionOnOpen I ⊤ φ • y)
    rw [B.val.map_smul]
    rfl
  · have hφ : (smoothFunctionRingSheaf (M := M) I).obj.map
        (homOfLE (le_top : V ≤ ⊤)).op (smoothFunctionOnOpen I ⊤ φ) = 0 := by
      apply Subtype.ext
      funext x
      change φ (x : M) = 0
      by_contra hx
      exact x.property (subset_tsupport (φ : M → ℝ) hx)
    change B.val.map (homOfLE (le_top : V ≤ ⊤)).op (f.val.app (op ⊤) t) =
      B.val.map (homOfLE (le_top : V ≤ ⊤)).op (smoothFunctionOnOpen I ⊤ φ • y)
    rw [← smoothModuleHom_restriction I f le_top,htV,map_zero]
    rw [B.val.map_smul,hφ,zero_smul]

end CodexAIGC.MixedHodge.ManifoldDifferentialForms





