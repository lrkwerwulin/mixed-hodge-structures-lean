import CodexAIGCManifoldOpenDifferentialFormSheaf
import CodexAIGCManifoldDeRhamPullback

/-! An open in an open submanifold is canonically an ambient open.
The canonical maps are genuinely smooth, and their pullbacks identify
native forms and commute with actual exterior differentiation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
universe u
variable {E H M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def nestedAmbientOpen (U : Opens M) (V : Opens U) : Opens M :=
  ⟨Subtype.val '' (V : Set U),U.isOpenEmbedding'.isOpenMap _ V.isOpen⟩

theorem nestedAmbientOpen_le (U : Opens M) (V : Opens U) : nestedAmbientOpen U V ≤ U := by
  rintro x ⟨y,hy,rfl⟩
  exact y.property

def nestedAmbientToOpen (U : Opens M) (V : Opens U) : nestedAmbientOpen U V → V :=
  fun x => ⟨⟨x,nestedAmbientOpen_le U V x.property⟩,by
    obtain ⟨y,hy,hxy⟩ := x.property
    have he : (⟨(x : M),nestedAmbientOpen_le U V x.property⟩ : U) = y :=
      Subtype.ext hxy.symm
    rw [he]
    change y ∈ (V : Set U)
    exact hy⟩

def nestedOpenToAmbient (U : Opens M) (V : Opens U) : V → nestedAmbientOpen U V :=
  fun x => ⟨(x : U),⟨(x : U),x.property,rfl⟩⟩

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem nestedAmbientToOpen_contMDiff (U : Opens M) (V : Opens U) :
    ContMDiff I I ∞ (nestedAmbientToOpen U V) := by
  apply (ContMDiff.subtypeVal_comp_iff V _).mp
  change ContMDiff I I ∞ (Opens.inclusion (nestedAmbientOpen_le U V))
  exact contMDiff_inclusion _

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem nestedOpenToAmbient_contMDiff (U : Opens M) (V : Opens U) :
    ContMDiff I I ∞ (nestedOpenToAmbient U V) := by
  apply (ContMDiff.subtypeVal_comp_iff (nestedAmbientOpen U V) _).mp
  change ContMDiff I I ∞ ((Subtype.val : U → M) ∘ (Subtype.val : V → U))
  exact (contMDiff_subtype_val (I := I) (U := U)).comp
    (contMDiff_subtype_val (I := I) (U := V))

def nestedOpenFormEquiv (U : Opens M) (V : Opens U) (n : ℕ) :
    SmoothForm (M := V) I n ≃ₗ[ℝ] SmoothForm (M := nestedAmbientOpen U V) I n where
  toFun := pullback I I (nestedAmbientToOpen U V) (nestedAmbientToOpen_contMDiff I U V)
  invFun := pullback I I (nestedOpenToAmbient U V) (nestedOpenToAmbient_contMDiff I U V)
  map_add' := (pullbackLinear I I n _ (nestedAmbientToOpen_contMDiff I U V)).map_add
  map_smul' := (pullbackLinear I I n _ (nestedAmbientToOpen_contMDiff I U V)).map_smul
  left_inv α := by
    rw [← pullback_comp]
    have he : nestedAmbientToOpen U V ∘ nestedOpenToAmbient U V = id := by
      funext x
      apply Subtype.ext
      rfl
    simpa only [he] using pullback_id I α
  right_inv α := by
    rw [← pullback_comp]
    have he : nestedOpenToAmbient U V ∘ nestedAmbientToOpen U V = id := by
      funext x
      apply Subtype.ext
      rfl
    simpa only [he] using pullback_id I α

theorem nestedOpenFormEquiv_d (U : Opens M) (V : Opens U) (n : ℕ)
    (α : SmoothForm (M := V) I n) :
    exteriorDerivative I (nestedOpenFormEquiv I U V n α) =
      nestedOpenFormEquiv I U V (n+1) (exteriorDerivative I α) :=
  exteriorDerivative_pullback I I _ (nestedAmbientToOpen_contMDiff I U V) α

theorem nestedOpenFormEquiv_restriction (U : Opens M) (V : Opens U) (n : ℕ)
    (α : SmoothForm (M := U) I n) :
    nestedOpenFormEquiv I U V n
      (pullback I I (Subtype.val : V → U) contMDiff_subtype_val α) =
      openFormRestriction I (nestedAmbientOpen_le U V) n α := by
  change pullback I I (nestedAmbientToOpen U V) (nestedAmbientToOpen_contMDiff I U V)
    (pullback I I (Subtype.val : V → U) contMDiff_subtype_val α) =
      pullback I I (Opens.inclusion (nestedAmbientOpen_le U V)) (contMDiff_inclusion _) α
  rw [← pullback_comp]
  rfl

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
