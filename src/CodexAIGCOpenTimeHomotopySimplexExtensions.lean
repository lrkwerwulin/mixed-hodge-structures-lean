import CodexAIGCSmoothSingularHomotopy

/-! Smooth simplex slices for a homotopy defined on an actual open time
domain containing M × [0,1]. No extension to all real times is required. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open TopologicalSpace CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}

theorem simplexTimeMap_mem_Icc {n : ℕ} (φ : Fin (n+1) → Fin 2)
    (x : stdSimplex ℝ (Fin (n+1))) : simplexTimeMap φ x ∈ Set.Icc (0:ℝ) 1 :=
  mem_Icc_of_mem_stdSimplex (stdSimplex.map φ x).2 1

def ExtendedSimplex.openTimeRelativeDomain {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) (D : Opens (M × ℝ))
    (φ : Fin (n+1) → Fin 2) : Opens s.neighborhood :=
  ⟨(fun x => (s.extension x,simplexTimeMap φ x)) ⁻¹' D,
    D.isOpen.preimage (s.smooth.continuous.prodMk
      ((simplexTimeMap φ).continuous.comp continuous_subtype_val))⟩

def ExtendedSimplex.openTimeDomain {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) (D : Opens (M × ℝ))
    (φ : Fin (n+1) → Fin 2) : Opens (Fin (n+1) → ℝ) :=
  ⟨Subtype.val '' (s.openTimeRelativeDomain D φ),
    s.neighborhood.isOpen.isOpenMap_subtype_val _
      (s.openTimeRelativeDomain D φ).isOpen⟩

def ExtendedSimplex.openTimeLift {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) (D : Opens (M × ℝ))
    (φ : Fin (n+1) → Fin 2) (x : s.openTimeDomain D φ) : s.neighborhood :=
  ⟨x,by obtain ⟨y,hy,hxy⟩ := x.2; exact hxy ▸ y.2⟩

theorem ExtendedSimplex.openTimeLift_val {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) (D : Opens (M × ℝ))
    (φ : Fin (n+1) → Fin 2) (x : s.openTimeDomain D φ) :
    (s.openTimeLift D φ x : Fin (n+1) → ℝ) = x := rfl

theorem ExtendedSimplex.openTimeLift_mem {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) (D : Opens (M × ℝ))
    (φ : Fin (n+1) → Fin 2) (x : s.openTimeDomain D φ) :
    (s.extension (s.openTimeLift D φ x),simplexTimeMap φ x) ∈ D := by
  obtain ⟨y,hy,hxy⟩ := x.2
  change (s.extension y,simplexTimeMap φ y) ∈ D at hy
  have he : s.openTimeLift D φ x = y := Subtype.ext hxy.symm
  simpa only [he, ← hxy] using hy

def ExtendedSimplex.openTimePair {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) (D : Opens (M × ℝ))
    (φ : Fin (n+1) → Fin 2) (x : s.openTimeDomain D φ) : D :=
  ⟨(s.extension (s.openTimeLift D φ x),simplexTimeMap φ x),
    s.openTimeLift_mem D φ x⟩

theorem ExtendedSimplex.openTimePair_contMDiff {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) (D : Opens (M × ℝ))
    (φ : Fin (n+1) → Fin 2) :
    ContMDiff 𝓘(ℝ,Fin (n+1) → ℝ) (I.prod 𝓘(ℝ,ℝ)) ∞
      (s.openTimePair D φ) := by
  apply (ContMDiff.subtypeVal_comp_iff D _).mp
  apply ContMDiff.prodMk
  · apply s.smooth.comp
    apply (ContMDiff.subtypeVal_comp_iff s.neighborhood _).mp
    exact contMDiff_subtype_val
  · exact (simplexTimeMap φ).contDiff.contMDiff.comp contMDiff_subtype_val

def ExtendedSimplex.openTimeSlice {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) (D : Opens (M × ℝ))
    (hD : ∀ x t, t ∈ Set.Icc (0:ℝ) 1 → (x,t) ∈ D)
    (h : D → N) (hh : ContMDiff (I.prod 𝓘(ℝ,ℝ)) J ∞ h)
    (φ : Fin (n+1) → Fin 2) : ExtendedSimplex (M := N) J n where
  neighborhood := s.openTimeDomain D φ
  contains x := ⟨⟨x,s.contains x⟩,
    hD (s.continuousSimplex I x) (simplexTimeMap φ x)
      (simplexTimeMap_mem_Icc φ x),rfl⟩
  extension := h ∘ s.openTimePair D φ
  smooth := hh.comp (s.openTimePair_contMDiff D φ)

theorem ExtendedSimplex.openTimeSlice_value {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) (D : Opens (M × ℝ))
    (hD : ∀ x t, t ∈ Set.Icc (0:ℝ) 1 → (x,t) ∈ D)
    (h : D → N) (hh : ContMDiff (I.prod 𝓘(ℝ,ℝ)) J ∞ h)
    (φ : Fin (n+1) → Fin 2) (x : stdSimplex ℝ (Fin (n+1))) :
    (s.openTimeSlice D hD h hh φ).continuousSimplex J x =
      h ⟨(s.continuousSimplex I x,simplexTimeMap φ x),
        hD _ _ (simplexTimeMap_mem_Icc φ x)⟩ := rfl

end CodexAIGC.MixedHodge.SmoothSingular
