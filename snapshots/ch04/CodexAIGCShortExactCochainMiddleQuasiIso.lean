import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-! Middle-term comparison for actual short exact sequences of integer
cochain complexes. The five terms are H(C)_(n-1), H(A)_n, H(B)_n,
H(C)_n, H(A)_(n+1), with the actual native connecting maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian HomologicalComplex HomologicalComplex.HomologySequence

namespace CodexAIGC.NativeCochainMiddleQuasiIso
variable {C : Type*} [Category* C] [Abelian C]
variable {S₁ S₂ : ShortComplex (CochainComplex C ℤ)}

private theorem prev_rel (n : ℤ) : (ComplexShape.up ℤ).Rel (n-1) n := by
  change n-1+1=n
  exact sub_add_cancel n 1

private theorem next_rel (n : ℤ) : (ComplexShape.up ℤ).Rel n (n+1) := rfl

private def segment (S : ShortComplex (CochainComplex C ℤ))
    (hS : S.ShortExact) (n : ℤ) : ComposableArrows C 4 :=
  mk₄ (hS.δ (n-1) n (prev_rel n)) (homologyMap S.f n)
    (homologyMap S.g n) (hS.δ n (n+1) (next_rel n))

private theorem segment_exact (S : ShortComplex (CochainComplex C ℤ))
    (hS : S.ShortExact) (n : ℤ) : (segment S hS n).Exact :=
  exact_of_δ₀ (hS.homology_exact₁ (n-1) n (prev_rel n)).exact_toComposableArrows
    (exact_of_δ₀ (hS.homology_exact₂ n).exact_toComposableArrows
      (hS.homology_exact₃ n (n+1) (next_rel n)).exact_toComposableArrows)

private def segmentMap (φ : S₁ ⟶ S₂) (hS₁ : S₁.ShortExact)
    (hS₂ : S₂.ShortExact) (n : ℤ) : segment S₁ hS₁ n ⟶ segment S₂ hS₂ n :=
  homMk₄ (homologyMap φ.τ₃ (n-1)) (homologyMap φ.τ₁ n)
    (homologyMap φ.τ₂ n) (homologyMap φ.τ₃ n) (homologyMap φ.τ₁ (n+1))
    (δ_naturality φ hS₁ hS₂ (n-1) n (prev_rel n))
    (by
      change homologyMap S₁.f n ≫ homologyMap φ.τ₂ n =
        homologyMap φ.τ₁ n ≫ homologyMap S₂.f n
      simp only [← homologyMap_comp, φ.comm₁₂])
    (by
      change homologyMap S₁.g n ≫ homologyMap φ.τ₃ n =
        homologyMap φ.τ₂ n ≫ homologyMap S₂.g n
      simp only [← homologyMap_comp, φ.comm₂₃])
    (δ_naturality φ hS₁ hS₂ n (n+1) (next_rel n))

theorem isIso_homologyMap_middle
    (φ : S₁ ⟶ S₂) (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    (h₁ : QuasiIso φ.τ₁) (h₃ : QuasiIso φ.τ₃) (n : ℤ) :
    IsIso (homologyMap φ.τ₂ n) := by
  letI : QuasiIso φ.τ₁ := h₁
  letI : QuasiIso φ.τ₃ := h₃
  let ψ := segmentMap φ hS₁ hS₂ n
  change IsIso (app' ψ 2)
  exact isIso_of_epi_of_isIso_of_isIso_of_mono
    (segment_exact S₁ hS₁ n) (segment_exact S₂ hS₂ n) ψ
    (by change Epi (homologyMap φ.τ₃ (n-1)); infer_instance)
    (by change IsIso (homologyMap φ.τ₁ n); infer_instance)
    (by change IsIso (homologyMap φ.τ₃ n); infer_instance)
    (by change Mono (homologyMap φ.τ₁ (n+1)); infer_instance)

theorem quasiIso_middle
    (φ : S₁ ⟶ S₂) (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    (h₁ : QuasiIso φ.τ₁) (h₃ : QuasiIso φ.τ₃) :
    QuasiIso φ.τ₂ := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact isIso_homologyMap_middle φ hS₁ hS₂ h₁ h₃ n

end CodexAIGC.NativeCochainMiddleQuasiIso

#print axioms CodexAIGC.NativeCochainMiddleQuasiIso.isIso_homologyMap_middle
#print axioms CodexAIGC.NativeCochainMiddleQuasiIso.quasiIso_middle
