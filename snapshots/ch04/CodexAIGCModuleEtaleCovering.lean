import CodexAIGCModuleEtaleGermSections

noncomputable section

open CategoryTheory Filter Function TopologicalSpace Opposite Set
open scoped Topology

namespace CodexAIGC.ModuleEtaleSpace

variable {X : TopCat.{0}} (F : X.Presheaf (ModuleCat.{0} ℚ))

/-- A family of sections that parametrizes each stalk over an open set
trivializes the étalé space over that open set. -/
@[simps apply_fst]
def homeomorphOfSections {M : Type} (U : Opens X) (s : M → F.obj (op U))
    (h : ∀ (x : X) (hx : x ∈ U), Bijective (fun m => F.germ U x hx (s m))) :
    (TopCat.Presheaf.EtaleSpace.base (F := F) ⁻¹' U) ≃ₜ U × WithDiscreteTopology M where
  toFun a := (⟨a.1.base, a.2⟩, .toTopology ⊥ (surjInv (h a.1.base a.2).surjective a.1.germ))
  invFun
    | (x, .toTopology _ m) => ⟨⟨x, F.germ U x x.2 (s m)⟩, x.2⟩
  left_inv := by
    rintro ⟨⟨x, a⟩, hx⟩
    simp only
    congr 2
    exact surjInv_eq (h x hx).surjective a
  right_inv := by
    rintro ⟨⟨x, hx⟩, ⟨m⟩⟩
    simp only
    congr
    exact leftInverse_surjInv (h x hx) m
  continuous_toFun := by
    refine .prodMk (by fun_prop) ?_
    simp_rw [continuous_iff_continuousAt, ContinuousAt, nhds_discrete, tendsto_pure,
      nhds_subtype, eventually_comap]
    rintro ⟨a, ha⟩
    obtain ⟨m, hm⟩ := (h a.base ha).surjective a.germ
    filter_upwards [a.eventually_nhds ha (s m) hm]
    rintro _ ⟨hb, hbm⟩ b rfl
    congr 1
    rw [hbm, ← hm, leftInverse_surjInv (h _ _), leftInverse_surjInv (h _ _)]
  continuous_invFun := by
    simp_rw [continuous_iff_continuousAt, continuousAt_prod_of_discrete_right]
    rintro ⟨x, ⟨m⟩⟩
    exact ((continuous_germ_section F continuous_subtype_val (fun x : U => x.2)
      (s m)).subtype_mk (fun x => x.2)).continuousAt

/-- Local families of germ representatives give a covering projection. -/
theorem isCoveringMap_of_sections
    (h : ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (M : Type) (s : M → F.obj (op U)),
      ∀ (y : X) (hy : y ∈ U), Bijective (fun m => F.germ U y hy (s m))) :
    IsCoveringMap (TopCat.Presheaf.EtaleSpace.base (F := F)) := by
  intro x
  obtain ⟨U, hx, M, s, hs⟩ := h x
  refine .to_isEvenlyCovered_preimage (I := WithDiscreteTopology M) ?_
  exact ⟨inferInstance, U, hx, U.isOpen,
    U.isOpen.preimage (TopCat.Presheaf.EtaleSpace.continuous_base F),
    homeomorphOfSections F U s hs, by simp⟩

#print axioms homeomorphOfSections
#print axioms isCoveringMap_of_sections

end CodexAIGC.ModuleEtaleSpace
