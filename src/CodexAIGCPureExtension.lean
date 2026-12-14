import CodexAIGCHodgeAdditivity

/-! Purity of a strict extension of equal-weight pure structures. -/
noncomputable section

namespace CodexAIGC.FilteredLinearMap

variable {K V U T : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  [AddCommGroup T] [Module K T]

/-- Complementary pairs extend across a short exact sequence whose two maps are strict. -/
theorem isCompl_of_strict_shortExact (f : V →ₗ[K] U) (g : U →ₗ[K] T)
    (he : Function.Exact f g) (hi : Function.Injective f) (hs : Function.Surjective g)
    (P Q : Submodule K V) (P' Q' : Submodule K U) (P'' Q'' : Submodule K T)
    (hleft : IsCompl P Q) (hright : IsCompl P'' Q'')
    (hfP : Strict f P P') (hfQ : Strict f Q Q')
    (hgP : Strict g P' P'') (hgQ : Strict g Q' Q'') : IsCompl P' Q' := by
  rw [isCompl_iff, codisjoint_iff]
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hxP hxQ
    have hgzero : g x = 0 :=
      Submodule.disjoint_def.mp hright.disjoint (g x) (hgP.preserves hxP) (hgQ.preserves hxQ)
    obtain ⟨v, hv⟩ := (he x).mp hgzero
    obtain ⟨a, ha, hfa⟩ := hfP.lift ⟨v, hv⟩ hxP
    obtain ⟨b, hb, hfb⟩ := hfQ.lift ⟨v, hv⟩ hxQ
    have hab : a = b := hi (hfa.trans hfb.symm)
    have hazero : a = 0 := Submodule.disjoint_def.mp hleft.disjoint a ha (hab ▸ hb)
    simpa [hazero] using hfa.symm
  · apply top_unique
    intro x _
    have hgs : g x ∈ P'' ⊔ Q'' := by rw [hright.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hgs
    obtain ⟨a', ha', hea⟩ := hgP.lift (hs a) ha
    obtain ⟨b', hb', heb⟩ := hgQ.lift (hs b) hb
    have hgz : g (x - (a' + b')) = 0 := by
      rw [map_sub, map_add, hea, heb, hab, sub_self]
    obtain ⟨v, hv⟩ := (he _).mp hgz
    have hvs : v ∈ P ⊔ Q := by rw [hleft.sup_eq_top]; trivial
    obtain ⟨c, hc, d, hd, hcd⟩ := Submodule.mem_sup.mp hvs
    refine Submodule.mem_sup.mpr ⟨a' + f c, P'.add_mem ha' (hfP.preserves hc),
      b' + f d, Q'.add_mem hb' (hfQ.preserves hd), ?_⟩
    have hsum : f c + f d = x - (a' + b') := by rw [← map_add, hcd, hv]
    calc
      a' + f c + (b' + f d) = (a' + b') + (f c + f d) := by abel
      _ = x := by rw [hsum]; abel

end CodexAIGC.FilteredLinearMap

namespace CodexAIGC.MixedHodge

open Complexification

variable {V U T : Type*}
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup T] [Module ℚ T] [FiniteDimensional ℚ T]

omit [FiniteDimensional ℚ V] [FiniteDimensional ℚ U] in
/-- A strict rational map remains strict after conjugating both filtration steps. -/
theorem strict_conjugateSubmodule (f : V →ₗ[ℚ] U)
    (P : Submodule ℂ (Carrier V)) (Q : Submodule ℂ (Carrier U))
    (hf : CodexAIGC.FilteredLinearMap.Strict (f.baseChange ℂ) P Q) :
    CodexAIGC.FilteredLinearMap.Strict (f.baseChange ℂ) (conjSubmodule P) (conjSubmodule Q) := by
  apply (CodexAIGC.FilteredLinearMap.strict_iff_preserves_and_lift _ _ _).mpr
  constructor
  · intro x hx
    rw [mem_conjSubmodule] at hx ⊢
    rw [← baseChange_conj]
    exact hf.preserves hx
  · intro y hy hqy
    obtain ⟨x, hx⟩ := hy
    have hcy : conj y ∈ LinearMap.range (f.baseChange ℂ) := by
      refine ⟨conj x, ?_⟩
      rw [baseChange_conj, hx]
    rw [mem_conjSubmodule] at hqy
    obtain ⟨z, hz, hez⟩ := hf.lift hcy hqy
    refine ⟨conj z, ?_, ?_⟩
    · rw [mem_conjSubmodule, conj_conj]
      exact hz
    · rw [baseChange_conj, hez, conj_conj]

omit [FiniteDimensional ℚ U] in
/-- The Hodge filtration on a strict extension is opposed to its conjugate. -/
theorem isPure_of_strict_extension {k : ℤ}
    (H : PureHodgeStructure V k) (H'' : PureHodgeStructure T k)
    (F : DecreasingFiltration ℂ (Carrier U))
    (f : V →ₗ[ℚ] U) (g : U →ₗ[ℚ] T)
    (he : Function.Exact f g) (hi : Function.Injective f) (hs : Function.Surjective g)
    (hf : ∀ p, CodexAIGC.FilteredLinearMap.Strict (f.baseChange ℂ) (H.hodge.step p) (F.step p))
    (hg : ∀ p, CodexAIGC.FilteredLinearMap.Strict (g.baseChange ℂ) (F.step p) (H''.hodge.step p)) :
    IsPure k F := by
  intro p
  exact CodexAIGC.FilteredLinearMap.isCompl_of_strict_shortExact
    (f.baseChange ℂ) (g.baseChange ℂ) (complexification_exact f g he)
    (complexification_injective f hi) (complexification_surjective g hs)
    _ _ _ _ _ _ (H.opposed p) (H''.opposed p) (hf p)
    (strict_conjugateSubmodule f _ _ (hf (k - p + 1))) (hg p)
    (strict_conjugateSubmodule g _ _ (hg (k - p + 1)))

/-- Actual pure structure on the middle rational vector space, with derived purity. -/
def pureExtension {k : ℤ} (H : PureHodgeStructure V k) (H'' : PureHodgeStructure T k)
    (F : DecreasingFiltration ℂ (Carrier U)) (f : V →ₗ[ℚ] U) (g : U →ₗ[ℚ] T)
    (he : Function.Exact f g) (hi : Function.Injective f) (hs : Function.Surjective g)
    (hf : ∀ p, CodexAIGC.FilteredLinearMap.Strict (f.baseChange ℂ) (H.hodge.step p) (F.step p))
    (hg : ∀ p, CodexAIGC.FilteredLinearMap.Strict (g.baseChange ℂ) (F.step p) (H''.hodge.step p)) :
    PureHodgeStructure U k where
  hodge := F
  opposed := isPure_of_strict_extension H H'' F f g he hi hs hf hg

end CodexAIGC.MixedHodge
