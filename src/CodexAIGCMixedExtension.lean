import CodexAIGCPureExtension
import CodexAIGCGradedExactness
import CodexAIGCAmbientGradedComparison

/-! Purity of strict bifiltered rational extensions, with no middle purity assumption. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge
open Complexification CodexAIGC.FilteredLinearMap

variable {V U T : Type*}
  [AddCommGroup V] [Module ℚ V]
  [AddCommGroup U] [Module ℚ U]
  [AddCommGroup T] [Module ℚ T]

namespace IncreasingFiltration
/-- The genuine quotient projection from the ambient complex weight subspace. -/
def extensionProjection (W : IncreasingFiltration ℚ V) (n : ℤ) :
    W.complexify.step n →ₗ[ℂ] Carrier (W.Graded n) :=
  (ambientGradedComparison (W.step n) (W.step (n - 1))
    (W.predecessor_le n)).toLinearMap.comp
      (gradedClass (W.complexify.step n) (W.complexify.step (n - 1)))

@[simp] theorem extensionProjection_baseChange (W : IncreasingFiltration ℚ V) (n : ℤ)
    (x : Carrier (W.step n)) :
    W.extensionProjection n (Submodule.toBaseChange.toLinearEquiv ℂ (W.step n) x) =
      complexGradedProjection (W.step n) (W.step (n - 1)) x :=
  ambientGradedComparison_class _ _ (W.predecessor_le n) x

@[simp] theorem extensionProjection_eq_zero (W : IncreasingFiltration ℚ V) (n : ℤ)
    (x : W.complexify.step n) :
    W.extensionProjection n x = 0 ↔ (x : Carrier V) ∈ W.complexify.step (n - 1) := by
  change ambientGradedComparison _ _ (W.predecessor_le n) (gradedClass _ _ x) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff]
  exact Submodule.Quotient.mk_eq_zero _

/-- Membership in the induced Hodge step means having an actual filtered ambient lift. -/
theorem mem_extension_graded_hodge_iff (W : IncreasingFiltration ℚ V) (F : DecreasingFiltration ℂ (Carrier V)) (n p : ℤ)
    (z : Carrier (W.Graded n)) :
    z ∈ (inducedGradedHodge W F n).step p ↔
      ∃ x : W.complexify.step n,
        (x : Carrier V) ∈ F.step p ∧ W.extensionProjection n x = z := by
  change z ∈ ((F.step p).comap ((W.step n).subtype.baseChange ℂ)).map
    (complexGradedProjection (W.step n) (W.step (n - 1))) ↔
      ∃ x : (W.step n).baseChange ℂ,
        (x : Carrier V) ∈ F.step p ∧ W.extensionProjection n x = z
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Submodule.toBaseChange.toLinearEquiv ℂ (W.step n) y, hy, ?_⟩
    exact W.extensionProjection_baseChange n y
  · rintro ⟨x, hx, rfl⟩
    let e := Submodule.toBaseChange.toLinearEquiv ℂ (W.step n)
    refine ⟨e.symm x, ?_, ?_⟩
    · change ((e (e.symm x) : (W.step n).baseChange ℂ) : Carrier V) ∈ F.step p
      simpa using hx
    · rw [← W.extensionProjection_baseChange n (e.symm x)]
      exact congrArg (fun y : (W.step n).baseChange ℂ => W.extensionProjection n y)
        (e.apply_symm_apply x)


def extensionGradedMap (W : IncreasingFiltration ℚ V) (W' : IncreasingFiltration ℚ U)
    (f : V →ₗ[ℚ] U) (hw : ∀ n x, x ∈ W.step n → f x ∈ W'.step n) (n : ℤ) :
    W.Graded n →ₗ[ℚ] W'.Graded n :=
  gradedMap (W.step n) (W.step (n-1)) (W'.step n) (W'.step (n-1))
    f (hw n) (hw (n-1))

theorem extension_weight_preserves (W : IncreasingFiltration ℚ V) (W' : IncreasingFiltration ℚ U)
    (f : V →ₗ[ℚ] U) (hw : ∀ n x, x ∈ W.step n → f x ∈ W'.step n) (n : ℤ)
    {x : Carrier V} (hx : x ∈ W.complexify.step n) :
    f.baseChange ℂ x ∈ W'.complexify.step n := by
  have hm : (W.step n).map f ≤ W'.step n := by
    rintro y ⟨a, ha, rfl⟩
    exact hw n a ha
  have hc := Submodule.baseChange_mono ℂ hm
  rw [baseChange_map] at hc
  exact hc ⟨x, hx, rfl⟩

theorem extensionProjection_naturality (W : IncreasingFiltration ℚ V) (W' : IncreasingFiltration ℚ U)
    (f : V →ₗ[ℚ] U) (hw : ∀ n x, x ∈ W.step n → f x ∈ W'.step n) (n : ℤ)
    (x : W.complexify.step n) :
    (W.extensionGradedMap W' f hw n).baseChange ℂ (W.extensionProjection n x) =
      W'.extensionProjection n ⟨f.baseChange ℂ x, W.extension_weight_preserves W' f hw n x.property⟩ := by
  let e := Submodule.toBaseChange.toLinearEquiv ℂ (W.step n)
  let e' := Submodule.toBaseChange.toLinearEquiv ℂ (W'.step n)
  obtain ⟨a, rfl⟩ := e.surjective x
  have hn : (⟨f.baseChange ℂ (e a), W.extension_weight_preserves W' f hw n (e a).property⟩ :
      W'.complexify.step n) =
      e' ((numeratorMap (W.step n) (W'.step n) f (hw n)).baseChange ℂ a) := by
    apply Subtype.ext
    exact (congrArg (fun l => l a)
      (complexNumeratorMap_naturality (W.step n) (W'.step n) f (hw n))).symm
  rw [hn]
  rw [W.extensionProjection_baseChange, W'.extensionProjection_baseChange]
  exact congrArg (fun l => l a) (complexGradedMap_naturality
    (W.step n) (W.step (n-1)) (W'.step n) (W'.step (n-1)) f (hw n) (hw (n-1)))

theorem extensionGradedMap_preserves (W : IncreasingFiltration ℚ V) (W' : IncreasingFiltration ℚ U)
    (F : DecreasingFiltration ℂ (Carrier V)) (F' : DecreasingFiltration ℂ (Carrier U))
    (f : V →ₗ[ℚ] U) (hw : ∀ n x, x ∈ W.step n → f x ∈ W'.step n)
    (hb : ∀ p n, Strict (f.baseChange ℂ)
      (F.step p ⊓ W.complexify.step n) (F'.step p ⊓ W'.complexify.step n))
    (n p : ℤ) {x : Carrier (W.Graded n)}
    (hx : x ∈ (inducedGradedHodge W F n).step p) :
    (W.extensionGradedMap W' f hw n).baseChange ℂ x ∈
      (inducedGradedHodge W' F' n).step p := by
  obtain ⟨a, ha, rfl⟩ := (W.mem_extension_graded_hodge_iff F n p x).mp hx
  refine (W'.mem_extension_graded_hodge_iff F' n p _).mpr
    ⟨⟨f.baseChange ℂ a, W.extension_weight_preserves W' f hw n a.property⟩,
      ((hb p n).preserves ⟨ha, a.property⟩).1, ?_⟩
  exact (W.extensionProjection_naturality W' f hw n a).symm

theorem extensionGradedMap_strict_of_surjective
    (W : IncreasingFiltration ℚ V) (W' : IncreasingFiltration ℚ U)
    (F : DecreasingFiltration ℂ (Carrier V)) (F' : DecreasingFiltration ℂ (Carrier U))
    (f : V →ₗ[ℚ] U) (hw : ∀ n x, x ∈ W.step n → f x ∈ W'.step n)
    (hs : Function.Surjective f)
    (hb : ∀ p n, Strict (f.baseChange ℂ)
      (F.step p ⊓ W.complexify.step n) (F'.step p ⊓ W'.complexify.step n))
    (n p : ℤ) : Strict ((W.extensionGradedMap W' f hw n).baseChange ℂ)
      ((inducedGradedHodge W F n).step p) ((inducedGradedHodge W' F' n).step p) := by
  apply (strict_iff_preserves_and_lift _ _ _).mpr
  refine ⟨fun x hx => W.extensionGradedMap_preserves W' F F' f hw hb n p hx, ?_⟩
  intro z _ hz
  obtain ⟨b, hbF, hbz⟩ := (W'.mem_extension_graded_hodge_iff F' n p z).mp hz
  obtain ⟨a, ha, hfa⟩ := (hb p n).lift (complexification_surjective f hs b.val) ⟨hbF, b.property⟩
  let aW : W.complexify.step n := ⟨a, ha.2⟩
  refine ⟨W.extensionProjection n aW,
    (W.mem_extension_graded_hodge_iff F n p _).mpr ⟨aW, ha.1, rfl⟩, ?_⟩
  rw [W.extensionProjection_naturality]
  have heq : (⟨f.baseChange ℂ aW, W.extension_weight_preserves W' f hw n aW.property⟩ :
      W'.complexify.step n) = b := Subtype.ext hfa
  rw [heq]
  exact hbz

theorem extensionGradedMap_strict_of_shortExact
    (W : IncreasingFiltration ℚ V) (W' : IncreasingFiltration ℚ U) (W'' : IncreasingFiltration ℚ T)
    (F : DecreasingFiltration ℂ (Carrier V)) (F' : DecreasingFiltration ℂ (Carrier U))
    (F'' : DecreasingFiltration ℂ (Carrier T))
    (f : V →ₗ[ℚ] U) (g : U →ₗ[ℚ] T)
    (hfW : ∀ n, Strict f (W.step n) (W'.step n))
    (hgW : ∀ n, Strict g (W'.step n) (W''.step n))
    (he : Function.Exact f g)
    (hfB : ∀ p n, Strict (f.baseChange ℂ)
      (F.step p ⊓ W.complexify.step n) (F'.step p ⊓ W'.complexify.step n))
    (hgB : ∀ p n, Strict (g.baseChange ℂ)
      (F'.step p ⊓ W'.complexify.step n) (F''.step p ⊓ W''.complexify.step n))
    (n p : ℤ) : Strict
      ((W.extensionGradedMap W' f (fun n _ hx => (hfW n).preserves hx) n).baseChange ℂ)
      ((inducedGradedHodge W F n).step p) ((inducedGradedHodge W' F' n).step p) := by
  let hf := fun n (x : V) (hx : x ∈ W.step n) => (hfW n).preserves hx
  let hg := fun n (x : U) (hx : x ∈ W'.step n) => (hgW n).preserves hx
  let fGr := W.extensionGradedMap W' f hf n
  let gGr := W'.extensionGradedMap W'' g hg n
  have heGr : Function.Exact fGr gGr := gradedMap_exact f g he
    _ _ _ _ _ _ (W'.predecessor_le n) (hf n) (hf (n-1)) (hg n) (hg (n-1))
      (hfW n) (hgW (n-1))
  have heGrC := complexification_exact fGr gGr heGr
  change Strict (fGr.baseChange ℂ) _ _
  apply (strict_iff_preserves_and_lift _ _ _).mpr
  refine ⟨fun x hx => W.extensionGradedMap_preserves W' F F' f hf hfB n p hx, ?_⟩
  intro z hz hzF
  obtain ⟨x, hxz⟩ := hz
  obtain ⟨b, hbF, hbz⟩ := (W'.mem_extension_graded_hodge_iff F' n p z).mp hzF
  let gb : W''.complexify.step n := ⟨g.baseChange ℂ b,
    W'.extension_weight_preserves W'' g hg n b.property⟩
  have hgbzero : W''.extensionProjection n gb = 0 := by
    rw [← W'.extensionProjection_naturality W'' g hg n b, hbz, ← hxz]
    exact heGrC.apply_apply_eq_zero x
  have hgbLower : g.baseChange ℂ b.val ∈ W''.complexify.step (n-1) :=
    (W''.extensionProjection_eq_zero n gb).mp hgbzero
  have hgbF : g.baseChange ℂ b.val ∈ F''.step p :=
    ((hgB p n).preserves ⟨hbF, b.property⟩).1
  obtain ⟨c, hc, hgc⟩ := (hgB p (n-1)).lift ⟨b.val, rfl⟩ ⟨hgbF, hgbLower⟩
  have hvF : b.val - c ∈ F'.step p := (F'.step p).sub_mem hbF hc.1
  have hvW : b.val - c ∈ W'.complexify.step n :=
    (W'.complexify.step n).sub_mem b.property (W'.complexify.predecessor_le n hc.2)
  have hgv : g.baseChange ℂ (b.val - c) = 0 := by rw [map_sub, hgc, sub_self]
  obtain ⟨a0, ha0⟩ := (complexification_exact f g he _).mp hgv
  obtain ⟨a, ha, hfa⟩ := (hfB p n).lift ⟨a0, ha0⟩ ⟨hvF, hvW⟩
  let aW : W.complexify.step n := ⟨a, ha.2⟩
  let fa : W'.complexify.step n := ⟨f.baseChange ℂ a, W.extension_weight_preserves W' f hf n ha.2⟩
  have hclass : W'.extensionProjection n fa = W'.extensionProjection n b := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (W'.extensionProjection_eq_zero n (fa - b)).mpr
    change f.baseChange ℂ a - b.val ∈ W'.complexify.step (n-1)
    rw [hfa]
    have hd : (b.val - c) - b.val = -c := by abel
    rw [hd]
    exact (W'.complexify.step (n-1)).neg_mem hc.2
  refine ⟨W.extensionProjection n aW,
    (W.mem_extension_graded_hodge_iff F n p _).mpr ⟨aW, ha.1, rfl⟩, ?_⟩
  change fGr.baseChange ℂ (W.extensionProjection n aW) = z
  rw [W.extensionProjection_naturality]
  exact hclass.trans hbz

end IncreasingFiltration
theorem extension_hodge_preserves
    (W : IncreasingFiltration ℚ V) (W' : IncreasingFiltration ℚ U)
    (F : DecreasingFiltration ℂ (Carrier V)) (F' : DecreasingFiltration ℂ (Carrier U))
    (f : V →ₗ[ℚ] U)
    (hb : ∀ p n, Strict (f.baseChange ℂ)
      (F.step p ⊓ W.complexify.step n) (F'.step p ⊓ W'.complexify.step n)) :
    F.Preserves F' (f.baseChange ℂ) := by
  obtain ⟨a, b, _, hbtop⟩ := W.bounded
  have htop : W.complexify.step b = ⊤ := by
    change (W.step b).baseChange ℂ = ⊤
    rw [hbtop, Submodule.baseChange_top]
  intro p
  rintro y ⟨x, hx, rfl⟩
  exact ((hb p b).preserves ⟨hx, by rw [htop]; trivial⟩).1

theorem extension_weight_strict_of_bifiltered
    (W : IncreasingFiltration ℚ V) (W' : IncreasingFiltration ℚ U)
    (F : DecreasingFiltration ℂ (Carrier V)) (F' : DecreasingFiltration ℂ (Carrier U))
    (f : V →ₗ[ℚ] U)
    (hb : ∀ p n, Strict (f.baseChange ℂ)
      (F.step p ⊓ W.complexify.step n) (F'.step p ⊓ W'.complexify.step n))
    (n : ℤ) : Strict f (W.step n) (W'.step n) := by
  obtain ⟨a, b, ha, _⟩ := F.bounded
  obtain ⟨c, d, hc, _⟩ := F'.bounded
  have hF : F.step (min a c) = ⊤ := top_unique (by
    rw [← ha]
    exact F.antitone (min_le_left _ _))
  have hF' : F'.step (min a c) = ⊤ := top_unique (by
    rw [← hc]
    exact F'.antitone (min_le_right _ _))
  have hs : Strict (f.baseChange ℂ) (W.complexify.step n) (W'.complexify.step n) := by
    simpa only [hF, hF', top_inf_eq] using hb (min a c) n
  exact rational_strict_of_complexification f (W.step n) (W'.step n) hs

variable [FiniteDimensional ℚ V] [FiniteDimensional ℚ U] [FiniteDimensional ℚ T]

omit [FiniteDimensional ℚ U] in
/-- Corrected rational extension criterion: strictness is required for the
simultaneous Hodge/weight steps. The middle filtration is not assumed pure. -/
theorem mixedExtension_isPure
    (H : MixedHodgeStructure V) (H'' : MixedHodgeStructure T)
    (W : IncreasingFiltration ℚ U) (F : DecreasingFiltration ℂ (Carrier U))
    (f : V →ₗ[ℚ] U) (g : U →ₗ[ℚ] T)
    (he : Function.Exact f g) (hi : Function.Injective f) (hs : Function.Surjective g)
    (hfW : ∀ n, Strict f (H.weight.step n) (W.step n))
    (hgW : ∀ n, Strict g (W.step n) (H''.weight.step n))
    (hfB : ∀ p n, Strict (f.baseChange ℂ)
      (H.hodge.step p ⊓ H.weight.complexify.step n) (F.step p ⊓ W.complexify.step n))
    (hgB : ∀ p n, Strict (g.baseChange ℂ)
      (F.step p ⊓ W.complexify.step n) (H''.hodge.step p ⊓ H''.weight.complexify.step n))
    (n : ℤ) : IsPure n (inducedGradedHodge W F n) := by
  let hf := fun n (x : V) (hx : x ∈ H.weight.step n) => (hfW n).preserves hx
  let hg := fun n (x : U) (hx : x ∈ W.step n) => (hgW n).preserves hx
  let fGr := H.weight.extensionGradedMap W f hf n
  let gGr := W.extensionGradedMap H''.weight g hg n
  have heGr : Function.Exact fGr gGr := gradedMap_exact f g he
    _ _ _ _ _ _ (W.predecessor_le n) (hf n) (hf (n-1)) (hg n) (hg (n-1))
      (hfW n) (hgW (n-1))
  have hiGr : Function.Injective fGr :=
    gradedMap_injective f _ _ _ _ (hf n) (hf (n-1)) hi (hfW (n-1))
  have hsGr : Function.Surjective gGr :=
    gradedMap_surjective g _ _ _ _ (hg n) (hg (n-1)) hs (hgW n)
  exact isPure_of_strict_extension (H.graded n) (H''.graded n)
    (inducedGradedHodge W F n) fGr gGr heGr hiGr hsGr
    (fun p => H.weight.extensionGradedMap_strict_of_shortExact W H''.weight
      H.hodge F H''.hodge f g hfW hgW he hfB hgB n p)
    (fun p => W.extensionGradedMap_strict_of_surjective H''.weight F H''.hodge
      g hg hs hgB n p)

/-- Actual MHS on the middle rational vector space of a strict bifiltered extension. -/
def mixedExtension
    (H : MixedHodgeStructure V) (H'' : MixedHodgeStructure T)
    (W : IncreasingFiltration ℚ U) (F : DecreasingFiltration ℂ (Carrier U))
    (f : V →ₗ[ℚ] U) (g : U →ₗ[ℚ] T)
    (he : Function.Exact f g) (hi : Function.Injective f) (hs : Function.Surjective g)
    (hfW : ∀ n, Strict f (H.weight.step n) (W.step n))
    (hgW : ∀ n, Strict g (W.step n) (H''.weight.step n))
    (hfB : ∀ p n, Strict (f.baseChange ℂ)
      (H.hodge.step p ⊓ H.weight.complexify.step n) (F.step p ⊓ W.complexify.step n))
    (hgB : ∀ p n, Strict (g.baseChange ℂ)
      (F.step p ⊓ W.complexify.step n) (H''.hodge.step p ⊓ H''.weight.complexify.step n)) :
    MixedHodgeStructure U where
  weight := W
  hodge := F
  graded_pure := mixedExtension_isPure H H'' W F f g he hi hs hfW hgW hfB hgB

def mixedExtensionInclusion
    (H : MixedHodgeStructure V) (H'' : MixedHodgeStructure T)
    (W : IncreasingFiltration ℚ U) (F : DecreasingFiltration ℂ (Carrier U))
    (f : V →ₗ[ℚ] U) (g : U →ₗ[ℚ] T)
    (he : Function.Exact f g) (hi : Function.Injective f) (hs : Function.Surjective g)
    (hfW : ∀ n, Strict f (H.weight.step n) (W.step n))
    (hgW : ∀ n, Strict g (W.step n) (H''.weight.step n))
    (hfB : ∀ p n, Strict (f.baseChange ℂ)
      (H.hodge.step p ⊓ H.weight.complexify.step n) (F.step p ⊓ W.complexify.step n))
    (hgB : ∀ p n, Strict (g.baseChange ℂ)
      (F.step p ⊓ W.complexify.step n) (H''.hodge.step p ⊓ H''.weight.complexify.step n)) :
    MixedHodgeMorphism H (mixedExtension H H'' W F f g he hi hs hfW hgW hfB hgB) where
  linear := f
  weight_preserves := by
    intro n
    rintro y ⟨x, hx, rfl⟩
    exact (hfW n).preserves hx
  hodge_preserves := extension_hodge_preserves H.weight W H.hodge F f hfB

def mixedExtensionProjection
    (H : MixedHodgeStructure V) (H'' : MixedHodgeStructure T)
    (W : IncreasingFiltration ℚ U) (F : DecreasingFiltration ℂ (Carrier U))
    (f : V →ₗ[ℚ] U) (g : U →ₗ[ℚ] T)
    (he : Function.Exact f g) (hi : Function.Injective f) (hs : Function.Surjective g)
    (hfW : ∀ n, Strict f (H.weight.step n) (W.step n))
    (hgW : ∀ n, Strict g (W.step n) (H''.weight.step n))
    (hfB : ∀ p n, Strict (f.baseChange ℂ)
      (H.hodge.step p ⊓ H.weight.complexify.step n) (F.step p ⊓ W.complexify.step n))
    (hgB : ∀ p n, Strict (g.baseChange ℂ)
      (F.step p ⊓ W.complexify.step n) (H''.hodge.step p ⊓ H''.weight.complexify.step n)) :
    MixedHodgeMorphism (mixedExtension H H'' W F f g he hi hs hfW hgW hfB hgB) H'' where
  linear := g
  weight_preserves := by
    intro n
    rintro y ⟨x, hx, rfl⟩
    exact (hgW n).preserves hx
  hodge_preserves := extension_hodge_preserves W H''.weight F H''.hodge g hgB

omit [FiniteDimensional ℚ U] in
/-- Extension criterion with only the corrected simultaneous strictness hypotheses. -/
theorem mixedExtension_isPure_of_bifiltered
    (H : MixedHodgeStructure V) (H'' : MixedHodgeStructure T)
    (W : IncreasingFiltration ℚ U) (F : DecreasingFiltration ℂ (Carrier U))
    (f : V →ₗ[ℚ] U) (g : U →ₗ[ℚ] T)
    (he : Function.Exact f g) (hi : Function.Injective f) (hs : Function.Surjective g)
    (hfB : ∀ p n, Strict (f.baseChange ℂ)
      (H.hodge.step p ⊓ H.weight.complexify.step n) (F.step p ⊓ W.complexify.step n))
    (hgB : ∀ p n, Strict (g.baseChange ℂ)
      (F.step p ⊓ W.complexify.step n) (H''.hodge.step p ⊓ H''.weight.complexify.step n))
    (n : ℤ) : IsPure n (inducedGradedHodge W F n) :=
  mixedExtension_isPure H H'' W F f g he hi hs
    (extension_weight_strict_of_bifiltered H.weight W H.hodge F f hfB)
    (extension_weight_strict_of_bifiltered W H''.weight F H''.hodge g hgB) hfB hgB n

/-- The corrected extension construction needs no extra purity or weight-strictness assumption. -/
def mixedExtensionOfBifiltered
    (H : MixedHodgeStructure V) (H'' : MixedHodgeStructure T)
    (W : IncreasingFiltration ℚ U) (F : DecreasingFiltration ℂ (Carrier U))
    (f : V →ₗ[ℚ] U) (g : U →ₗ[ℚ] T)
    (he : Function.Exact f g) (hi : Function.Injective f) (hs : Function.Surjective g)
    (hfB : ∀ p n, Strict (f.baseChange ℂ)
      (H.hodge.step p ⊓ H.weight.complexify.step n) (F.step p ⊓ W.complexify.step n))
    (hgB : ∀ p n, Strict (g.baseChange ℂ)
      (F.step p ⊓ W.complexify.step n) (H''.hodge.step p ⊓ H''.weight.complexify.step n)) :
    MixedHodgeStructure U where
  weight := W
  hodge := F
  graded_pure := mixedExtension_isPure_of_bifiltered H H'' W F f g he hi hs hfB hgB

def mixedExtensionOfBifilteredInclusion
    (H : MixedHodgeStructure V) (H'' : MixedHodgeStructure T)
    (W : IncreasingFiltration ℚ U) (F : DecreasingFiltration ℂ (Carrier U))
    (f : V →ₗ[ℚ] U) (g : U →ₗ[ℚ] T)
    (he : Function.Exact f g) (hi : Function.Injective f) (hs : Function.Surjective g)
    (hfB : ∀ p n, Strict (f.baseChange ℂ)
      (H.hodge.step p ⊓ H.weight.complexify.step n) (F.step p ⊓ W.complexify.step n))
    (hgB : ∀ p n, Strict (g.baseChange ℂ)
      (F.step p ⊓ W.complexify.step n) (H''.hodge.step p ⊓ H''.weight.complexify.step n)) :
    MixedHodgeMorphism H (mixedExtensionOfBifiltered H H'' W F f g he hi hs hfB hgB) :=
  mixedExtensionInclusion H H'' W F f g he hi hs
    (extension_weight_strict_of_bifiltered H.weight W H.hodge F f hfB)
    (extension_weight_strict_of_bifiltered W H''.weight F H''.hodge g hgB) hfB hgB

def mixedExtensionOfBifilteredProjection
    (H : MixedHodgeStructure V) (H'' : MixedHodgeStructure T)
    (W : IncreasingFiltration ℚ U) (F : DecreasingFiltration ℂ (Carrier U))
    (f : V →ₗ[ℚ] U) (g : U →ₗ[ℚ] T)
    (he : Function.Exact f g) (hi : Function.Injective f) (hs : Function.Surjective g)
    (hfB : ∀ p n, Strict (f.baseChange ℂ)
      (H.hodge.step p ⊓ H.weight.complexify.step n) (F.step p ⊓ W.complexify.step n))
    (hgB : ∀ p n, Strict (g.baseChange ℂ)
      (F.step p ⊓ W.complexify.step n) (H''.hodge.step p ⊓ H''.weight.complexify.step n)) :
    MixedHodgeMorphism (mixedExtensionOfBifiltered H H'' W F f g he hi hs hfB hgB) H'' :=
  mixedExtensionProjection H H'' W F f g he hi hs
    (extension_weight_strict_of_bifiltered H.weight W H.hodge F f hfB)
    (extension_weight_strict_of_bifiltered W H''.weight F H''.hodge g hgB) hfB hgB

end CodexAIGC.MixedHodge
