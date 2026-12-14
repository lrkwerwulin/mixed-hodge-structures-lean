/-
Coherent patching with a soft kernel, adapted from AxiomMath/Stacks
StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/SoftSheaves.lean
at c496df0d9beea9deaeabcea8492605f9a0a2313b (Apache-2.0).
-/
import CodexAIGCCompactPullbackSoft
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat
open scoped AlgebraicGeometry

namespace CodexAIGC.ProperBaseChange

variable {Z : TopCat.{0}} {R : Type} [CommRing R]

/-- A section of a sheaf of modules over the empty open set is zero. -/
theorem eq_zero_of_bot (F : Sheaf (ModuleCat.{0} R) Z) (s : ToType (F.obj.obj (op ⊥))) :
    s = 0 :=
  have : Subsingleton (ToType (F.obj.obj (op (⊥ : Opens Z)))) :=
    ModuleCat.isZero_iff_subsingleton.mp F.isTerminalOfEmpty.isZero
  Subsingleton.elim _ _

/-- Two sections of a sheaf agreeing on the intersection of their domains glue to a section on the
union. -/
theorem exists_glue_pair (F : Sheaf (ModuleCat.{0} R) Z) {V₁ V₂ : Opens Z}
    (s₁ : ToType (F.obj.obj (op V₁))) (s₂ : ToType (F.obj.obj (op V₂)))
    (h : s₁ |_ (V₁ ⊓ V₂) = s₂ |_ (V₁ ⊓ V₂)) :
    ∃ s : ToType (F.obj.obj (op (V₁ ⊔ V₂))), s |_ V₁ = s₁ ∧ s |_ V₂ = s₂ := by
  classical
  let f : Fin 2 → Opens Z := ![V₁, V₂]
  let sf : (i : Fin 2) → ToType (F.obj.obj (op (f i)))
  | 0 => s₁
  | 1 => s₂
  have hcompat : Presheaf.IsCompatible F.obj f sf := by
    simp only [Presheaf.IsCompatible, Fin.forall_fin_two]
    refine ⟨⟨rfl, h⟩, Eq.symm ?_, rfl⟩
    apply_fun (fun x ↦ Presheaf.restrictOpen x (V₂ ⊓ V₁) (le_of_eq (inf_comm _ _))) at h
    rwa [Presheaf.restrict_restrict, Presheaf.restrict_restrict] at h
  obtain ⟨s, hs, -⟩ := F.existsUnique_gluing' f (V₁ ⊔ V₂)
    (fun i ↦ homOfLE (by
      revert i
      rw [Fin.forall_fin_two]
      exact ⟨le_sup_left, le_sup_right⟩))
    (sup_le (le_iSup f 0) (le_iSup f 1)) sf hcompat
  exact ⟨s, hs 0, hs 1⟩

/-- Restriction of sections of a sheaf of modules commutes with sums. -/
theorem restrict_add {F : Presheaf (ModuleCat.{0} R) Z} {U V : Opens Z} (h : V ≤ U)
    (s t : ToType (F.obj (op U))) : (s + t) |_ₗ V ⟪h⟫ = s |_ₗ V ⟪h⟫ + t |_ₗ V ⟪h⟫ := by
  delta Presheaf.restrict
  exact map_add _ _ _

/-- Restriction of sections of a sheaf of modules commutes with differences. -/
theorem restrict_sub {F : Presheaf (ModuleCat.{0} R) Z} {U V : Opens Z} (h : V ≤ U)
    (s t : ToType (F.obj (op U))) : (s - t) |_ₗ V ⟪h⟫ = s |_ₗ V ⟪h⟫ - t |_ₗ V ⟪h⟫ := by
  delta Presheaf.restrict
  exact map_sub _ _ _

/-- **Correcting a lift by an extension of the difference.** If `σ` is a section of the kernel over
an overlap `D` whose image is the difference of two lifts `α` and `aj` of the same section, and if
a global section `τ` of the kernel restricts to `σ` on `V' ≤ D`, then correcting `aj` by `τ` makes
it agree with `α` on `V'`.

It is stated for a bare morphism of presheaves `f` rather than for the `f` of a short complex of
sheaves: the short-complex form would tie the two sheaves to the outer terms of one complex, which
the patching theorem below does not need, and the presheaf form applies to it unchanged. -/
theorem correction_agree {P Q : Presheaf (ModuleCat.{0} R) Z} (f : P ⟶ Q)
    {V W D V' : Opens Z} (hDV : D ≤ V) (hDW : D ≤ W) (hV'D : V' ≤ D)
    (α : ToType (Q.obj (op V))) (aj : ToType (Q.obj (op W)))
    (σ : ToType (P.obj (op D))) (τ : ToType (P.obj (op ⊤)))
    (hσ : f.app (op D) σ = α |_ₗ D ⟪hDV⟫ - aj |_ₗ D ⟪hDW⟫ )
    (hτ : τ |_ₗ V' ⟪le_top⟫ = σ |_ₗ V' ⟪hV'D⟫ ) :
    (aj + f.app (op W) (τ |_ₗ W ⟪le_top⟫ )) |_ₗ V' ⟪le_trans hV'D hDW⟫
      = α |_ₗ V' ⟪le_trans hV'D hDV⟫ := by
  have hV'W : V' ≤ W := le_trans hV'D hDW
  have hV'V : V' ≤ V := le_trans hV'D hDV
  calc (aj + f.app (op W) (τ |_ₗ W ⟪le_top⟫ )) |_ₗ V' ⟪hV'W⟫
      = aj |_ₗ V' ⟪hV'W⟫ + (f.app (op W) (τ |_ₗ W ⟪le_top⟫ )) |_ₗ V' ⟪hV'W⟫ :=
        restrict_add hV'W _ _
    _ = aj |_ₗ V' ⟪hV'W⟫ + f.app (op V') (τ |_ₗ V' ⟪le_top⟫ ) :=
        congrArg (fun z ↦ aj |_ₗ V' ⟪hV'W⟫ + z)
          ((Presheaf.map_restrict f hV'W (τ |_ₗ W ⟪le_top⟫ )).symm.trans
            (congrArg (fun z ↦ ConcreteCategory.hom (f.app (op V')) z)
              (Presheaf.restrict_restrict hV'W le_top τ)))
    _ = aj |_ₗ V' ⟪hV'W⟫ + f.app (op V') (σ |_ₗ V' ⟪hV'D⟫ ) :=
        congrArg (fun z ↦ aj |_ₗ V' ⟪hV'W⟫ + ConcreteCategory.hom (f.app (op V')) z) hτ
    _ = aj |_ₗ V' ⟪hV'W⟫ + (f.app (op D) σ) |_ₗ V' ⟪hV'D⟫ :=
        congrArg (fun z ↦ aj |_ₗ V' ⟪hV'W⟫ + z) (Presheaf.map_restrict f hV'D σ)
    _ = aj |_ₗ V' ⟪hV'W⟫ + (α |_ₗ D ⟪hDV⟫ - aj |_ₗ D ⟪hDW⟫ ) |_ₗ V' ⟪hV'D⟫ :=
        congrArg (fun z ↦ aj |_ₗ V' ⟪hV'W⟫ + Presheaf.restrict z (homOfLE hV'D)) hσ
    _ = aj |_ₗ V' ⟪hV'W⟫ + (α |_ₗ V' ⟪hV'V⟫ - aj |_ₗ V' ⟪hV'W⟫ ) :=
        congrArg (fun z ↦ aj |_ₗ V' ⟪hV'W⟫ + z)
          ((restrict_sub hV'D (α |_ₗ D ⟪hDV⟫ ) (aj |_ₗ D ⟪hDW⟫ )).trans
            (congrArg₂ (fun x y ↦ x - y) (Presheaf.restrict_restrict hV'D hDV α)
              (Presheaf.restrict_restrict hV'D hDW aj)))
    _ = α |_ₗ V' ⟪hV'V⟫ := by abel

/-- A set contained in `W` whose part outside `V'` lies in the open set `O` is contained in
`W ⊓ (V' ⊔ O)`. -/
private theorem subset_inf_sup_of_diff_subset {K : Set Z} {W V' : Opens Z} {O : Set Z}
    (hO : IsOpen O) (hKW : K ⊆ (W : Set Z)) (hKO : K \ (V' : Set Z) ⊆ O) :
    K ⊆ ((W ⊓ (V' ⊔ ⟨O, hO⟩) : Opens Z) : Set Z) := by
  intro x hx
  refine ⟨hKW hx, ?_⟩
  by_cases hx' : x ∈ (V' : Set Z)
  · exact Or.inl hx'
  · exact Or.inr (hKO ⟨hx, hx'⟩)

/-- Enlarging `V'` by two disjoint open sets inside `A` and `B` gives open sets meeting only
inside `V'`. -/
private theorem inf_sup_inf_sup_le_of_disjoint {A B V' : Opens Z} {O₁ O₂ : Set Z}
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (h : Disjoint O₁ O₂) :
    (A ⊓ (V' ⊔ ⟨O₁, hO₁⟩)) ⊓ (B ⊓ (V' ⊔ ⟨O₂, hO₂⟩)) ≤ V' := by
  intro x hx
  rcases hx.1.2 with h₁ | h₁
  · exact h₁
  · rcases hx.2.2 with h₂ | h₂
    · exact h₂
    · exact absurd h₂ (Set.disjoint_left.mp h h₁)

/-- **Sections of an module sheaf over one open set, as a functor**, at a coefficient universe
independent of the space. It is spelled as the composite `sheafToPresheaf ⋙ evaluation`, not as
`(sheafSections _ _).obj (op U)`, although the two are definitionally equal: it is the composite
spelling whose additivity and preservation of finite limits are available from those of its two
factors by instance search. -/
abbrev sectionsAtFunctor (R : Type) [CommRing R] (Z : TopCat.{0}) (U : Opens Z) :
    Sheaf (Opens.grothendieckTopology Z) (ModuleCat.{0} R) ⥤ (ModuleCat.{0} R) :=
  sheafToPresheaf (Opens.grothendieckTopology Z) (ModuleCat.{0} R) ⋙
    (evaluation (Opens Z)ᵒᵖ (ModuleCat.{0} R)).obj (op U)

variable {S : ShortComplex (Sheaf (Opens.grothendieckTopology Z) (ModuleCat.{0} R))}

/-- **A section of the middle term of a short exact sequence of abelian sheaves killed by the
second map comes from the first**, at a coefficient universe independent of the space. This is
`TopCat.Sheaf.sections_exact_of_left_exact`, whose coefficient universe is forced equal to the
space's, re-derived from left exactness of evaluation at the open set. -/
theorem exists_preimage_of_app_eq_zero (hS : S.ShortExact) (U : Opens Z)
    (y : ToType (S.X₂.obj.obj (op U))) (hy : S.g.hom.app (op U) y = 0) :
    ∃ x : ToType (S.X₁.obj.obj (op U)), S.f.hom.app (op U) x = y :=
  (ShortComplex.moduleCat_exact_iff (S.map (sectionsAtFunctor R Z U))).mp
    ((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
      (sectionsAtFunctor R Z U)).mp inferInstance S hS).1 y hy

/-- The composite of the two maps of a short complex of sheaves vanishes on sections, at a
coefficient universe independent of the space. -/
theorem app_comp_eq_zero
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology Z) (ModuleCat.{0} R))) (U : Opens Z)
    (y : ToType (S.X₁.obj.obj (op U))) :
    S.g.hom.app (op U) (S.f.hom.app (op U) y) = 0 := by
  calc S.g.hom.app (op U) (S.f.hom.app (op U) y)
      = ConcreteCategory.hom (S.f.hom.app (op U) ≫ S.g.hom.app (op U)) y :=
        (ConcreteCategory.comp_apply _ _ y).symm
    _ = 0 :=
        (ConcreteCategory.congr_hom (S.map (sectionsAtFunctor R Z U)).zero y).trans
          (by simp)

/-- Two lifts of a section of `S₃` along `S.g`, over `V₁` and `V₂`, that agree on `V₁ ⊓ V₂` glue
to a lift over `V₁ ⊔ V₂`. -/
private theorem exists_lift_sup_of_restrict_eq {U₀ V₁ V₂ : Opens Z}
    (b : ToType (S.X₃.obj.obj (op U₀)))
    (h₁ : V₁ ≤ U₀) (h₂ : V₂ ≤ U₀) (a₁ : ToType (S.X₂.obj.obj (op V₁)))
    (a₂ : ToType (S.X₂.obj.obj (op V₂))) (ha₁ : S.g.hom.app (op V₁) a₁ = b |_ₗ V₁ ⟪h₁⟫ )
    (ha₂ : S.g.hom.app (op V₂) a₂ = b |_ₗ V₂ ⟪h₂⟫ ) (h : a₁ |_ (V₁ ⊓ V₂) = a₂ |_ (V₁ ⊓ V₂)) :
    ∃ α : ToType (S.X₂.obj.obj (op (V₁ ⊔ V₂))),
      S.g.hom.app (op (V₁ ⊔ V₂)) α = b |_ₗ (V₁ ⊔ V₂) ⟪sup_le h₁ h₂⟫ := by
  obtain ⟨β, hβ₁, hβ₂⟩ := exists_glue_pair (R := R) S.X₂ a₁ a₂ h
  refine ⟨β, TopCat.Sheaf.eq_of_locally_eq₂ S.X₃ (homOfLE (le_sup_left : V₁ ≤ _))
    (homOfLE (le_sup_right : V₂ ≤ _)) le_rfl _ _ ?_ ?_⟩
  · exact (Presheaf.map_restrict S.g.hom le_sup_left β).symm.trans
      ((congrArg (fun z ↦ ConcreteCategory.hom (S.g.hom.app (op V₁)) z) hβ₁).trans
        (ha₁.trans (Presheaf.restrict_restrict le_sup_left (sup_le h₁ h₂) b).symm))
  · exact (Presheaf.map_restrict S.g.hom le_sup_right β).symm.trans
      ((congrArg (fun z ↦ ConcreteCategory.hom (S.g.hom.app (op V₂)) z) hβ₂).trans
        (ha₂.trans (Presheaf.restrict_restrict le_sup_right (sup_le h₁ h₂) b).symm))

/-- **The patching step for a soft kernel.** Let `0 ⟶ S₁ ⟶ S₂ ⟶ S₃ ⟶ 0` be a short exact sequence
of sheaves of abelian groups on a normal space with `S₁` soft, and let `b` be a section of `S₃`
over an open set `U₀`. Given a finite family of closed sets `K i`, each contained in an open set
`W i ≤ U₀` over which `b` lifts to `S₂`, the section `b` lifts to `S₂` over an open neighbourhood
of the union of those closed sets.

The lifts are corrected and glued two at a time: softness of `S₁` extends the difference of two
lifts from a neighbourhood of the overlap of the two closed sets, and normality shrinks the two
open sets so that they meet only where the corrected lifts agree. -/
theorem exists_lift_of_finset [NormalSpace Z] (hS : S.ShortExact) (hsoft : IsSoft S.X₁)
    {U₀ : Opens Z} (b : ToType (S.X₃.obj.obj (op U₀))) {ι : Type*} {K : ι → Set Z}
    (hK : ∀ i, IsClosed (K i)) {W : ι → Opens Z} (hKW : ∀ i, K i ⊆ (W i : Set Z))
    (hWU : ∀ i, W i ≤ U₀) (a : ∀ i, ToType (S.X₂.obj.obj (op (W i))))
    (ha : ∀ i, S.g.hom.app (op (W i)) (a i) = b |_ₗ (W i) ⟪hWU i⟫ ) (t : Finset ι) :
    ∃ (V : Opens Z) (hV : V ≤ U₀), (∀ i ∈ t, K i ⊆ (V : Set Z)) ∧
      ∃ α : ToType (S.X₂.obj.obj (op V)), S.g.hom.app (op V) α = b |_ₗ V ⟪hV⟫ := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      refine ⟨⊥, bot_le, by simp, 0, ?_⟩
      rw [map_zero]
      exact (eq_zero_of_bot S.X₃ _).symm
  | @insert j t _ ih =>
      obtain ⟨V, hV, hcov, α, hα⟩ := ih
      have hPclosed : IsClosed (⋃ i ∈ t, K i) := isClosed_biUnion_finset fun i _ ↦ hK i
      have hPV : (⋃ i ∈ t, K i) ⊆ (V : Set Z) := Set.iUnion₂_subset hcov
      have hDV : V ⊓ W j ≤ V := inf_le_left
      have hDW : V ⊓ W j ≤ W j := inf_le_right
      -- on the overlap the difference of the two lifts is a section of the kernel
      have hdg : S.g.hom.app (op (V ⊓ W j))
          ((α |_ₗ (V ⊓ W j) ⟪hDV⟫ ) - ((a j) |_ₗ (V ⊓ W j) ⟪hDW⟫ )) = 0 := by
        rw [map_sub, Presheaf.map_restrict, Presheaf.map_restrict, hα, ha j,
          Presheaf.restrict_restrict, Presheaf.restrict_restrict, sub_self]
      obtain ⟨σ, hσ⟩ := exists_preimage_of_app_eq_zero (R := R) hS (V ⊓ W j) _ hdg
      -- softness extends that difference from a neighbourhood of the overlap of the closed sets
      obtain ⟨τ, V', hV'D, hKV', hτ⟩ :=
        hsoft ((⋃ i ∈ t, K i) ∩ K j) (hPclosed.inter (hK j)) (V ⊓ W j)
          (fun x hx ↦ ⟨hPV hx.1, hKW j hx.2⟩) σ
      have hV'V : V' ≤ V := le_trans hV'D hDV
      have hV'W : V' ≤ W j := le_trans hV'D hDW
      have hagree := correction_agree S.f.hom hDV hDW hV'D α (a j) σ τ hσ hτ
      have ha'g : S.g.hom.app (op (W j))
          (a j + S.f.hom.app (op (W j)) (τ |_ₗ (W j) ⟪le_top⟫ )) = b |_ₗ (W j) ⟪hWU j⟫ := by
        rw [map_add, ha j, app_comp_eq_zero, add_zero]
      -- normality shrinks the two open sets so that they meet only inside `V'`
      obtain ⟨O₁, O₂, hO₁, hO₂, hPO₁, hKO₂, hOdisj⟩ :=
        normal_separation (hPclosed.sdiff V'.2) ((hK j).sdiff V'.2)
          (Set.disjoint_left.mpr fun x hx hx' ↦ hx.2 (hKV' ⟨hx.1, hx'.1⟩))
      have hV₁V : V ⊓ (V' ⊔ ⟨O₁, hO₁⟩) ≤ V := inf_le_left
      have hV₂W : W j ⊓ (V' ⊔ ⟨O₂, hO₂⟩) ≤ W j := inf_le_left
      have hmeet := inf_sup_inf_sup_le_of_disjoint (A := V) (B := W j) (V' := V') hO₁ hO₂ hOdisj
      obtain ⟨β, hβ⟩ := exists_lift_sup_of_restrict_eq (S := S) b (hV₁V.trans hV)
        (hV₂W.trans (hWU j)) (α |_ₗ _ ⟪hV₁V⟫)
        ((a j + S.f.hom.app (op (W j)) (τ |_ₗ (W j) ⟪le_top⟫ )) |_ₗ _ ⟪hV₂W⟫)
        (by rw [Presheaf.map_restrict, hα, Presheaf.restrict_restrict])
        (by rw [Presheaf.map_restrict, ha'g, Presheaf.restrict_restrict])
        (((Presheaf.restrict_restrict inf_le_left hV₁V α).trans
          ((Presheaf.restrict_restrict hmeet hV'V α).symm.trans
            (congrArg (fun z ↦ Presheaf.restrict z (homOfLE hmeet)) hagree.symm))).trans
          ((Presheaf.restrict_restrict hmeet hV'W _).trans
            (Presheaf.restrict_restrict inf_le_right hV₂W _).symm))
      refine ⟨_, _, fun i hi x hx ↦ ?_, β, hβ⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Or.inr (subset_inf_sup_of_diff_subset hO₂ (hKW i) hKO₂ hx)
      · exact Or.inl (subset_inf_sup_of_diff_subset hO₁ hPV hPO₁ (Set.mem_biUnion hi' hx))

section Compact

variable [CompactSpace Z] [T2Space Z]

/-- **Lifting a section near a compact set.** On a compact Hausdorff space, a section of `S₃` over
an open set `U₀` lifts to `S₂` over an open neighbourhood of any compact subset of `U₀`, provided
the kernel `S₁` is soft.

Local liftability is `CategoryTheory.Presheaf.imageSieve_mem` for the locally surjective `S.g`;
regularity shrinks each open set to a closed neighbourhood and compactness makes the family finite,
after which `exists_lift_of_finset` patches the lifts. -/
theorem exists_lift_of_isSoft_of_isCompact (hS : S.ShortExact) (hsoft : IsSoft S.X₁)
    {U₀ : Opens Z} (b : ToType (S.X₃.obj.obj (op U₀))) {L : Set Z} (hL : IsCompact L)
    (hLU : L ⊆ (U₀ : Set Z)) :
    ∃ (V : Opens Z) (hV : V ≤ U₀), L ⊆ (V : Set Z) ∧
      ∃ α : ToType (S.X₂.obj.obj (op V)), S.g.hom.app (op V) α = b |_ₗ V ⟪hV⟫ := by
  classical
  have _hls : CategoryTheory.Sheaf.IsLocallySurjective S.g :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' (ModuleCat.{0} R) S.g).2 hS.epi_g
  have key : ∀ z : Z, ∃ (W : Opens Z) (hWU : W ≤ U₀) (C : Set Z), IsClosed C ∧
      C ⊆ (W : Set Z) ∧ (z ∈ L → C ∈ nhds z) ∧ ∃ aw : ToType (S.X₂.obj.obj (op W)),
        S.g.hom.app (op W) aw = b |_ₗ W ⟪hWU⟫ := by
    intro z
    by_cases hz : z ∈ L
    · obtain ⟨W, f, ⟨aw, haw⟩, hzW⟩ :=
        Presheaf.imageSieve_mem (Opens.grothendieckTopology Z) S.g.hom b z (hLU hz)
      obtain ⟨C, hCnhd, hCclosed, hCW⟩ := exists_mem_nhds_isClosed_subset (W.2.mem_nhds hzW)
      refine ⟨W, f.le, C, hCclosed, hCW, fun _ ↦ hCnhd, aw, haw.trans ?_⟩
      exact congrArg (fun g : W ⟶ U₀ ↦ ConcreteCategory.hom (S.X₃.obj.map g.op) b)
        (Subsingleton.elim f (homOfLE f.le))
    · refine ⟨⊥, bot_le, ∅, isClosed_empty, Set.empty_subset _, fun h ↦ absurd h hz, 0, ?_⟩
      rw [map_zero]
      exact (eq_zero_of_bot S.X₃ _).symm
  choose W hWU C hCclosed hCW hCnhd aw haw using key
  obtain ⟨tfin, -, hcover⟩ := hL.elim_nhds_subcover C fun z hz ↦ hCnhd z hz
  obtain ⟨V, hV, hcov, α, hα⟩ :=
    exists_lift_of_finset (R := R) hS hsoft b hCclosed hCW hWU aw haw tfin
  exact ⟨V, hV, hcover.trans (Set.iUnion₂_subset hcov), α, hα⟩

/-- **Global sections are exact on a short exact sequence with soft kernel**, on a compact
Hausdorff space. This is the content of the acyclicity of soft sheaves. -/
theorem surjective_sections_of_isSoft (hS : S.ShortExact) (hsoft : IsSoft S.X₁) :
    Function.Surjective
      (ConcreteCategory.hom (S.g.hom.app (op (⊤ : Opens Z)))) := by
  intro b
  obtain ⟨V, hV, hLV, α, hα⟩ :=
    exists_lift_of_isSoft_of_isCompact (R := R) hS hsoft b (L := Set.univ) isCompact_univ
      (by simp)
  obtain rfl : V = ⊤ := eq_top_iff.mpr fun x _ ↦ hLV (Set.mem_univ x)
  exact ⟨α, hα.trans (Presheaf.restrict_self b)⟩

/-- **The quotient of a soft sheaf by a soft subsheaf is soft**, on a compact Hausdorff space.
This is the second half of the dimension-shifting argument for the acyclicity of soft sheaves. -/
theorem IsSoft.of_shortExact (hS : S.ShortExact) (h₁ : IsSoft S.X₁) (h₂ : IsSoft S.X₂) :
    IsSoft S.X₃ := by
  intro K hKclosed U hKU s
  obtain ⟨V, hVU, hKV, α, hα⟩ :=
    exists_lift_of_isSoft_of_isCompact (R := R) hS h₁ s hKclosed.isCompact hKU
  obtain ⟨u, V', hV'V, hKV', hu⟩ := h₂ K hKclosed V hKV α
  refine ⟨S.g.hom.app (op ⊤) u, V', le_trans hV'V hVU, hKV', ?_⟩
  exact (Presheaf.map_restrict S.g.hom (le_top : V' ≤ ⊤) u).symm.trans
    ((congrArg (fun t ↦ ConcreteCategory.hom (S.g.hom.app (op V')) t) hu).trans
      ((Presheaf.map_restrict S.g.hom hV'V α).trans
        ((congrArg
          (fun t ↦ ConcreteCategory.hom (S.X₃.obj.map (homOfLE hV'V).op) t) hα).trans
          (Presheaf.restrict_restrict hV'V hVU s))))

end Compact

#print axioms surjective_sections_of_isSoft
#print axioms IsSoft.of_shortExact

end CodexAIGC.ProperBaseChange
