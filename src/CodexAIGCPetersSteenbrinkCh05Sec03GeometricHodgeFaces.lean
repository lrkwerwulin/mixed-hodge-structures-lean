import CodexAIGCPetersSteenbrinkCh05Sec03NativeLogFaces

/-!
# Actual Hodge-filtered faces of the geometric logarithmic diagram

The native Chapter-IV Hodge filtration is the stupid filtration of the
integer-graded logarithmic de Rham complex. Its pushforward inclusion is
monic, is an isomorphism in degrees at least p, and has zero source below p.
Consequently the already specified native geometric face has a unique lift
between the actual F^p subcomplexes. These lifts, their inclusions and the
decreasing transition maps form genuine natural transformations.

All proofs here use these actual inclusions. There is no independently
chosen horizontal map, no rational-face claim, and no derived-totalization
or full mixed-Hodge-complex existence claim. The two strict native face
coherence obligations in NativeLogFaces remain inherited.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000

open CategoryTheory CategoryTheory.Limits Opposite

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.MixedHodge.NativeModuleSheaves

/-- A map lifts uniquely between two actual stupid-filtration inclusions.
The component construction is the same monomorphism-cancellation argument
as the existing SubcomplexOfDegreeSubobjects.exists_lift interface. -/
private theorem exists_stupidLift {A : Type*} [Category A] [Abelian A]
    {K C E D : CochainComplex A ℤ} (u : C ⟶ D) (s : K ⟶ C) (t : E ⟶ D)
    [Mono t] (p : ℤ)
    (hK : ∀ n : ℤ, n < p → IsZero (K.X n))
    (hE : ∀ n : ℤ, p ≤ n → IsIso (t.f n)) :
    ∃! v : K ⟶ E, v ≫ t = s ≫ u := by
  classical
  let l (n : ℤ) : K.X n ⟶ E.X n :=
    if hn : p ≤ n then by
      letI := hE n hn
      exact s.f n ≫ u.f n ≫ inv (t.f n)
    else 0
  have hl (n : ℤ) : l n ≫ t.f n = s.f n ≫ u.f n := by
    by_cases hn : p ≤ n
    · letI := hE n hn
      simp only [l, dif_pos hn, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    · simp only [l, dif_neg hn, zero_comp]
      exact (hK n (by omega)).eq_of_src _ _
  let v : K ⟶ E := {
    f := l
    comm' := by
      intro i j hij
      apply (cancel_mono (t.f j)).1
      rw [Category.assoc, ← t.comm i j, ← Category.assoc, hl i,
        Category.assoc, u.comm i j, ← Category.assoc, s.comm i j,
        Category.assoc, ← hl j, ← Category.assoc] }
  have hv : v ≫ t = s ≫ u := by
    apply HomologicalComplex.hom_ext
    intro n
    exact hl n
  refine ⟨v, hv, ?_⟩
  intro w hw
  exact (cancel_mono t).1 (hw.trans hv.symm)

namespace LogPairLevel

variable {Y : TopCat} (L : LogPairLevel Y)

/-- The existing ordinary pushforward of the actual Hodge inclusion is monic. -/
instance pushforwardHodgeInclusion_mono (q : ℕ) (p : ℤ) :
    Mono (L.pushforwardHodgeInclusion q p) := by
  let P := TopCat.Sheaf.pushforward (ModuleCat ℂ) L.augmentation
  letI : P.IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat ℂ) L.augmentation).isRightAdjoint
  apply HomologicalComplex.mono_of_mono_f
  intro n
  change Mono (P.map ((L.unshiftedHodge q p).arrow.f n))
  infer_instance

/-- Ordinary pushforward keeps the zero terms of the stupid filtration. -/
theorem pushforwardHodge_zero (q : ℕ) (p n : ℤ) (hn : n < p) :
    IsZero ((L.pushforwardHodge q p).X n) := by
  let P := TopCat.Sheaf.pushforward (ModuleCat ℂ) L.augmentation
  let D := L.compactification.divisor.analytic
  change IsZero (P.obj ((stupidSubcomplex (logarithmicDeRham D) p :
    CochainComplex (ModuleSheaf ℂ L.compactification.ambient.analytic.space) ℤ).X n))
  exact P.map_isZero
    ((Classical.choose_spec (exists_stupidSubcomplex (logarithmicDeRham D) p) n).2 hn)

/-- In degrees n ≥ p the actual Hodge inclusion is an isomorphism. -/
theorem pushforwardHodgeInclusion_isIso (q : ℕ) (p n : ℤ) (hn : p ≤ n) :
    IsIso ((L.pushforwardHodgeInclusion q p).f n) := by
  let P := TopCat.Sheaf.pushforward (ModuleCat ℂ) L.augmentation
  let D := L.compactification.divisor.analytic
  letI : IsIso ((stupidSubcomplex (logarithmicDeRham D) p).arrow.f n) :=
    (Classical.choose_spec (exists_stupidSubcomplex (logarithmicDeRham D) p) n).1 hn
  change IsIso (P.map ((stupidSubcomplex (logarithmicDeRham D) p).arrow.f n))
  infer_instance

/-- The actual decreasing Hodge steps admit a unique inclusion-compatible map. -/
theorem exists_unique_hodgeTransition (n : ℕ) {p q : ℤ} (h : p ≤ q) :
    ∃! v : L.pushforwardHodge n q ⟶ L.pushforwardHodge n p,
      v ≫ L.pushforwardHodgeInclusion n p = L.pushforwardHodgeInclusion n q := by
  simpa only [Category.comp_id] using
    exists_stupidLift (𝟙 L.pushforwardNative)
      (L.pushforwardHodgeInclusion n q) (L.pushforwardHodgeInclusion n p) q
      (fun i hi => L.pushforwardHodge_zero n q i hi)
      (fun i hi => L.pushforwardHodgeInclusion_isIso n p i (le_trans h hi))

def hodgeTransition (n : ℕ) {p q : ℤ} (h : p ≤ q) :
    L.pushforwardHodge n q ⟶ L.pushforwardHodge n p :=
  Classical.choose (L.exists_unique_hodgeTransition n h)

@[reassoc] theorem hodgeTransition_inclusion (n : ℕ) {p q : ℤ} (h : p ≤ q) :
    L.hodgeTransition n h ≫ L.pushforwardHodgeInclusion n p =
      L.pushforwardHodgeInclusion n q :=
  (Classical.choose_spec (L.exists_unique_hodgeTransition n h)).1

@[simp] theorem hodgeTransition_refl (n : ℕ) (p : ℤ) :
    L.hodgeTransition n (le_refl p) = 𝟙 _ := by
  apply (cancel_mono (L.pushforwardHodgeInclusion n p)).1
  rw [L.hodgeTransition_inclusion, Category.id_comp]

theorem hodgeTransition_trans (n : ℕ) {p q r : ℤ} (h : p ≤ q) (k : q ≤ r) :
    L.hodgeTransition n (le_trans h k) =
      L.hodgeTransition n k ≫ L.hodgeTransition n h := by
  apply (cancel_mono (L.pushforwardHodgeInclusion n p)).1
  rw [L.hodgeTransition_inclusion, Category.assoc, L.hodgeTransition_inclusion,
    L.hodgeTransition_inclusion]

end LogPairLevel

namespace GeometricLogFaces

variable {Y : TopCat} {L : SemiSimplicialLogPair Y} (G : GeometricLogFaces L)

/-- The prescribed geometric native face has a unique lift to actual F^p. -/
theorem exists_unique_hodgeFace (p : ℤ) {q r : SemiSimplexCategory} (f : q ⟶ r) :
    ∃! v : (L.level q).pushforwardHodge q.len p ⟶
        (L.level r).pushforwardHodge r.len p,
      v ≫ (L.level r).pushforwardHodgeInclusion r.len p =
        (L.level q).pushforwardHodgeInclusion q.len p ≫ G.nativeFace f := by
  exact exists_stupidLift (G.nativeFace f)
    ((L.level q).pushforwardHodgeInclusion q.len p)
    ((L.level r).pushforwardHodgeInclusion r.len p) p
    (fun n hn => (L.level q).pushforwardHodge_zero q.len p n hn)
    (fun n hn => (L.level r).pushforwardHodgeInclusion_isIso r.len p n hn)

/-- The uniquely specified restriction of the actual face, with unshifted p. -/
def hodgeFace (p : ℤ) {q r : SemiSimplexCategory} (f : q ⟶ r) :
    (L.level q).pushforwardHodge q.len p ⟶ (L.level r).pushforwardHodge r.len p :=
  Classical.choose (G.exists_unique_hodgeFace p f)

@[reassoc] theorem hodgeFace_inclusion (p : ℤ) {q r : SemiSimplexCategory} (f : q ⟶ r) :
    G.hodgeFace p f ≫ (L.level r).pushforwardHodgeInclusion r.len p =
      (L.level q).pushforwardHodgeInclusion q.len p ≫ G.nativeFace f :=
  (Classical.choose_spec (G.exists_unique_hodgeFace p f)).1

theorem hodgeFace_unique (p : ℤ) {q r : SemiSimplexCategory} (f : q ⟶ r)
    (v : (L.level q).pushforwardHodge q.len p ⟶ (L.level r).pushforwardHodge r.len p)
    (hv : v ≫ (L.level r).pushforwardHodgeInclusion r.len p =
      (L.level q).pushforwardHodgeInclusion q.len p ≫ G.nativeFace f) :
    v = G.hodgeFace p f :=
  (Classical.choose_spec (G.exists_unique_hodgeFace p f)).2 v hv

@[simp] theorem hodgeFace_id (p : ℤ) (q : SemiSimplexCategory) :
    G.hodgeFace p (𝟙 q) = 𝟙 _ := by
  apply (cancel_mono ((L.level q).pushforwardHodgeInclusion q.len p)).1
  rw [G.hodgeFace_inclusion, G.nativeFace_id, Category.comp_id, Category.id_comp]

theorem hodgeFace_comp (p : ℤ) {q r s : SemiSimplexCategory}
    (f : q ⟶ r) (g : r ⟶ s) :
    G.hodgeFace p (f ≫ g) = G.hodgeFace p f ≫ G.hodgeFace p g := by
  apply (cancel_mono ((L.level s).pushforwardHodgeInclusion s.len p)).1
  rw [G.hodgeFace_inclusion, G.nativeFace_comp, Category.assoc,
    G.hodgeFace_inclusion, G.hodgeFace_inclusion_assoc]

/-- Genuine semi-cosimplicial F^p with the original actual level objects. -/
def hodgeCochains (p : ℤ) : SemiSimplexCategory ⥤
    CochainComplex (ModuleSheaf ℂ Y) ℤ where
  obj q := (L.level q).pushforwardHodge q.len p
  map f := G.hodgeFace p f
  map_id q := G.hodgeFace_id p q
  map_comp f g := G.hodgeFace_comp p f g

/-- The canonical inclusion is natural for the actual geometric faces. -/
def hodgeInclude (p : ℤ) : G.hodgeCochains p ⟶ G.nativeCochains where
  app q := (L.level q).pushforwardHodgeInclusion q.len p
  naturality _ _ f := G.hodgeFace_inclusion p f

@[simp] theorem hodgeCochains_map (p : ℤ) {q r : SemiSimplexCategory} (f : q ⟶ r) :
    (G.hodgeCochains p).map f = G.hodgeFace p f := rfl

@[simp] theorem hodgeInclude_app (p : ℤ) (q : SemiSimplexCategory) :
    (G.hodgeInclude p).app q = (L.level q).pushforwardHodgeInclusion q.len p := rfl

/-- Decreasing Hodge transitions commute with the geometric horizontal maps. -/
def hodgeAntitone {p q : ℤ} (h : p ≤ q) : G.hodgeCochains q ⟶ G.hodgeCochains p where
  app r := (L.level r).hodgeTransition r.len h
  naturality a b f := by
    apply (cancel_mono ((L.level b).pushforwardHodgeInclusion b.len p)).1
    change (G.hodgeFace q f ≫ (L.level b).hodgeTransition b.len h) ≫ _ =
      ((L.level a).hodgeTransition a.len h ≫ G.hodgeFace p f) ≫ _
    rw [Category.assoc, LogPairLevel.hodgeTransition_inclusion, G.hodgeFace_inclusion,
      Category.assoc, G.hodgeFace_inclusion, ← Category.assoc,
      LogPairLevel.hodgeTransition_inclusion]

theorem hodgeAntitone_agrees {p q : ℤ} (h : p ≤ q) :
    G.hodgeAntitone h ≫ G.hodgeInclude p = G.hodgeInclude q := by
  apply NatTrans.ext
  funext r
  exact (L.level r).hodgeTransition_inclusion r.len h

@[simp] theorem hodgeAntitone_refl (p : ℤ) :
    G.hodgeAntitone (le_refl p) = 𝟙 (G.hodgeCochains p) := by
  apply NatTrans.ext
  funext r
  exact (L.level r).hodgeTransition_refl r.len p

theorem hodgeAntitone_trans {p q r : ℤ} (h : p ≤ q) (k : q ≤ r) :
    G.hodgeAntitone (le_trans h k) = G.hodgeAntitone k ≫ G.hodgeAntitone h := by
  apply NatTrans.ext
  funext s
  exact (L.level s).hodgeTransition_trans s.len h k

end GeometricLogFaces
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
