import CodexAIGCLogWeightPresheafComplex
import CodexAIGCLogWeightQuotientTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.LogWeightPresheafInclusion

open CategoryTheory CategoryTheory.Limits HomologicalComplex
  TopologicalSpace Opposite
  MixedHodge.NativeModuleSheaves MixedHodge.PetersSteenbrink.Ch04
  LogWeightPresheafComplex LogWeightQuotientTransport

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private abbrev Z := sectionsToSheaf X
private abbrev F : LogWeightPresheafComplex.P (X := X) ⥤ ModuleSheaf ℂ X.space :=
  SheafifiedLocalExactness.sheafify ℂ X.space
local instance : (F (X := X)).PreservesZeroMorphisms :=
  inferInstanceAs ((SheafifiedLocalExactness.sheafify ℂ X.space).PreservesZeroMorphisms)

local instance : (F (X := X)).PreservesMonomorphisms :=
  inferInstanceAs ((SheafifiedLocalExactness.sheafify ℂ X.space).PreservesMonomorphisms)

private abbrev E := ComplexShape.embeddingUpNat

@[reassoc]
private theorem map_inv_hom {A B : LogWeightPresheafComplex.P (X := X)} (e : A ≅ B) :
    (F (X := X)).map e.inv ≫ (F (X := X)).map e.hom = 𝟙 _ :=
  ((F (X := X)).mapIso e).inv_hom_id

private def forgetWeight (m : ℤ) (p : ℕ) : logWeightPresheaf D p m ⟶ logFormPresheaf D p where
  app V := ModuleCat.ofHom (logWeightSubmodule D V.unop p m).subtype
  naturality := by
    intro V W f
    apply ModuleCat.hom_ext
    rfl

private def derivative (p : ℕ) : logFormPresheaf D p ⟶ logFormPresheaf D (p+1) where
  app V := ModuleCat.ofHom (logFormDerivative D V.unop p)
  naturality := by
    intro V W f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact LinearMap.congr_fun
      (formDerivative_restrict X (Set.inter_subset_inter_left _ (leOfHom f.unop)) p) a.val

@[reassoc]
private theorem naturality_nat (m : ℤ) (h : ClosedUnderDerivative D m) (p : ℕ) :
    (F (X := X)).map ((natComplex D m h).d p (p+1)) ≫ logWeightSheafInclusion D (p+1) m =
      logWeightSheafInclusion D p m ≫ logDifferential D p := by
  let F := F (X := X)
  have hraw : (natComplex D m h).d p (p+1) ≫ forgetWeight D m (p+1) =
      forgetWeight D m p ≫ derivative D p := by
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact differential_value D m h p V.unop a
  change F.map _ ≫ F.map (forgetWeight D m (p+1)) =
    F.map (forgetWeight D m p) ≫ F.map (derivative D p)
  rw [← F.map_comp,← F.map_comp,hraw]

private abbrev termIso (m : ℤ) (h : ClosedUnderDerivative D m) {n : ℤ} {p : ℕ}
    (hn : E.f p = n) :
    (intComplex D m h).X n ≅ logWeightPresheaf D p m :=
  (natComplex D m h).extendXIso E hn

private abbrev ambientIso (p : ℕ) {n : ℤ} (hn : E.f p = n) :
    (logarithmicDeRham D).X n ≅ logarithmicFormSheaf D p :=
  (logarithmicDeRhamNat D).extendXIso E hn

private theorem component_exists (m : ℤ) (h : ClosedUnderDerivative D m) (n : ℤ) :
    ∃ f : ((Z (X := X)).obj (intComplex D m h)).X n ⟶ (logarithmicDeRham D).X n,
      ∀ p (hp : E.f p = n), f =
        (F (X := X)).map (termIso D m h hp).hom ≫ logWeightSheafInclusion D p m ≫ (ambientIso D p hp).inv := by
  by_cases hn : 0 ≤ n
  · obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le hn
    refine ⟨(F (X := X)).map (termIso D m h (rfl : E.f p = (p : ℤ))).hom ≫
      logWeightSheafInclusion D p m ≫ (ambientIso D p rfl).inv,?_⟩
    intro q hq
    have hqp : q = p := Int.ofNat.inj hq
    subst q
    rfl
  refine ⟨0,fun p hp => ?_⟩
  change (p : ℤ) = n at hp
  omega

private def component (m : ℤ) (h : ClosedUnderDerivative D m) (n : ℤ) :
    ((Z (X := X)).obj (intComplex D m h)).X n ⟶ (logarithmicDeRham D).X n :=
  Classical.choose (component_exists D m h n)

private theorem component_nat (m : ℤ) (h : ClosedUnderDerivative D m) (p : ℕ) :
    component D m h (p : ℤ) =
      (F (X := X)).map (termIso D m h (rfl : E.f p = (p : ℤ))).hom ≫
        logWeightSheafInclusion D p m ≫ (logarithmicTermIso D p).inv :=
  Classical.choose_spec (component_exists D m h (p : ℤ)) p rfl

private theorem negative_source (m : ℤ) (h : ClosedUnderDerivative D m) (n : ℤ) (hn : n < 0) :
    IsZero (((Z (X := X)).obj (intComplex D m h)).X n) :=
  (F (X := X)).map_isZero ((natComplex D m h).isZero_extend_X E n (fun p hp => by
    change (p : ℤ) = n at hp
    omega))

/-- The sheafification of the raw weight complex maps to the original
logarithmic de Rham complex by the original sectionwise inclusions. -/
def inclusion (m : ℤ) (h : ClosedUnderDerivative D m) :
    (Z (X := X)).obj (intComplex D m h) ⟶ logarithmicDeRham D where
  f := component D m h
  comm' := by
    intro i j hij
    by_cases hi : 0 ≤ i
    · obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le hi
      change (p : ℤ)+1 = j at hij
      have hj : ((p+1 : ℕ) : ℤ) = j := by exact_mod_cast hij
      clear hij
      subst j
      rw [component_nat D m h p,component_nat D m h (p+1)]
      change _ ≫ ((logarithmicDeRhamNat D).extend E).d (p : ℤ) ((p+1 : ℕ) : ℤ) =
        (F (X := X)).map (((natComplex D m h).extend E).d (p : ℤ) ((p+1 : ℕ) : ℤ)) ≫ _
      have hAmbient : ((logarithmicDeRhamNat D).extend E).d (p : ℤ) ((p+1 : ℕ) : ℤ) =
          (logarithmicTermIso D p).hom ≫ (logarithmicDeRhamNat D).d p (p+1) ≫
            (logarithmicTermIso D (p+1)).inv :=
        extend_d_eq (logarithmicDeRhamNat D) E
          (rfl : E.f p = (p : ℤ)) (rfl : E.f (p+1) = ((p+1 : ℕ) : ℤ))
      have hWeight : ((natComplex D m h).extend E).d (p : ℤ) ((p+1 : ℕ) : ℤ) =
          (termIso D m h (rfl : E.f p = (p : ℤ))).hom ≫ (natComplex D m h).d p (p+1) ≫
            (termIso D m h (rfl : E.f (p+1) = ((p+1 : ℕ) : ℤ))).inv :=
        extend_d_eq (natComplex D m h) E
          (rfl : E.f p = (p : ℤ)) (rfl : E.f (p+1) = ((p+1 : ℕ) : ℤ))
      have hD : (logarithmicDeRhamNat D).d p (p+1) = logDifferential D p :=
        CochainComplex.of_d (logarithmicFormSheaf D) (logDifferential D) p
      rw [hAmbient,hWeight,hD]
      simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc, map_inv_hom_assoc,
        naturality_nat_assoc D m h p]
    · exact (negative_source D m h i (by omega)).eq_of_src _ _

private theorem inclusion_term_mono (m : ℤ) (p : ℕ) : Mono (logWeightSheafInclusion D p m) := by
  let j := forgetWeight D m p
  haveI : ∀ (U : (Opens X.space)ᵒᵖ), Mono (j.app U) := fun U =>
    (ModuleCat.mono_iff_injective (j.app U)).2 (fun _ _ h => Subtype.ext h)
  letI : Mono j := NatTrans.mono_of_mono_app j
  exact (F (X := X)).map_mono j

instance inclusion_mono (m : ℤ) (h : ClosedUnderDerivative D m) : Mono (inclusion D m h) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  change Mono (component D m h n)
  by_cases hn : 0 ≤ n
  · obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [component_nat]
    letI := inclusion_term_mono D m p
    infer_instance
  exact ⟨fun g g' _ => (negative_source D m h n (by omega)).eq_of_tgt g g'⟩

/-- The raw sheafified inclusion and the original selected filtration
step have the same degreewise image on the same ambient complex. -/
theorem image_eq (m : ℤ) (h : ClosedUnderDerivative D m) (n : ℤ) :
    imageSubobject ((inclusion D m h).f n) =
      imageSubobject ((logWeightSubcomplex D m).arrow.f n) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le hn
    let e := logarithmicTermIso D p
    apply (Subobject.mapIsoToOrderIso e).injective
    simp only [Subobject.mapIsoToOrderIso_apply, ← CochainImageSubcomplex.image_postcomp]
    rw [show (inclusion D m h).f (p : ℤ) = component D m h (p : ℤ) from rfl,component_nat]
    simp only [e,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rw [imageSubobject_iso_comp]
    exact (Classical.choose_spec (exists_logWeightSubcomplex D m) p).symm
  have hz : IsZero ((logarithmicDeRham D).X n) :=
    (logarithmicDeRhamNat D).isZero_extend_X E n (fun p hp => by
      change (p : ℤ) = n at hp
      omega)
  letI := Subobject.subsingleton_of_isZero hz
  exact Subsingleton.elim _ _

private theorem forgetWeight_comm {m n : ℤ} (hm : ClosedUnderDerivative D m) (hn : ClosedUnderDerivative D n)
    (h : ∀ (V : Set X.space) (p : ℕ) (a : LogarithmicForm D V p),
      LogWeightMembership D V p m a → LogWeightMembership D V p n a) (p : ℕ) :
    (natMap D hm hn h).f p ≫ forgetWeight D n p = forgetWeight D m p := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact inclusion_value D hm hn h p V.unop a

theorem inclusion_comp {m n : ℤ} (hm : ClosedUnderDerivative D m) (hn : ClosedUnderDerivative D n)
    (h : ∀ (V : Set X.space) (p : ℕ) (a : LogarithmicForm D V p),
      LogWeightMembership D V p m a → LogWeightMembership D V p n a) :
    (Z (X := X)).map (intMap D hm hn h) ≫ inclusion D n hn = inclusion D m hm := by
  apply HomologicalComplex.hom_ext
  intro j
  by_cases hj : 0 ≤ j
  · obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le hj
    change (F (X := X)).map ((intMap D hm hn h).f (p : ℤ)) ≫ component D n hn (p : ℤ) =
      component D m hm (p : ℤ)
    rw [component_nat, component_nat]
    have hmap : (intMap D hm hn h).f (p : ℤ) =
        (termIso D m hm (rfl : E.f p = (p : ℤ))).hom ≫ (natMap D hm hn h).f p ≫
          (termIso D n hn (rfl : E.f p = (p : ℤ))).inv :=
      HomologicalComplex.extendMap_f (natMap D hm hn h) E rfl
    rw [hmap]
    change _ ≫ _ ≫ (F (X := X)).map (forgetWeight D n p) ≫ _ =
      _ ≫ (F (X := X)).map (forgetWeight D m p) ≫ _
    simp only [Functor.map_comp,Category.assoc,map_inv_hom_assoc]
    rw [← (F (X := X)).map_comp_assoc ((natMap D hm hn h).f p) (forgetWeight D n p),
      forgetWeight_comm D hm hn h p]
  · exact (negative_source D m hm j (by omega)).eq_of_src _ _

/-- The actual successive quotient of the logarithmic weight filtration
is the sheafification of the sectionwise cochain cokernel. -/
theorem grade_iso_of_sections (m : ℤ)
    (h₀ : ClosedUnderDerivative D (m-1)) (h₁ : ClosedUnderDerivative D m)
    (h : ∀ (V : Set X.space) (p : ℕ) (a : LogarithmicForm D V p),
      LogWeightMembership D V p (m-1) a → LogWeightMembership D V p m a) :
    Nonempty ((Z (X := X)).obj (cokernel (intMap D h₀ h₁ h)) ≅ (logWeight D).graded m) :=
  grade_iso D m (intMap D h₀ h₁ h) (inclusion D (m-1) h₀) (inclusion D m h₁)
    (image_eq D (m-1) h₀) (image_eq D m h₁) (inclusion_comp D h₀ h₁ h)

#print axioms inclusion
#print axioms inclusion_mono
#print axioms image_eq
#print axioms grade_iso_of_sections

end CodexAIGC.LogWeightPresheafInclusion
