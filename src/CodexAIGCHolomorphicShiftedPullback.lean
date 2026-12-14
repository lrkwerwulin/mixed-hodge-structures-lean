import CodexAIGCHolomorphicPushPull

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
namespace CodexAIGC.HolomorphicShiftedPullback
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open HolomorphicPullbackComplex HolomorphicPushPull
variable {X Y : AnalyticManifold} {B : TopCat}
  (f : X.space ⟶ Y.space) (hf : IsHolomorphicMap X Y f) (g : Y.space ⟶ B)

abbrev source (m : ℕ) := (CochainComplex.shiftFunctor (ModuleSheaf ℂ B) (-(m : ℤ))).obj
  (directImageComplex ℂ g (holomorphicDeRham Y))
abbrev target (m : ℕ) := (CochainComplex.shiftFunctor (ModuleSheaf ℂ B) (-(m : ℤ))).obj
  (directImageComplex ℂ (f ≫ g) (holomorphicDeRham X))

def law (m : ℕ) (r : source g m ⟶ target f g m) : Prop :=
  ∀ (p : ℕ) (V : Opens B) (a : HolomorphicForm Y (Opens.comap g.hom V) p),
    (((shiftedTermIso Y g m p).inv ≫ r.f ((m+p : ℕ) : ℤ) ≫
      (shiftedTermIso X (f ≫ g) m p).hom).hom.app (op V)).hom
        (((HolomorphicPullbackSheaf.unit Y p).app (op (Opens.comap g.hom V))).hom a) =
    (((HolomorphicPullbackSheaf.unit X p).app (op (Opens.comap (f ≫ g).hom V))).hom
      (HolomorphicPullbackForms.linear f hf (Opens.comap g.hom V) p a))

theorem map_law (m : ℕ) : law f hf g m (shiftedMap f hf g m) := by
  intro p V a
  rw [shifted_normalized]
  exact congrArg (fun t => (t.app (op (Opens.comap g.hom V))).hom a)
    (HolomorphicPullbackSheaf.unit_formula f hf p)

theorem ext {m : ℕ} {r s : source g m ⟶ target f g m}
    (h : ∀ p : ℕ, (shiftedTermIso Y g m p).inv ≫ r.f ((m+p : ℕ) : ℤ) ≫
      (shiftedTermIso X (f ≫ g) m p).hom =
      (shiftedTermIso Y g m p).inv ≫ s.f ((m+p : ℕ) : ℤ) ≫
      (shiftedTermIso X (f ≫ g) m p).hom) : r = s := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : (m : ℤ) ≤ n
  · obtain ⟨p,hp⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hn)
    have hnp : n = ((m+p : ℕ) : ℤ) := by omega
    subst n
    exact (cancel_epi (shiftedTermIso Y g m p).inv).1
      ((cancel_mono (shiftedTermIso X (f ≫ g) m p).hom).1
        (by simpa only [Category.assoc] using h p))
  · have hz : IsZero ((holomorphicDeRham Y).X (n + -(m : ℤ))) :=
      (holomorphicDeRhamNat Y).isZero_extend_X ComplexShape.embeddingUpNat _ (by
        intro p hp
        have hp' : (p : ℤ) = n + -(m : ℤ) := hp
        have hnonneg := Int.natCast_nonneg p
        omega)
    exact ((push g).map_isZero hz).eq_of_src _ _

theorem exists_map (m : ℕ) : ∃! r : source g m ⟶ target f g m, law f hf g m r := by
  refine ⟨shiftedMap f hf g m,map_law f hf g m,?_⟩
  intro r hr
  apply ext f g
  intro p
  apply term_ext g
  intro V a
  exact (hr p V a).trans (map_law f hf g m p V a).symm

def overLaw (h : X.space ⟶ B) (hfg : f ≫ g = h)
    (ho : ∀ V : Opens B, Opens.comap f.hom (Opens.comap g.hom V) = Opens.comap h.hom V)
    (m n : ℕ) (hn : n = m)
    (r : source g m ⟶ (CochainComplex.shiftFunctor (ModuleSheaf ℂ B) (-(n : ℤ))).obj
      (directImageComplex ℂ h (holomorphicDeRham X))) : Prop :=
  ∀ (p : ℕ) (V : Opens B) (a : HolomorphicForm Y (Opens.comap g.hom V) p),
    (((shiftedTermIso Y g m p).inv ≫ r.f (m+p) ≫
      (by simpa [hn] using (shiftedTermIso X h n p).hom)).hom.app (op V)).hom
        (((HolomorphicPullbackSheaf.unit Y p).app (op (Opens.comap g.hom V))).hom a) =
    ((HolomorphicPullbackSheaf.unit X p).app (op (Opens.comap h.hom V))).hom
      (by
        change HolomorphicForm X (Opens.comap h.hom V) p
        simpa only [ho V] using (HolomorphicPullbackForms.linear f hf (Opens.comap g.hom V) p a))

theorem exists_map_over (h : X.space ⟶ B) (hfg : f ≫ g = h)
    (ho : ∀ V : Opens B, Opens.comap f.hom (Opens.comap g.hom V) = Opens.comap h.hom V)
    (m n : ℕ) (hn : n = m) :
    ∃! r : source g m ⟶ (CochainComplex.shiftFunctor (ModuleSheaf ℂ B) (-(n : ℤ))).obj
      (directImageComplex ℂ h (holomorphicDeRham X)), overLaw f hf g h hfg ho m n hn r := by
  subst h
  subst n
  have he : ∀ r : source g m ⟶ target f g m,
      overLaw f hf g (f ≫ g) rfl ho m m rfl r ↔ law f hf g m r := by
    intro r
    unfold overLaw law
    apply forall_congr'
    intro p
    apply forall_congr'
    intro V
    apply forall_congr'
    intro a
    simp only [Nat.cast_add,eq_mp_eq_cast,eq_mpr_eq_cast,cast_eq,id_eq]
    congr! 6
    have hh : HEq (r.f ((m : ℤ)+(p : ℤ))) (r.f ((m+p : ℕ) : ℤ)) := by
      have hidx : ((m : ℤ)+(p : ℤ)) = ((m+p : ℕ) : ℤ) := (Nat.cast_add m p).symm
      have hdep {i j : ℤ} (hij : i = j) : HEq (r.f i) (r.f j) := by
        cases hij
        rfl
      exact hdep hidx
    rw [eq_of_heq hh]
    congr 1
    exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
  obtain ⟨r,hr,hu⟩ := exists_map f hf g m
  exact ⟨r,(he r).2 hr,fun s hs => hu s ((he s).1 hs)⟩

end CodexAIGC.HolomorphicShiftedPullback
