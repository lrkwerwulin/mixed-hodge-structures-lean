import CodexAIGCHolomorphicPullbackComplex
import CodexAIGCHolomorphicFormGluing

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
namespace CodexAIGC.HolomorphicPushPull
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open HolomorphicPullbackComplex
variable {X Y : AnalyticManifold} {B : TopCat}
  (f : X.space ⟶ Y.space) (hf : IsHolomorphicMap X Y f) (g : Y.space ⟶ B)

theorem unit_isIso (Y : AnalyticManifold) (p : ℕ) :
    IsIso (HolomorphicPullbackSheaf.unit Y p) :=
  CategoryTheory.isIso_toSheafify (Opens.grothendieckTopology Y.space)
    (HolomorphicFormGluing.isSheaf Y p)

def termIso (Y : AnalyticManifold) (g : Y.space ⟶ B) (p : ℕ) :
    (directImageComplex ℂ g (holomorphicDeRham Y)).X (p : ℤ) ≅
      (push g).obj (holomorphicFormSheaf Y p) :=
  (push g).mapIso ((holomorphicDeRhamNat Y).extendXIso ComplexShape.embeddingUpNat rfl)

def map : directImageComplex ℂ g (holomorphicDeRham Y) ⟶
    directImageComplex ℂ (f ≫ g) (holomorphicDeRham X) :=
  directImageComplexMap ℂ g (HolomorphicPullbackComplex.map f hf) ≫
    (pushCompositionIso f g (holomorphicDeRham X)).hom

theorem normalized (p : ℕ) :
    (termIso Y g p).inv ≫ (map f hf g).f (p : ℤ) ≫ (termIso X (f ≫ g) p).hom =
      (push g).map (HolomorphicPullbackSheaf.sheafMap f hf p) := by
  change (push g).map ((holomorphicDeRhamNat Y).extendXIso ComplexShape.embeddingUpNat rfl).inv ≫
    ((push g).map ((HolomorphicPullbackComplex.map f hf).f (p : ℤ)) ≫ 𝟙 _) ≫
      (push g).map ((push f).map
        ((holomorphicDeRhamNat X).extendXIso ComplexShape.embeddingUpNat rfl).hom) = _
  rw [Category.comp_id,← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp]
  exact (push g).congr_map (HolomorphicPullbackComplex.normalized f hf p)

theorem term_ext {p : ℕ} {A : ModuleSheaf ℂ B}
    {r s : (push g).obj (holomorphicFormSheaf Y p) ⟶ A}
    (h : ∀ (V : Opens B) (a : HolomorphicForm Y (Opens.comap g.hom V) p),
      (r.hom.app (op V)).hom (((HolomorphicPullbackSheaf.unit Y p).app
        (op (Opens.comap g.hom V))).hom a) =
      (s.hom.app (op V)).hom (((HolomorphicPullbackSheaf.unit Y p).app
        (op (Opens.comap g.hom V))).hom a)) : r = s := by
  haveI := unit_isIso Y p
  apply (sheafToPresheaf (Opens.grothendieckTopology B) (ModuleCat ℂ)).map_injective
  apply NatTrans.ext
  funext V
  apply (cancel_epi ((HolomorphicPullbackSheaf.unit Y p).app
    (op (Opens.comap g.hom V.unop)))).1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact h V.unop a

theorem complex_ext {r s : directImageComplex ℂ g (holomorphicDeRham Y) ⟶
      directImageComplex ℂ (f ≫ g) (holomorphicDeRham X)}
    (h : ∀ p : ℕ, (termIso Y g p).inv ≫ r.f (p : ℤ) ≫ (termIso X (f ≫ g) p).hom =
      (termIso Y g p).inv ≫ s.f (p : ℤ) ≫ (termIso X (f ≫ g) p).hom) : r = s := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : 0 ≤ n
  · obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact (cancel_epi (termIso Y g p).inv).1
      ((cancel_mono (termIso X (f ≫ g) p).hom).1 (by simpa only [Category.assoc] using h p))
  · have hz : IsZero ((holomorphicDeRham Y).X n) :=
      (holomorphicDeRhamNat Y).isZero_extend_X ComplexShape.embeddingUpNat n (by
        intro p hp
        have hp' : (p : ℤ) = n := hp
        exact hn (hp' ▸ Int.natCast_nonneg p))
    exact ((push g).map_isZero hz).eq_of_src _ _

theorem shift_normalized {C D : CochainComplex (ModuleSheaf ℂ B) ℤ}
    (r : C ⟶ D) (m p : ℕ) :
    (CochainComplex.shiftFunctorObjXIso C (-(m : ℤ)) ((m+p : ℕ) : ℤ) (p : ℤ) (by omega)).inv ≫
      ((CochainComplex.shiftFunctor (ModuleSheaf ℂ B) (-(m : ℤ))).map r).f ((m+p : ℕ) : ℤ) ≫
    (CochainComplex.shiftFunctorObjXIso D (-(m : ℤ)) ((m+p : ℕ) : ℤ) (p : ℤ) (by omega)).hom =
      r.f (p : ℤ) := by
  dsimp only [CochainComplex.shiftFunctorObjXIso,CochainComplex.shiftFunctor_map_f]
  rw [← Category.assoc,← XIsoOfEq_inv_naturality]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]

def shiftedTermIso (Y : AnalyticManifold) (g : Y.space ⟶ B) (m p : ℕ) :
    ((CochainComplex.shiftFunctor (ModuleSheaf ℂ B) (-(m : ℤ))).obj
      (directImageComplex ℂ g (holomorphicDeRham Y))).X ((m+p : ℕ) : ℤ) ≅
      (push g).obj (holomorphicFormSheaf Y p) :=
  CochainComplex.shiftFunctorObjXIso (directImageComplex ℂ g (holomorphicDeRham Y))
    (-(m : ℤ)) ((m+p : ℕ) : ℤ) (p : ℤ) (by omega) ≪≫ termIso Y g p

def shiftedMap (m : ℕ) :=
  (CochainComplex.shiftFunctor (ModuleSheaf ℂ B) (-(m : ℤ))).map (map f hf g)

theorem shifted_normalized (m p : ℕ) :
    (shiftedTermIso Y g m p).inv ≫ (shiftedMap f hf g m).f ((m+p : ℕ) : ℤ) ≫
      (shiftedTermIso X (f ≫ g) m p).hom =
      (push g).map (HolomorphicPullbackSheaf.sheafMap f hf p) := by
  have h := congrArg (fun u => (termIso Y g p).inv ≫ u ≫ (termIso X (f ≫ g) p).hom)
    (shift_normalized (map f hf g) m p)
  have h' : (shiftedTermIso Y g m p).inv ≫ (shiftedMap f hf g m).f ((m+p : ℕ) : ℤ) ≫
      (shiftedTermIso X (f ≫ g) m p).hom =
      (termIso Y g p).inv ≫ (map f hf g).f (p : ℤ) ≫ (termIso X (f ≫ g) p).hom := by
    simpa only [shiftedTermIso,Iso.trans_inv,Iso.trans_hom,Category.assoc,shiftedMap] using h
  exact h'.trans (normalized f hf g p)

end CodexAIGC.HolomorphicPushPull
