import CodexAIGCModuleEtaleGermSections
import Mathlib.Topology.Homotopy.Lifting

noncomputable section

open CategoryTheory Function Opposite TopologicalSpace unitInterval

namespace CodexAIGC.ModuleEtaleSpace

variable {X : TopCat.{0}} (F : X.Presheaf (ModuleCat.{0} ℚ))

private abbrev projection : F.EtaleSpace → X := TopCat.Presheaf.EtaleSpace.base

private def castGerm {x y : X} (h : x = y) (a : F.stalk x) : F.stalk y := h ▸ a

private theorem pack_cast {x y : X} (h : x = y) (a : F.stalk x) :
    (⟨y, castGerm F h a⟩ : F.EtaleSpace) = ⟨x, a⟩ := by
  subst y
  rfl

private theorem cast_add {x y : X} (h : x = y) (a b : F.stalk x) :
    castGerm F h (a + b) = castGerm F h a + castGerm F h b := by
  subst y
  rfl

private theorem cast_smul {x y : X} (h : x = y) (c : ℚ) (a : F.stalk x) :
    castGerm F h (c • a) = c • castGerm F h a := by
  subst y
  rfl

private def fiberEquiv (x : X) : F.stalk x ≃ (projection F ⁻¹' {x} : Set F.EtaleSpace) where
  toFun a := ⟨⟨x, a⟩, rfl⟩
  invFun a := castGerm F a.property a.val.germ
  left_inv _ := rfl
  right_inv a := Subtype.ext (pack_cast F a.property a.val.germ)

private theorem pack_injective (x : X) :
    Injective (fun a : F.stalk x => (⟨x, a⟩ : F.EtaleSpace)) :=
  fun _ _ h => (fiberEquiv F x).injective (Subtype.ext h)

variable (cov : IsCoveringMap (projection F)) {x y : X}

private def liftedPath (g : Path x y) (a : F.stalk x) : C(I, F.EtaleSpace) :=
  cov.liftPath g ⟨x, a⟩ g.source

private def liftGerm (g : Path x y) (a : F.stalk x) (t : I) : F.stalk (g t) :=
  castGerm F (congr_fun (cov.liftPath_lifts g ⟨x, a⟩ g.source) t)
    ((liftedPath F cov g a) t).germ

private theorem liftGerm_pack (g : Path x y) (a : F.stalk x) (t : I) :
    (⟨g t, liftGerm F cov g a t⟩ : F.EtaleSpace) = liftedPath F cov g a t :=
  pack_cast F (congr_fun (cov.liftPath_lifts g ⟨x, a⟩ g.source) t) _

private theorem continuous_liftGerm (g : Path x y) (a : F.stalk x) :
    Continuous (fun t => (⟨g t, liftGerm F cov g a t⟩ : F.EtaleSpace)) := by
  simp only [liftGerm_pack]
  exact (liftedPath F cov g a).continuous

private theorem liftGerm_zero (g : Path x y) (a : F.stalk x) :
    liftGerm F cov g a 0 = castGerm F g.source.symm a := by
  apply pack_injective F
  exact (liftGerm_pack F cov g a 0).trans
    ((cov.liftPath_zero g ⟨x, a⟩ g.source).trans (pack_cast F g.source.symm a).symm)

private theorem liftGerm_unique (g : Path x y) (a : F.stalk x)
    (b : ∀ t : I, F.stalk (g t))
    (hb : Continuous (fun t => (⟨g t, b t⟩ : F.EtaleSpace)))
    (h₀ : b 0 = castGerm F g.source.symm a) (t : I) :
    b t = liftGerm F cov g a t := by
  have h : (fun t => (⟨g t, b t⟩ : F.EtaleSpace)) = liftedPath F cov g a :=
    (cov.eq_liftPath_iff g.source).2 ⟨hb, rfl, by rw [h₀]; exact pack_cast F g.source.symm a⟩
  exact pack_injective F _ ((congr_fun h t).trans (liftGerm_pack F cov g a t).symm)

private def transport (g : Path.Homotopic.Quotient x y) (a : F.stalk x) : F.stalk y :=
  (fiberEquiv F y).symm (cov.monodromy g (fiberEquiv F x a))

private theorem transport_pack (g : Path x y) (a : F.stalk x) :
    (⟨y, transport F cov (.mk g) a⟩ : F.EtaleSpace) = liftedPath F cov g a 1 := by
  exact congrArg Subtype.val ((fiberEquiv F y).apply_symm_apply
    (cov.monodromy (Path.Homotopic.Quotient.mk g) (fiberEquiv F x a)))

private theorem transport_mk (g : Path x y) (a : F.stalk x) :
    transport F cov (.mk g) a = castGerm F g.target (liftGerm F cov g a 1) := by
  apply pack_injective F
  exact (transport_pack F cov g a).trans
    ((pack_cast F g.target _).trans (liftGerm_pack F cov g a 1)).symm

private def linearTransport (g : Path x y) : F.stalk x →ₗ[ℚ] F.stalk y where
  toFun := transport F cov (.mk g)
  map_add' a b := by
    have h := liftGerm_unique F cov g (a + b)
      (fun t => liftGerm F cov g a t + liftGerm F cov g b t)
      (continuous_lift_add F g.continuous (continuous_liftGerm F cov g a)
        (continuous_liftGerm F cov g b))
      (by simp only [liftGerm_zero, cast_add]) 1
    simp only [transport_mk, ← h, cast_add]
  map_smul' c a := by
    have h := liftGerm_unique F cov g (c • a)
      (fun t => c • liftGerm F cov g a t)
      (continuous_lift_smul F g.continuous (continuous_liftGerm F cov g a) c)
      (by simp only [liftGerm_zero, cast_smul]) 1
    change transport F cov (.mk g) (c • a) = c • transport F cov (.mk g) a
    simp only [transport_mk, ← h, cast_smul]

/-- Covering-space monodromy on the stalk modules, with the linear operations
induced pointwise along the unique lifts. -/
def transportIso (g : Path x y) : F.stalk x ≅ F.stalk y :=
  (LinearEquiv.ofBijective (linearTransport F cov g)
    ((fiberEquiv F y).symm.bijective.comp
      ((cov.monodromy_bijective (.mk g)).comp (fiberEquiv F x).bijective))).toModuleIso

theorem transportIso_refl (x : X) :
    transportIso F cov (Path.refl x) = Iso.refl _ := by
  apply Iso.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change transport F cov (.refl x) a = a
  simp [transport, cov.monodromy_refl]

theorem transportIso_trans {z : X} (g : Path x y) (h : Path y z) :
    transportIso F cov (g.trans h) = transportIso F cov g ≪≫ transportIso F cov h := by
  apply Iso.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change transport F cov ((Path.Homotopic.Quotient.mk g).trans (.mk h)) a =
    transport F cov (.mk h) (transport F cov (.mk g) a)
  simp [transport, cov.monodromy_trans_apply]

theorem transportIso_homotopic (g h : Path x y) (hh : Path.Homotopic g h) :
    transportIso F cov g = transportIso F cov h := by
  apply Iso.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change transport F cov (.mk g) a = transport F cov (.mk h) a
  rw [Path.Homotopic.Quotient.eq.mpr hh]

private theorem pack_germ {U : Opens X} {a b : X} (e : a = b)
    (ha : a ∈ U) (hb : b ∈ U) (s : F.obj (op U)) :
    (⟨a, F.germ U a ha s⟩ : F.EtaleSpace) = ⟨b, F.germ U b hb s⟩ := by
  subst b
  rfl

theorem transportIso_germ {U : Opens X} (s : F.obj (op U)) (hx : x ∈ U) (hy : y ∈ U)
    (g : Path x y) (hg : ∀ t, g t ∈ U) :
    (transportIso F cov g).hom (F.germ U x hx s) = F.germ U y hy s := by
  let a := F.germ U x hx s
  have h : (fun t => (⟨g t, F.germ U (g t) (hg t) s⟩ : F.EtaleSpace)) =
      liftedPath F cov g a :=
    (cov.eq_liftPath_iff g.source).2
      ⟨continuous_germ_section F g.continuous hg s, rfl, pack_germ F g.source (hg 0) hx s⟩
  change transport F cov (.mk g) a = F.germ U y hy s
  apply pack_injective F
  exact (transport_pack F cov g a).trans
    ((congr_fun h 1).symm.trans (pack_germ F g.target (hg 1) hy s))

#print axioms transportIso
#print axioms transportIso_refl
#print axioms transportIso_trans
#print axioms transportIso_homotopic
#print axioms transportIso_germ

end CodexAIGC.ModuleEtaleSpace
