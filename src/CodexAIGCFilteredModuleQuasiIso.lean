import CodexAIGCMappingConeShortExact

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
namespace CodexAIGC.FilteredModuleQuasiIso
variable (R : Type) [CommRing R]

structure Layers where
  complex : CochainComplex (ModuleCat.{0} R) ℤ
  layer : ℤ → CochainComplex (ModuleCat R) ℤ
  inclusion : ∀ a, layer a ⟶ complex
  mono : ∀ a, Mono (inclusion a)
  transition : ∀ {a b : ℤ}, a ≤ b → (layer a ⟶ layer b)
  transition_inclusion : ∀ {a b : ℤ} (h : a ≤ b), transition h ≫ inclusion b = inclusion a
  grade : ℤ → CochainComplex (ModuleCat R) ℤ
  projection : ∀ a, layer a ⟶ grade a
  zero : ∀ a, transition (show a-1 ≤ a by omega) ≫ projection a = 0
  exact : ∀ a, (ShortComplex.mk (transition (show a-1 ≤ a by omega)) (projection a) (zero a)).ShortExact
  lower : ∀ n : ℤ, ∃ a : ℤ, IsZero ((layer a).X n)
  upper : ∀ n : ℤ, ∃ a : ℤ, IsIso ((inclusion a).f n)

attribute [local instance] Layers.mono
variable {R}

def Layers.sequence (L : Layers R) (a : ℤ) : ShortComplex (CochainComplex (ModuleCat R) ℤ) :=
  ShortComplex.mk (L.transition (show a-1 ≤ a by omega)) (L.projection a) (L.zero a)

theorem Layers.transition_mono (L : Layers R) {a b : ℤ} (h : a ≤ b) : Mono (L.transition h) :=
  mono_of_mono_fac (L.transition_inclusion h)

theorem Layers.zero_of_le (L : Layers R) {a b n : ℤ} (h : a ≤ b)
    (hz : IsZero ((L.layer b).X n)) : IsZero ((L.layer a).X n) := by
  letI : Mono (L.transition h) := L.transition_mono h
  have he : (L.transition h).f n = 0 := hz.eq_of_tgt _ _
  apply (IsZero.iff_id_eq_zero _).2
  apply (cancel_mono ((L.transition h).f n)).1
  rw [Category.id_comp,Limits.zero_comp,he]

theorem Layers.iso_of_ge (L : Layers R) {a b n : ℤ} (h : a ≤ b)
    (hi : IsIso ((L.inclusion a).f n)) : IsIso ((L.inclusion b).f n) := by
  letI := hi
  have he := HomologicalComplex.congr_hom (L.transition_inclusion h) n
  letI : Epi ((L.inclusion b).f n) := epi_of_epi_fac he
  exact isIso_of_mono_of_epi _

structure Map (C D : Layers R) where
  chainMap : C.complex ⟶ D.complex
  layerMap : ∀ a, C.layer a ⟶ D.layer a
  comm : ∀ a, layerMap a ≫ D.inclusion a = C.inclusion a ≫ chainMap
  gradeMap : ∀ a, C.grade a ⟶ D.grade a
  grade_comm : ∀ a, layerMap a ≫ D.projection a = C.projection a ≫ gradeMap a

variable {C D : Layers R} (g : Map C D)

theorem Map.transition_square {a b : ℤ} (h : a ≤ b) :
    g.layerMap a ≫ D.transition h = C.transition h ≫ g.layerMap b := by
  apply (cancel_mono (D.inclusion b)).1
  calc
    _ = g.layerMap a ≫ D.inclusion a := by rw [Category.assoc,D.transition_inclusion]
    _ = C.inclusion a ≫ g.chainMap := g.comm a
    _ = (C.transition h ≫ g.layerMap b) ≫ D.inclusion b := by
      rw [Category.assoc,g.comm,← Category.assoc,C.transition_inclusion]

def Map.sequence (a : ℤ) : C.sequence a ⟶ D.sequence a :=
  ShortComplex.homMk (g.layerMap (a-1)) (g.layerMap a) (g.gradeMap a)
    (g.transition_square (by omega)) (g.grade_comm a)

def Map.coneInclusion (a : ℤ) : mappingCone (g.layerMap a) ⟶ mappingCone g.chainMap :=
  mappingCone.map _ _ (C.inclusion a) (D.inclusion a) (g.comm a)

theorem cone_map_congr {A B E F : CochainComplex (ModuleCat R) ℤ}
    (f : A ⟶ B) (g : E ⟶ F) {a a' : A ⟶ E} {b b' : B ⟶ F}
    (h : f ≫ b = a ≫ g) (h' : f ≫ b' = a' ≫ g) (ha : a = a') (hb : b = b') :
    mappingCone.map f g a b h = mappingCone.map f g a' b' h' := by
  subst a'
  subst b'
  rfl

def Map.coneTransition {a b : ℤ} (h : a ≤ b) :
    mappingCone (g.layerMap a) ⟶ mappingCone (g.layerMap b) :=
  mappingCone.map _ _ (C.transition h) (D.transition h) (g.transition_square h)

theorem Map.coneTransition_inclusion {a b : ℤ} (h : a ≤ b) :
    g.coneTransition h ≫ g.coneInclusion b = g.coneInclusion a := by
  dsimp only [Map.coneTransition,Map.coneInclusion]
  rw [← mappingCone.map_comp]
  exact cone_map_congr _ _ _ _ (C.transition_inclusion h) (D.transition_inclusion h)

theorem Map.coneInclusion_mono (a : ℤ) : Mono (g.coneInclusion a) :=
  MappingConeExactSquare.map_mono _ _ _ _ _

def Map.coneWeight (n a : ℤ) : Submodule R ((mappingCone g.chainMap).X n) :=
  LinearMap.range ((g.coneInclusion a).f n).hom

theorem Map.coneWeight_monotone (n : ℤ) : Monotone (g.coneWeight n) := by
  intro a b h
  rintro z ⟨x,rfl⟩
  refine ⟨(g.coneTransition h).f n x,?_⟩
  exact ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom (g.coneTransition_inclusion h) n) x

theorem Map.coneWeight_lower (n : ℤ) : ∃ a : ℤ, g.coneWeight n a = ⊥ := by
  obtain ⟨a,ha⟩ := C.lower (n+1)
  obtain ⟨b,hb⟩ := D.lower n
  let l := min a b
  have hz : IsZero ((mappingCone (g.layerMap l)).X n) :=
    (mappingCone.isZero_X_iff _ n).2
      ⟨C.zero_of_le (min_le_left a b) ha,D.zero_of_le (min_le_right a b) hb⟩
  refine ⟨l,?_⟩
  have he : (g.coneInclusion l).f n = 0 := hz.eq_of_src _ _
  change LinearMap.range ((g.coneInclusion l).f n).hom = ⊥
  rw [he]
  exact LinearMap.range_zero

theorem Map.coneWeight_exhaustive (n : ℤ) (z : (mappingCone g.chainMap).X n) :
    ∃ a : ℤ, z ∈ g.coneWeight n a := by
  obtain ⟨a,ha⟩ := C.upper (n+1)
  obtain ⟨b,hb⟩ := D.upper n
  let l := max a b
  letI : IsIso ((C.inclusion l).f (n+1)) := C.iso_of_ge (le_max_left a b) ha
  letI : IsIso ((D.inclusion l).f n) := D.iso_of_ge (le_max_right a b) hb
  letI : IsIso (biprod.map ((C.inclusion l).f (n+1)) ((D.inclusion l).f n)) :=
    (biprod.mapIso (asIso ((C.inclusion l).f (n+1))) (asIso ((D.inclusion l).f n))).isIso_hom
  letI : IsIso ((g.coneInclusion l).f n) := by
    change IsIso ((mappingCone.map _ _ _ _ _).f n)
    rw [MappingConeExactSquare.map_degree_formula]
    infer_instance
  obtain ⟨x,hx⟩ := (asIso ((g.coneInclusion l).f n)).toLinearEquiv.surjective z
  exact ⟨l,x,hx⟩

theorem quasiIso_of_graded (hg : ∀ a : ℤ, QuasiIso (g.gradeMap a)) : QuasiIso g.chainMap := by
  apply (CodexAIGC.MixedHodge.AcyclicResolution.mappingCone_acyclic_iff_quasiIso _).1
  intro n
  apply FiniteFilteredAcyclic.exactAt_of_reduction n (g.coneWeight n)
    (g.coneWeight_monotone n) (g.coneWeight_lower n) (g.coneWeight_exhaustive n)
  intro a z hz hc
  let S := MappingConeShortExact.shortComplex (g.sequence a)
  have hs : S.ShortExact := MappingConeShortExact.shortExact (g.sequence a) (C.exact a) (D.exact a)
  letI : Epi S.g := hs.epi_g
  letI : Mono (g.coneInclusion a) := g.coneInclusion_mono a
  have hg' : (mappingCone (g.gradeMap a)).ExactAt n :=
    ((CodexAIGC.MixedHodge.AcyclicResolution.mappingCone_acyclic_iff_quasiIso _).2 (hg a)) n
  obtain ⟨b,hb⟩ := FiniteFilteredAcyclic.lower_cycle_of_exact (g.coneInclusion a)
    S.f S.g S.zero hs.exact n hg' z hz hc
  refine ⟨b,?_⟩
  have he : S.f ≫ g.coneInclusion a = g.coneInclusion (a-1) :=
    g.coneTransition_inclusion (show a-1 ≤ a by omega)
  change z - (mappingCone g.chainMap).d (n-1) n b ∈
    LinearMap.range ((g.coneInclusion (a-1)).f n).hom
  rw [← he]
  exact hb

end CodexAIGC.FilteredModuleQuasiIso
