import CodexAIGCSubcomplexOfDegreeSubobjects
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.SingleHomology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.CanonicalTruncationComparison

instance native_mono {A : Type*} [Category A] [Abelian A] (C : CochainComplex A ℤ) (m : ℤ) :
    Mono (C.ιTruncLE m) :=
  inferInstanceAs (Mono (HomologicalComplex.ιTruncLE C (ComplexShape.embeddingUpIntLE m)))

theorem isIso_lift_of_image_eq {A : Type*} [Category A] [Abelian A]
    {X Y Z : A} (u : X ⟶ Z) (j : Y ⟶ Z) [Mono u] [Mono j]
    (t : X ⟶ Y) (ht : t ≫ j = u) (h : imageSubobject u = imageSubobject j) : IsIso t := by
  have hj : (Subobject.mk u).Factors j := by
    rw [← imageSubobject_mono, h, imageSubobject_mono]
    exact Subobject.mk_factors_self _
  obtain ⟨v₀, hv₀⟩ := (Subobject.mk_factors_iff u j).1 hj
  let v : Y ⟶ X := v₀
  have hv : v ≫ u = j := hv₀
  refine ⟨⟨v, ?_, ?_⟩⟩
  · apply (cancel_mono u).1
    rw [Category.assoc, hv, ht, Category.id_comp]
  · apply (cancel_mono j).1
    rw [Category.assoc, ht, hv, Category.id_comp]

theorem native_low_isIso {A : Type*} [Category A] [Abelian A]
    (C : CochainComplex A ℤ) (m n : ℤ) (hn : n < m) :
    IsIso ((C.ιTruncLE m).f n) := by
  let e := ComplexShape.embeddingUpIntLE m
  let k := (m-n).toNat
  have hk : e.f k = n := by simp only [e, k, ComplexShape.embeddingUpIntLE_f]; omega
  have hb : ¬ e.BoundaryLE k := by
    rw [ComplexShape.boundaryLE_embeddingUpIntLE_iff]
    dsimp [k]
    omega
  change IsIso (((C.op.πTruncGE e.op).f n).unop)
  haveI : IsIso ((C.op.πTruncGE e.op).f n) := by
    dsimp only [HomologicalComplex.πTruncGE]
    rw [e.op.isIso_liftExtend_f_iff _ _ hk]
    exact C.op.isIso_restrictionToTruncGE' e.op k (by simpa using hb)
  infer_instance

theorem truncGE_projection_normalized {A : Type*} [Category A] [Abelian A]
    {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (C : HomologicalComplex A c') (e : c.Embedding c') [e.IsTruncGE]
    {i : ι} {j : ι'} (hi : e.f i = j) (hb : e.BoundaryGE i) :
    (C.πTruncGE e).f j ≫ (C.truncGEXIsoOpcycles e hi hb).hom = C.pOpcycles j := by
  dsimp only [HomologicalComplex.πTruncGE]
  rw [e.liftExtend_f _ _ hi,
    C.restrictionToTruncGE'_f_eq_iso_hom_pOpcycles_iso_inv e hi hb]
  simp [HomologicalComplex.truncGEXIsoOpcycles, Category.assoc]

theorem native_top_comm {A : Type*} [Category A] [Abelian A]
    (C : CochainComplex A ℤ) (m : ℤ) :
    (C.truncLEXIsoCycles (ComplexShape.embeddingUpIntLE m) (i := 0) (by simp)
      ((ComplexShape.boundaryLE_embeddingUpIntLE_iff m 0).2 rfl)).hom ≫ C.iCycles m =
        (C.ιTruncLE m).f m := by
  let e := ComplexShape.embeddingUpIntLE m
  have he : e.f 0 = m := by simp [e]
  have hb : e.BoundaryLE 0 := (ComplexShape.boundaryLE_embeddingUpIntLE_iff m 0).2 rfl
  let α := C.op.truncGEXIsoOpcycles e.op he (by simpa using hb)
  let β := C.opcyclesOpIso m
  have hp : (C.op.πTruncGE e.op).f m ≫ α.hom = C.op.pOpcycles m :=
    truncGE_projection_normalized C.op e.op he (by simpa using hb)
  have hi : (C.iCycles m).op = C.op.pOpcycles m ≫ β.hom :=
    (CategoryTheory.ShortComplex.op_pOpcycles_opcyclesOpIso_hom (C.sc m)).symm
  apply Quiver.Hom.op_inj
  change (C.iCycles m).op ≫ β.inv ≫ α.inv = (C.op.πTruncGE e.op).f m
  calc
    (C.iCycles m).op ≫ β.inv ≫ α.inv =
        (C.op.pOpcycles m ≫ β.hom) ≫ β.inv ≫ α.inv :=
      congrArg (fun t => t ≫ β.inv ≫ α.inv) hi
    _ = C.op.pOpcycles m ≫ α.inv := by simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = (C.op.πTruncGE e.op).f m := (Iso.comp_inv_eq α).2 hp.symm

theorem cycles_image_kernel {A : Type*} [Category A] [Abelian A]
    (C : CochainComplex A ℤ) (m : ℤ) :
    imageSubobject (C.iCycles m) = kernelSubobject (C.d m (m+1)) := by
  let e := IsLimit.conePointUniqueUpToIso (C.cyclesIsKernel m (m+1) (by simp))
    (kernelIsKernel (C.d m (m+1)))
  have he : e.hom ≫ kernel.ι (C.d m (m+1)) = C.iCycles m :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  rw [← he, imageSubobject_iso_comp, imageSubobject_mono]

theorem native_top_image {A : Type*} [Category A] [Abelian A]
    (C : CochainComplex A ℤ) (m : ℤ) :
    imageSubobject ((C.ιTruncLE m).f m) = kernelSubobject (C.d m (m+1)) := by
  rw [← native_top_comm C m, imageSubobject_iso_comp]
  exact cycles_image_kernel C m

theorem native_condition {A : Type*} [Category A] [Abelian A]
    (C : CochainComplex A ℤ) (m : ℤ) :
    CodexAIGC.SubcomplexOfDegreeSubobjects.CanonicalCondition C m (Subobject.mk (C.ιTruncLE m)) := by
  let K := Subobject.mk (C.ιTruncLE m)
  let e : (K : CochainComplex A ℤ) ≅ C.truncLE m := Subobject.underlyingIso (C.ιTruncLE m)
  have he (n : ℤ) : e.hom.f n ≫ (C.ιTruncLE m).f n = K.arrow.f n :=
    HomologicalComplex.congr_hom (Subobject.underlyingIso_hom_comp_eq_mk (C.ιTruncLE m)) n
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro hn
    letI := native_low_isIso C m n hn
    letI : IsIso (e.hom.f n) := ((HomologicalComplex.eval A (.up ℤ) n).mapIso e).isIso_hom
    rw [← he n]
    infer_instance
  · intro hn
    subst n
    letI : IsIso (e.hom.f m) := ((HomologicalComplex.eval A (.up ℤ) m).mapIso e).isIso_hom
    have hi : imageSubobject (e.hom.f m ≫ (C.ιTruncLE m).f m) =
        imageSubobject (K.arrow.f m) :=
      congrArg (fun v : (K : CochainComplex A ℤ).X m ⟶ C.X m => imageSubobject v) (he m)
    exact hi.symm.trans ((imageSubobject_iso_comp (e.hom.f m) ((C.ιTruncLE m).f m)).trans
      (native_top_image C m))
  · intro hn
    have hz := (C.truncLE m).isZero_of_isStrictlyLE m n hn
    exact hz.of_iso ((HomologicalComplex.eval A (.up ℤ) n).mapIso e)

theorem canonical_quasiIsoAt {A : Type*} [Category A] [Abelian A]
    (C : CochainComplex A ℤ) (m : ℤ) (K : Subobject C)
    (hK : CodexAIGC.SubcomplexOfDegreeSubobjects.CanonicalCondition C m K)
    (n : ℤ) (hn : n ≤ m) : QuasiIsoAt K.arrow n := by
  let L := Subobject.mk (C.ιTruncLE m)
  have heq : K = L := le_antisymm
    (CodexAIGC.SubcomplexOfDegreeSubobjects.canonical_mono m m le_rfl K L hK (native_condition C m))
    (CodexAIGC.SubcomplexOfDegreeSubobjects.canonical_mono m m le_rfl L K (native_condition C m) hK)
  subst K
  let e := Subobject.underlyingIso (C.ιTruncLE m)
  have he : e.hom ≫ C.ιTruncLE m = L.arrow := Subobject.underlyingIso_hom_comp_eq_mk _
  letI := C.quasiIsoAt_ιTruncLE m n hn
  rw [← he]
  infer_instance

theorem canonical_high_homology_zero {A : Type*} [Category A] [Abelian A]
    (C : CochainComplex A ℤ) (m : ℤ) (K : Subobject C)
    (hK : CodexAIGC.SubcomplexOfDegreeSubobjects.CanonicalCondition C m K)
    (n : ℤ) (hn : m < n) : IsZero ((K : CochainComplex A ℤ).homology n) :=
  ((K : CochainComplex A ℤ).sc n).isZero_homology_of_isZero_X₂ ((hK n).2.2 hn)

def quotientSequence {A : Type*} [Category A] [Abelian A]
    {K L : CochainComplex A ℤ} (s : K ⟶ L) : ShortComplex (CochainComplex A ℤ) :=
  ShortComplex.mk s (cokernel.π s) (cokernel.condition s)

theorem quotient_shortExact {A : Type*} [Category A] [Abelian A]
    {K L : CochainComplex A ℤ} (s : K ⟶ L) [Mono s] : (quotientSequence s).ShortExact where
  mono_f := inferInstanceAs (Mono s)
  epi_g := inferInstanceAs (Epi (cokernel.π s))
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel s)

theorem quotient_projection_homology_iso {A : Type*} [Category A] [Abelian A]
    {K L : CochainComplex A ℤ} (s : K ⟶ L) [Mono s] (n : ℤ)
    (h0 : IsZero (K.homology n)) (h1 : IsZero (K.homology (n+1))) :
    IsIso (HomologicalComplex.homologyMap (cokernel.π s) n) := by
  have hS := quotient_shortExact s
  haveI : Mono (HomologicalComplex.homologyMap (cokernel.π s) n) :=
    (hS.homology_exact₂ n).mono_g (h0.eq_of_src _ _)
  haveI : Epi (HomologicalComplex.homologyMap (cokernel.π s) n) :=
    (hS.homology_exact₃ n (n+1) (by rfl)).epi_f (h1.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

theorem quotient_homology_zero {A : Type*} [Category A] [Abelian A]
    {K L : CochainComplex A ℤ} (s : K ⟶ L) [Mono s] (n : ℤ)
    (h0 : IsIso (HomologicalComplex.homologyMap s n))
    (h1 : Mono (HomologicalComplex.homologyMap s (n+1))) :
    IsZero ((cokernel s).homology n) := by
  letI := h0
  letI := h1
  have hS := quotient_shortExact s
  have hg : HomologicalComplex.homologyMap (cokernel.π s) n = 0 := by
    apply (cancel_epi (HomologicalComplex.homologyMap s n)).1
    rw [← HomologicalComplex.homologyMap_comp, cokernel.condition,
      HomologicalComplex.homologyMap_zero, comp_zero]
  have hd : hS.δ n (n+1) (by rfl) = 0 := by
    apply (cancel_mono (HomologicalComplex.homologyMap s (n+1))).1
    exact (hS.δ_comp n (n+1) (by rfl)).trans (by symm; exact zero_comp)
  exact (hS.homology_exact₃ n (n+1) (by rfl)).isZero_X₂ hg hd

theorem canonical_inclusion_homology_iso {A : Type*} [Category A] [Abelian A]
    (C : CochainComplex A ℤ) (q : ℤ) (K L : Subobject C)
    (hK : CodexAIGC.SubcomplexOfDegreeSubobjects.CanonicalCondition C (q-1) K)
    (hL : CodexAIGC.SubcomplexOfDegreeSubobjects.CanonicalCondition C q L)
    (hKL : K ≤ L) (n : ℤ) (hn : n < q) :
    IsIso (HomologicalComplex.homologyMap (Subobject.ofLE K L hKL) n) := by
  let s := Subobject.ofLE K L hKL
  haveI : IsIso (HomologicalComplex.homologyMap K.arrow n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).1 (canonical_quasiIsoAt C (q-1) K hK n (by omega))
  haveI : IsIso (HomologicalComplex.homologyMap L.arrow n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).1 (canonical_quasiIsoAt C q L hL n (by omega))
  have he : HomologicalComplex.homologyMap s n ≫ HomologicalComplex.homologyMap L.arrow n =
      HomologicalComplex.homologyMap K.arrow n := by
    rw [← HomologicalComplex.homologyMap_comp, Subobject.ofLE_arrow]
  haveI : IsIso (HomologicalComplex.homologyMap s n ≫ HomologicalComplex.homologyMap L.arrow n) := by
    rw [he]
    infer_instance
  exact IsIso.of_isIso_comp_right (HomologicalComplex.homologyMap s n)
    (HomologicalComplex.homologyMap L.arrow n)

theorem canonical_graded_homology_zero {A : Type*} [Category A] [Abelian A]
    (C : CochainComplex A ℤ) (q : ℤ) (K L : Subobject C)
    (hK : CodexAIGC.SubcomplexOfDegreeSubobjects.CanonicalCondition C (q-1) K)
    (hL : CodexAIGC.SubcomplexOfDegreeSubobjects.CanonicalCondition C q L)
    (hKL : K ≤ L) (n : ℤ) (hn : n ≠ q) :
    IsZero ((cokernel (Subobject.ofLE K L hKL)).homology n) := by
  let s := Subobject.ofLE K L hKL
  have h0 : IsIso (HomologicalComplex.homologyMap s n) := by
    obtain h | h := lt_or_gt_of_ne hn
    · exact canonical_inclusion_homology_iso C q K L hK hL hKL n h
    · exact (canonical_high_homology_zero C (q-1) K hK n (by omega)).isIso
        (canonical_high_homology_zero C q L hL n h) _
  have h1 : Mono (HomologicalComplex.homologyMap s (n+1)) := by
    by_cases h : n+1 < q
    · haveI := canonical_inclusion_homology_iso C q K L hK hL hKL (n+1) h
      infer_instance
    · exact (canonical_high_homology_zero C (q-1) K hK (n+1) (by omega)).mono _
  exact quotient_homology_zero s n h0 h1

theorem canonical_graded_projection_homology_iso {A : Type*} [Category A] [Abelian A]
    (C : CochainComplex A ℤ) (q : ℤ) (K L : Subobject C)
    (hK : CodexAIGC.SubcomplexOfDegreeSubobjects.CanonicalCondition C (q-1) K)
    (hKL : K ≤ L) :
    IsIso (HomologicalComplex.homologyMap (cokernel.π (Subobject.ofLE K L hKL)) q) :=
  quotient_projection_homology_iso _ q
    (canonical_high_homology_zero C (q-1) K hK q (by omega))
    (canonical_high_homology_zero C (q-1) K hK (q+1) (by omega))

theorem step_to_single_homology_normalized {A : Type*} [Category A] [Abelian A]
    (C L : CochainComplex A ℤ) (q : ℤ) (u : L ⟶ C)
    (t : L.X q ⟶ C.cycles q) (ht : t ≫ C.iCycles q = u.f q)
    (f : L ⟶ (HomologicalComplex.single A (.up ℤ) q).obj (C.homology q))
    (hf : f.f q = t ≫ C.homologyπ q ≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) q (C.homology q)).inv) :
    HomologicalComplex.homologyMap f q ≫
      (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) q (C.homology q)).hom =
        HomologicalComplex.homologyMap u q := by
  let B := (HomologicalComplex.single A (.up ℤ) q).obj (C.homology q)
  let e := HomologicalComplex.singleObjHomologySelfIso (.up ℤ) q (C.homology q)
  have hc : L.iCycles q ≫ t = HomologicalComplex.cyclesMap u q := by
    apply (cancel_mono (C.iCycles q)).1
    rw [Category.assoc, ht]
    exact (HomologicalComplex.cyclesMap_i u q).symm
  apply (cancel_epi (L.homologyπ q)).1
  calc
    L.homologyπ q ≫ (HomologicalComplex.homologyMap f q ≫ e.hom) =
        (HomologicalComplex.cyclesMap f q ≫ B.homologyπ q) ≫ e.hom := by
      rw [← Category.assoc, HomologicalComplex.homologyπ_naturality]
    _ = HomologicalComplex.cyclesMap f q ≫
        (HomologicalComplex.singleObjCyclesSelfIso (.up ℤ) q (C.homology q)).hom := by
      rw [Category.assoc, HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom]
    _ = HomologicalComplex.cyclesMap f q ≫ B.iCycles q ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) q (C.homology q)).hom := by
      rw [HomologicalComplex.singleObjCyclesSelfIso_hom]
    _ = (L.iCycles q ≫ f.f q) ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) q (C.homology q)).hom := by
      rw [← Category.assoc, HomologicalComplex.cyclesMap_i]
    _ = L.iCycles q ≫ t ≫ C.homologyπ q := by
      rw [hf]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = HomologicalComplex.cyclesMap u q ≫ C.homologyπ q := by rw [← Category.assoc, hc]
    _ = L.homologyπ q ≫ HomologicalComplex.homologyMap u q :=
      (HomologicalComplex.homologyπ_naturality u q).symm

theorem canonical_step_to_single_homology_iso {A : Type*} [Category A] [Abelian A]
    (C : CochainComplex A ℤ) (q : ℤ) (L : Subobject C)
    (hL : CodexAIGC.SubcomplexOfDegreeSubobjects.CanonicalCondition C q L)
    (t : (L : CochainComplex A ℤ).X q ⟶ C.cycles q) (ht : t ≫ C.iCycles q = L.arrow.f q)
    (f : (L : CochainComplex A ℤ) ⟶ (HomologicalComplex.single A (.up ℤ) q).obj (C.homology q))
    (hf : f.f q = t ≫ C.homologyπ q ≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) q (C.homology q)).inv) :
    IsIso (HomologicalComplex.homologyMap f q) := by
  let e := HomologicalComplex.singleObjHomologySelfIso (.up ℤ) q (C.homology q)
  have he : HomologicalComplex.homologyMap f q ≫ e.hom = HomologicalComplex.homologyMap L.arrow q :=
    step_to_single_homology_normalized C L q L.arrow t ht f hf
  haveI : IsIso (HomologicalComplex.homologyMap L.arrow q) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).1 (canonical_quasiIsoAt C q L hL q le_rfl)
  haveI : IsIso (HomologicalComplex.homologyMap f q ≫ e.hom) := by rw [he]; infer_instance
  exact IsIso.of_isIso_comp_right (HomologicalComplex.homologyMap f q) e.hom

theorem canonical_graded_to_single_quasiIso {A : Type*} [Category A] [Abelian A]
    (C : CochainComplex A ℤ) (q : ℤ) (K L : Subobject C)
    (hK : CodexAIGC.SubcomplexOfDegreeSubobjects.CanonicalCondition C (q-1) K)
    (hL : CodexAIGC.SubcomplexOfDegreeSubobjects.CanonicalCondition C q L)
    (hKL : K ≤ L)
    (t : (L : CochainComplex A ℤ).X q ⟶ C.cycles q) (ht : t ≫ C.iCycles q = L.arrow.f q)
    (f : (L : CochainComplex A ℤ) ⟶ (HomologicalComplex.single A (.up ℤ) q).obj (C.homology q))
    (hf : f.f q = t ≫ C.homologyπ q ≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) q (C.homology q)).inv)
    (g : cokernel (Subobject.ofLE K L hKL) ⟶
      (HomologicalComplex.single A (.up ℤ) q).obj (C.homology q))
    (hg : cokernel.π (Subobject.ofLE K L hKL) ≫ g = f) : QuasiIso g := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  by_cases hn : n = q
  · subst n
    let π := cokernel.π (Subobject.ofLE K L hKL)
    haveI : IsIso (HomologicalComplex.homologyMap π q) :=
      canonical_graded_projection_homology_iso C q K L hK hKL
    haveI : IsIso (HomologicalComplex.homologyMap f q) :=
      canonical_step_to_single_homology_iso C q L hL t ht f hf
    have he : HomologicalComplex.homologyMap π q ≫ HomologicalComplex.homologyMap g q =
        HomologicalComplex.homologyMap f q := by rw [← HomologicalComplex.homologyMap_comp, hg]
    haveI : IsIso (HomologicalComplex.homologyMap π q ≫ HomologicalComplex.homologyMap g q) := by
      rw [he]; infer_instance
    exact IsIso.of_isIso_comp_left (HomologicalComplex.homologyMap π q) (HomologicalComplex.homologyMap g q)
  · exact (canonical_graded_homology_zero C q K L hK hL hKL n hn).isIso
      (HomologicalComplex.isZero_single_obj_homology (.up ℤ) q (C.homology q) n hn) _

theorem canonical_subcomplex_map_quasiIso {A : Type*} [Category A] [Abelian A]
    {C D : CochainComplex A ℤ} (u : C ⟶ D) (hu : QuasiIso u) (q : ℤ)
    (K : Subobject C) (L : Subobject D)
    (hK : CodexAIGC.SubcomplexOfDegreeSubobjects.CanonicalCondition C q K)
    (hL : CodexAIGC.SubcomplexOfDegreeSubobjects.CanonicalCondition D q L)
    (v : (K : CochainComplex A ℤ) ⟶ (L : CochainComplex A ℤ))
    (hv : v ≫ L.arrow = K.arrow ≫ u) : QuasiIso v := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  by_cases hn : n ≤ q
  · haveI : IsIso (HomologicalComplex.homologyMap K.arrow n) :=
      (quasiIsoAt_iff_isIso_homologyMap _ _).1 (canonical_quasiIsoAt C q K hK n hn)
    haveI : IsIso (HomologicalComplex.homologyMap L.arrow n) :=
      (quasiIsoAt_iff_isIso_homologyMap _ _).1 (canonical_quasiIsoAt D q L hL n hn)
    haveI : IsIso (HomologicalComplex.homologyMap u n) :=
      (quasiIsoAt_iff_isIso_homologyMap _ _).1 ((quasiIso_iff u).1 hu n)
    have he : HomologicalComplex.homologyMap v n ≫ HomologicalComplex.homologyMap L.arrow n =
        HomologicalComplex.homologyMap K.arrow n ≫ HomologicalComplex.homologyMap u n := by
      rw [← HomologicalComplex.homologyMap_comp, hv, HomologicalComplex.homologyMap_comp]
    haveI : IsIso (HomologicalComplex.homologyMap v n ≫ HomologicalComplex.homologyMap L.arrow n) := by
      rw [he]
      infer_instance
    exact IsIso.of_isIso_comp_right (HomologicalComplex.homologyMap v n)
      (HomologicalComplex.homologyMap L.arrow n)
  · exact (canonical_high_homology_zero C q K hK n (by omega)).isIso
      (canonical_high_homology_zero D q L hL n (by omega)) _

theorem quotient_map_quasiIso {A : Type*} [Category A] [Abelian A]
    {K L K' L' : CochainComplex A ℤ} (s : K ⟶ L) (s' : K' ⟶ L')
    [Mono s] [Mono s'] (a : K ⟶ K') (b : L ⟶ L')
    (c : cokernel s ⟶ cokernel s') (h₁ : s ≫ b = a ≫ s')
    (h₂ : b ≫ cokernel.π s' = cokernel.π s ≫ c)
    (ha : QuasiIso a) (hb : QuasiIso b) : QuasiIso c := by
  let φ : quotientSequence s ⟶ quotientSequence s' :=
    { τ₁ := a
      τ₂ := b
      τ₃ := c
      comm₁₂ := h₁.symm
      comm₂₃ := h₂ }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ
    (quotient_shortExact s) (quotient_shortExact s') ha hb

end CodexAIGC.CanonicalTruncationComparison
