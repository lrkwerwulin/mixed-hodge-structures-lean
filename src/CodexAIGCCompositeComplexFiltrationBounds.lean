import CodexAIGCExactFunctorComplexSubobjects

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.CompositeComplexFiltrationBounds
open CodexAIGC.MixedHodge.ExactFunctorFiltrations
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [F.PreservesMonomorphisms]

instance degreewise_preservesMonomorphisms :
    (F.mapHomologicalComplex (.up ℤ)).PreservesMonomorphisms where
  preserves u hu := by
    letI := hu
    apply HomologicalComplex.mono_of_mono_f
    intro n
    change Mono (F.map (u.f n))
    infer_instance

variable (G : CochainComplex C ℤ ⥤ CochainComplex C ℤ)
  [G.PreservesMonomorphisms] {K : CochainComplex C ℤ}

def termIso (P : Subobject K) (n : ℤ) :
    ((mappedSubobject (G ⋙ F.mapHomologicalComplex (.up ℤ)) P :
      CochainComplex D ℤ).X n) ≅
    F.obj ((mappedSubobject G P : CochainComplex C ℤ).X n) :=
  (HomologicalComplex.eval D (.up ℤ) n).mapIso
      (mappedSubobjectIso (G ⋙ F.mapHomologicalComplex (.up ℤ)) P) ≪≫
    F.mapIso ((HomologicalComplex.eval C (.up ℤ) n).mapIso
      (mappedSubobjectIso G P)).symm

theorem term_isZero (P : Subobject K) (n : ℤ)
    (h : IsZero ((mappedSubobject G P : CochainComplex C ℤ).X n)) :
    IsZero ((mappedSubobject (G ⋙ F.mapHomologicalComplex (.up ℤ)) P :
      CochainComplex D ℤ).X n) :=
  IsZero.of_iso (F.map_isZero h) (termIso F G P n)

theorem arrow_isIso (P : Subobject K) (n : ℤ)
    [IsIso ((mappedSubobject G P).arrow.f n)] :
    IsIso ((mappedSubobject (G ⋙ F.mapHomologicalComplex (.up ℤ)) P).arrow.f n) := by
  let eG := (HomologicalComplex.eval C (.up ℤ) n).mapIso (mappedSubobjectIso G P)
  have hG := congrArg (fun u => u.f n) (mappedSubobjectIso_hom_arrow G P)
  change eG.hom ≫ (G.map P.arrow).f n = (mappedSubobject G P).arrow.f n at hG
  have hi : IsIso (eG.hom ≫ (G.map P.arrow).f n) := by rw [hG]; infer_instance
  letI := hi
  letI : IsIso ((G.map P.arrow).f n) := IsIso.of_isIso_comp_left eG.hom _
  let eC := (HomologicalComplex.eval D (.up ℤ) n).mapIso
    (mappedSubobjectIso (G ⋙ F.mapHomologicalComplex (.up ℤ)) P)
  have hC := congrArg (fun u => u.f n)
    (mappedSubobjectIso_hom_arrow (G ⋙ F.mapHomologicalComplex (.up ℤ)) P)
  change eC.hom ≫ F.map ((G.map P.arrow).f n) =
    (mappedSubobject (G ⋙ F.mapHomologicalComplex (.up ℤ)) P).arrow.f n at hC
  rw [← hC]
  infer_instance

variable (H : CochainComplex C ℤ ⥤ CochainComplex D ℤ)
  [(G ⋙ H).PreservesMonomorphisms]

def termIsoOfEvaluation (P : Subobject K) (n : ℤ)
    (e : H ⋙ HomologicalComplex.eval D (.up ℤ) n ≅
      HomologicalComplex.eval C (.up ℤ) n ⋙ F) :
    ((mappedSubobject (G ⋙ H) P : CochainComplex D ℤ).X n) ≅
      F.obj ((mappedSubobject G P : CochainComplex C ℤ).X n) :=
  (HomologicalComplex.eval D (.up ℤ) n).mapIso (mappedSubobjectIso (G ⋙ H) P) ≪≫
    e.app (G.obj (P : CochainComplex C ℤ)) ≪≫
    F.mapIso ((HomologicalComplex.eval C (.up ℤ) n).mapIso (mappedSubobjectIso G P)).symm

theorem term_isZero_of_evaluation (P : Subobject K) (n : ℤ)
    (e : H ⋙ HomologicalComplex.eval D (.up ℤ) n ≅
      HomologicalComplex.eval C (.up ℤ) n ⋙ F)
    (h : IsZero ((mappedSubobject G P : CochainComplex C ℤ).X n)) :
    IsZero ((mappedSubobject (G ⋙ H) P : CochainComplex D ℤ).X n) :=
  IsZero.of_iso (F.map_isZero h) (termIsoOfEvaluation F G H P n e)

theorem arrow_isIso_of_evaluation (P : Subobject K) (n : ℤ)
    (e : H ⋙ HomologicalComplex.eval D (.up ℤ) n ≅
      HomologicalComplex.eval C (.up ℤ) n ⋙ F)
    [IsIso ((mappedSubobject G P).arrow.f n)] :
    IsIso ((mappedSubobject (G ⋙ H) P).arrow.f n) := by
  let eG := (HomologicalComplex.eval C (.up ℤ) n).mapIso (mappedSubobjectIso G P)
  have hG := congrArg (fun u => u.f n) (mappedSubobjectIso_hom_arrow G P)
  change eG.hom ≫ (G.map P.arrow).f n = (mappedSubobject G P).arrow.f n at hG
  have hi : IsIso (eG.hom ≫ (G.map P.arrow).f n) := by rw [hG]; infer_instance
  letI := hi
  letI : IsIso ((G.map P.arrow).f n) := IsIso.of_isIso_comp_left eG.hom _
  letI : IsIso ((H.map (G.map P.arrow)).f n) :=
    (NatIso.isIso_map_iff e (G.map P.arrow)).mpr (by
      change IsIso (F.map ((G.map P.arrow).f n))
      infer_instance)
  let eC := (HomologicalComplex.eval D (.up ℤ) n).mapIso (mappedSubobjectIso (G ⋙ H) P)
  have hC := congrArg (fun u => u.f n) (mappedSubobjectIso_hom_arrow (G ⋙ H) P)
  change eC.hom ≫ (H.map (G.map P.arrow)).f n = (mappedSubobject (G ⋙ H) P).arrow.f n at hC
  rw [← hC]
  infer_instance

end CodexAIGC.CompositeComplexFiltrationBounds
