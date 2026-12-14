import CodexAIGCNativeGodementTotalExactFunctor
import CodexAIGCNativeGodementTotalLowerBound
import CodexAIGCNativeFiltrationWindowBounds
import CodexAIGCExactFunctorComplexSubobjects

/-! Prepared and unverified: the actual total Godement functor transports
bounded filtrations. Each total degree uses a finite source degree window;
the original filtration need not admit a common bound in every degree. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits HomologicalComplex CochainComplex
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open ExactFunctorFiltrations NativeGodement
variable {R : Type} [CommRing R] {X : TopCat}

local instance : PreservesFiniteLimits (totalResolutionFunctor R X) :=
  Functor.preservesFiniteLimits_of_preservesHomology _
local instance : PreservesFiniteColimits (totalResolutionFunctor R X) :=
  Functor.preservesFiniteColimits_of_preservesHomology _
local instance : (totalResolutionFunctor R X).PreservesMonomorphisms := by
  infer_instance

def totalSubcomplexTermIso {K : Complex R X} (P : Subobject K) (n : ℤ) :
    (Subobject.underlying.obj (mappedSubobject (totalResolutionFunctor R X) P)).X n ≅
      ((totalResolutionFunctor R X).obj (P : Complex R X)).X n :=
  (HomologicalComplex.eval (NativeModuleSheaves.ModuleSheaf R X) (.up ℤ) n).mapIso
    (mappedSubobjectIso (totalResolutionFunctor R X) P)

theorem totalSubcomplexTerm_isZero {K : Complex R X}
    (P : Subobject K) (n : ℤ) [(P : Complex R X).IsStrictlyGE (n+1)] :
    IsZero ((Subobject.underlying.obj
      (mappedSubobject (totalResolutionFunctor R X) P)).X n) :=
  IsZero.of_iso
    (CochainComplex.isZero_of_isStrictlyGE
      ((totalResolutionFunctor R X).obj (P : Complex R X)) (n+1) n (by omega))
    (totalSubcomplexTermIso P n)

theorem totalSubcomplexArrow_isIso {K : Complex R X}
    (P : Subobject K) (n : ℤ) [(cokernel P.arrow).IsStrictlyGE (n+1)] :
    IsIso ((mappedSubobject (totalResolutionFunctor R X) P).arrow.f n) := by
  let F := totalResolutionFunctor R X
  let E := HomologicalComplex.eval (NativeModuleSheaves.ModuleSheaf R X) (.up ℤ) n
  let f := F.map P.arrow
  let e : cokernel (f.f n) ≅ (F.obj (cokernel P.arrow)).X n :=
    (PreservesCokernel.iso E f).symm ≪≫
      E.mapIso (PreservesCokernel.iso F P.arrow).symm
  have hz : IsZero (cokernel (f.f n)) := IsZero.of_iso
    (CochainComplex.isZero_of_isStrictlyGE (F.obj (cokernel P.arrow))
      (n+1) n (by omega)) e
  letI : Epi (f.f n) := Preadditive.epi_of_isZero_cokernel _ hz
  letI : IsIso (f.f n) := isIso_of_mono_of_epi _
  have h := congrArg (fun g => g.f n) (mappedSubobjectIso_hom_arrow F P)
  change (totalSubcomplexTermIso P n).hom ≫ f.f n =
    (mappedSubobject F P).arrow.f n at h
  rw [← h]
  infer_instance

def Increasing.mapTotal {K : Complex R X} (W : Increasing R X K)
    (N : ℤ) [K.IsStrictlyGE N] :
    Increasing R X ((totalResolutionFunctor R X).obj K) where
  step a := mappedSubobject (totalResolutionFunctor R X) (W.step a)
  monotone := (mappedSubobject_monotone _).comp W.monotone
  degree_lower n := by
    obtain ⟨a,ha⟩ := W.step_eventually_isStrictlyGE N n
    letI := ha a le_rfl
    exact ⟨a,totalSubcomplexTerm_isZero (W.step a) n⟩
  degree_upper n := by
    obtain ⟨a,ha⟩ := W.quotient_eventually_isStrictlyGE N n
    letI := ha a le_rfl
    exact ⟨a,totalSubcomplexArrow_isIso (W.step a) n⟩

def Decreasing.mapTotal {K : Complex R X} (H : Decreasing R X K)
    (N : ℤ) [K.IsStrictlyGE N] :
    Decreasing R X ((totalResolutionFunctor R X).obj K) where
  step a := mappedSubobject (totalResolutionFunctor R X) (H.step a)
  antitone a b hab := mappedSubobject_monotone _ (H.antitone hab)
  degree_lower n := by
    obtain ⟨p,hp⟩ := hodgeQuotient_eventually_isStrictlyGE K H N n
    letI := hp p le_rfl
    exact ⟨p,totalSubcomplexArrow_isIso (H.step p) n⟩
  degree_upper n := by
    obtain ⟨p,hp⟩ := H.step_eventually_isStrictlyGE N n
    letI := hp p le_rfl
    exact ⟨p,totalSubcomplexTerm_isZero (H.step p) n⟩

def Increasing.mapTotalGradedIso {K : Complex R X} (W : Increasing R X K)
    (N a : ℤ) [K.IsStrictlyGE N] :
    (W.mapTotal N).graded a ≅ (totalResolutionFunctor R X).obj (W.graded a) :=
  mappedSubquotientIso (totalResolutionFunctor R X)
    (W.step (a-1)) (W.step a) (W.monotone (by omega))

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
