import CodexAIGCFilteredEquivalenceStrictness

/-! Prepared, unverified: actual native GrW differential strictness after Tate
reindexing, proved from the genuine filtered chain dictionary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open CategoryTheory
namespace BoundedNativeBifilteredCochain

theorem tateGraded_differentialStrict (C : BoundedNativeBifilteredCochain)
    (k a : ℤ) (h : (C.nativeGraded (a+2*k)).DifferentialStrict) :
    ((C.tateReindex k).nativeGraded a).DifferentialStrict := by
  intro n p
  let e := C.bifiltered.tateReindexGradedIso k a
  apply FilteredEquivalenceTransport.strict_of_equiv
    (((C.tateReindex k).nativeGraded a).complex.d n (n+1)).hom
    ((C.nativeGraded (a+2*k)).complex.d n (n+1)).hom
    (HomologicalComplex.Hom.isoApp e n).toLinearEquiv
    (HomologicalComplex.Hom.isoApp e (n+1)).toLinearEquiv
    (((C.tateReindex k).nativeGraded a).filtration n |>.step p)
    (((C.tateReindex k).nativeGraded a).filtration (n+1) |>.step p)
    ((C.nativeGraded (a+2*k)).filtration n |>.step (p+k))
    ((C.nativeGraded (a+2*k)).filtration (n+1) |>.step (p+k))
    (C.bifiltered.tateReindexGraded_hodge k a n p)
    (C.bifiltered.tateReindexGraded_hodge k a (n+1) p)
  · intro x
    have hs := congrArg (fun f => f.hom x) (e.hom.comm n (n+1))
    exact hs.symm
  · exact h n (p+k)

end BoundedNativeBifilteredCochain
end CodexAIGC.MixedHodge
