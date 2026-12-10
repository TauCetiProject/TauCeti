/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Concentrated
public import TauCeti.Topology.Sheaves.KSheaf.Cech.GlobalSections
public import TauCeti.Topology.Sheaves.KSheaf.Pure.Basic
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.Embedding.TruncGEHomology
import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
import TauCeti.Topology.Sheaves.KSheaf.Cech.Stalk
import TauCeti.Topology.Sheaves.KSheaf.Kernel
import TauCeti.Topology.Sheaves.KSheaf.ShortExact

/-!
# The cohomology of a pure homotopy K-sheaf is Čech cohomology

Let `F` be a pure homotopy K-sheaf of complexes of modules on a compact Hausdorff space `X`
(`TopCat.KPresheaf.IsPure`, Pardon, Definition A.5.1): its stalks have cohomology only in degree
`0`, and its cohomology is locally bounded below. By Pardon's Lemma A.5.3 its cohomology in degree
`0`, `K ↦ H^0(F(K))`, is a K-sheaf (`TopCat.KPresheaf.IsPure.isKSheaf_homology_zero`). This file
proves Pardon's Proposition A.5.4 for a single pure homotopy K-sheaf: the cohomology of its global
sections is the compact-cover Čech cohomology of that K-sheaf,
`H^n(F(X)) ≅ H^n_Čech(X; H^0 F)` for every natural number `n`
(`TopCat.KPresheaf.IsPure.homologyIsoCompactCoverCechCohomology`); in negative degrees
`H^n(F(X))` vanishes by Lemma A.5.3 (`TopCat.KPresheaf.IsPure.exactAt_of_neg`).

Pardon shows that the virtual cochain complexes of a locally orientable implicit atlas are pure
(Proposition 4.3.3); for them this is the step that identifies their cohomology with Čech
cohomology of the virtual orientation sheaf (Theorem 4.3.4).

The proof compares `F` with two canonical truncations.

* The values of `F` have no cohomology in negative degrees (Lemma A.5.3), so the projection
  `F ⟶ τ^{≥0} F` onto the canonical truncation is a quasi-isomorphism on every compact set. Its
  kernel is therefore acyclic, so `τ^{≥0} F` is again a homotopy K-sheaf (homotopy K-sheaves are
  closed under quotients by homotopy K-sheaves). Its terms vanish in negative degrees, so its
  global sections compute its compact-cover Čech hypercohomology (Pardon, Proposition A.4.14;
  `TopCat.KPresheaf.isIso_compactCoverCechHypercohomologyAugmentation`).
* The canonical truncation `τ^{≤0} τ^{≥0} F` is concentrated in degree `0`, where it is
  `H^0 F`. Its inclusion into `τ^{≥0} F` is a quasi-isomorphism on every stalk, because the stalks
  of `F` have cohomology only in degree `0`, so it induces isomorphisms on compact-cover Čech
  hypercohomology (Pardon, Proposition A.4.18;
  `TopCat.KPresheaf.isIso_compactCoverCechHypercohomology_map_of_forall_quasiIso_app_singleton`).
  The Čech hypercohomology of a complex concentrated in degree `0` is the Čech cohomology of its
  degree `0` term (`TauCeti.CategoryTheory.cechHypercohomologyIsoOfIsZero`).

## Main definitions

* `TopCat.KPresheaf.IsPure.homologyIsoCompactCoverCechCohomology`: for a pure homotopy K-sheaf `F`
  on a compact Hausdorff space and `n : ℕ`, the isomorphism `H^n(F(X)) ≅ H^n_Čech(X; H^0 F)`
  with the compact-cover Čech cohomology of the K-sheaf `K ↦ H^0(F(K))`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, §4.3 (Proposition 4.3.3 and
  Theorem 4.3.4), Appendix A.4 (Proposition A.4.14 and Proposition A.4.18) and Appendix A.5
  (Definition A.5.1, Lemma A.5.3 and Proposition A.5.4).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex TauCeti.Topology

universe u

namespace TopCat.KPresheaf.IsPure

variable {X : TopCat.{u}} {R : Type u} [Ring R]
  {F : KPresheaf (CochainComplex (ModuleCat.{u} R) ℤ) X}

variable (F) in
/-- The canonical truncation `τ^{≥0}` of the values of `F`. -/
private abbrev truncGEZero : KPresheaf (CochainComplex (ModuleCat.{u} R) ℤ) X :=
  F ⋙ (ComplexShape.embeddingUpIntGE 0).truncGEFunctor _

variable (F) in
/-- The projection of `F` onto `τ^{≥0} F`. -/
private abbrev πTruncGEZero : F ⟶ truncGEZero F :=
  Functor.whiskerLeft F ((ComplexShape.embeddingUpIntGE 0).πTruncGENatTrans _)

variable (F) in
/-- The canonical truncation `τ^{≤0} τ^{≥0}` of the values of `F`, concentrated in degree `0`. -/
private abbrev truncLEZero : KPresheaf (CochainComplex (ModuleCat.{u} R) ℤ) X :=
  truncGEZero F ⋙ (ComplexShape.embeddingUpIntLE 0).truncLEFunctor _

variable (F) in
/-- The inclusion of `τ^{≤0} τ^{≥0} F` into `τ^{≥0} F`. -/
private abbrev ιTruncLEZero : truncLEZero F ⟶ truncGEZero F :=
  Functor.whiskerLeft (truncGEZero F) ((ComplexShape.embeddingUpIntLE 0).ιTruncLENatTrans _)

-- The values of `truncGEZero F` and `truncLEZero F` are, by definition of the truncation
-- functors, the truncations of the values of `F`, for which Mathlib provides these instances.

/-- The values of `τ^{≥0} F` are strictly concentrated in nonnegative degrees. -/
private instance (K : (Compacts X)ᵒᵖ) : ((truncGEZero F).obj K).IsStrictlyGE 0 :=
  inferInstanceAs (((F.obj K).truncGE 0).IsStrictlyGE 0)

/-- The values of `τ^{≤0} τ^{≥0} F` are strictly concentrated in nonnegative degrees. -/
private instance (K : (Compacts X)ᵒᵖ) : ((truncLEZero F).obj K).IsStrictlyGE 0 :=
  inferInstanceAs ((((F.obj K).truncGE 0).truncLE 0).IsStrictlyGE 0)

/-- The values of `τ^{≤0} τ^{≥0} F` are strictly concentrated in nonpositive degrees. -/
private instance (K : (Compacts X)ᵒᵖ) : ((truncLEZero F).obj K).IsStrictlyLE 0 :=
  inferInstanceAs ((((F.obj K).truncGE 0).truncLE 0).IsStrictlyLE 0)

/-- The terms of `τ^{≥0} F` vanish in negative degrees. -/
private lemma isZero_truncGEZero_X (K : (Compacts X)ᵒᵖ) {q : ℤ} (hq : q < 0) :
    IsZero (((truncGEZero F).obj K).X q) :=
  CochainComplex.isZero_of_isStrictlyGE _ 0 q hq

/-- The terms of `τ^{≤0} τ^{≥0} F` vanish outside degree `0`. -/
private lemma isZero_truncLEZero_X (K : (Compacts X)ᵒᵖ) {q : ℤ} (hq : q ≠ 0) :
    IsZero (((truncLEZero F).obj K).X q) := by
  rcases lt_or_gt_of_ne hq with hq | hq
  · exact CochainComplex.isZero_of_isStrictlyGE _ 0 q hq
  · exact CochainComplex.isZero_of_isStrictlyLE _ 0 q hq

variable [CompactSpace X] [T2Space X]

/-- Since `F` has no cohomology in negative degrees, the projection onto `τ^{≥0} F` is a
quasi-isomorphism on every compact set. -/
private lemma quasiIso_πTruncGEZero_app (hF : F.IsPure) (K : (Compacts X)ᵒᵖ) :
    QuasiIso ((πTruncGEZero F).app K) := by
  rw [Functor.whiskerLeft_app, ComplexShape.Embedding.πTruncGENatTrans_app,
    quasiIso_πTruncGE_iff_isSupported]
  exact ((F.obj K).isGE_iff 0).2 fun _ hi ↦ hF.exactAt_of_neg K.unop hi

/-- `τ^{≥0} F` is a homotopy K-sheaf: it is the quotient of `F` by the kernel of the projection,
which is acyclic on every compact set. -/
private lemma isHomotopyKSheaf_truncGEZero (hF : F.IsPure) :
    (truncGEZero F).IsHomotopyKSheaf := by
  have (K : (Compacts X)ᵒᵖ) : Epi ((πTruncGEZero F).app K) := by
    rw [Functor.whiskerLeft_app, ComplexShape.Embedding.πTruncGENatTrans_app]
    infer_instance
  have : Epi (πTruncGEZero F) := NatTrans.epi_of_epi_app _
  have hS : (ShortComplex.kernelSequence (πTruncGEZero F)).ShortExact :=
    ⟨ShortComplex.kernelSequence_exact _⟩
  refine hS.isHomotopyKSheaf_X₃ (isHomotopyKSheaf_of_acyclic fun K ↦ ?_) hF.toIsHomotopyKSheaf
  have := quasiIso_πTruncGEZero_app hF (op K)
  exact (hS.map_of_exact ((evaluation _ _).obj (op K))).acyclic_X₁ this

/-- The inclusion of `τ^{≤0} τ^{≥0} F` into `τ^{≥0} F` is a quasi-isomorphism at a compact set
where the cohomology of `F` vanishes in positive degrees, in particular on every stalk. -/
private lemma quasiIso_ιTruncLEZero_app (hF : F.IsPure) (K : (Compacts X)ᵒᵖ)
    (hK : ∀ i : ℤ, 0 < i → (F.obj K).ExactAt i) : QuasiIso ((ιTruncLEZero F).app K) := by
  have := quasiIso_πTruncGEZero_app hF K
  rw [Functor.whiskerLeft_app, ComplexShape.Embedding.ιTruncLENatTrans_app,
    quasiIso_ιTruncLE_iff_isSupported]
  exact (((truncGEZero F).obj K).isLE_iff 0).2 fun i hi ↦
    (exactAt_iff_of_quasiIsoAt ((πTruncGEZero F).app K) i).1 (hK i hi)

/-- The cohomology of `τ^{≤0} τ^{≥0} F` in degree `0` is that of `τ^{≥0} F`. -/
private def homologyTruncLEZeroIso :
    truncLEZero F ⋙ homologyFunctor _ _ 0 ≅ truncGEZero F ⋙ homologyFunctor _ _ 0 :=
  have (K : (Compacts X)ᵒᵖ) : IsIso ((Functor.whiskerRight (ιTruncLEZero F)
      (homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) 0)).app K) :=
    have := HomologicalComplex.quasiIsoAt_ιTruncLE ((truncGEZero F).obj K)
      (ComplexShape.embeddingUpIntLE 0) (j := 0) (j' := 0) (by simp)
    by
      rw [Functor.whiskerRight_app, Functor.whiskerLeft_app,
        ComplexShape.Embedding.ιTruncLENatTrans_app, homologyFunctor_map]
      infer_instance
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight (ιTruncLEZero F)
    (homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) 0))
  asIso (Functor.whiskerRight (ιTruncLEZero F) _)

/-- The cohomology of `F` in degree `0` is that of `τ^{≥0} F`. -/
private def homologyTruncGEZeroIso :
    F ⋙ homologyFunctor _ _ 0 ≅ truncGEZero F ⋙ homologyFunctor _ _ 0 :=
  have (K : (Compacts X)ᵒᵖ) : IsIso ((Functor.whiskerRight (πTruncGEZero F)
      (homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) 0)).app K) :=
    have := HomologicalComplex.quasiIsoAt_πTruncGE (F.obj K) (ComplexShape.embeddingUpIntGE 0)
      (j := 0) (j' := 0) (by simp)
    by
      rw [Functor.whiskerRight_app, Functor.whiskerLeft_app,
        ComplexShape.Embedding.πTruncGENatTrans_app, homologyFunctor_map]
      infer_instance
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight (πTruncGEZero F)
    (homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) 0))
  asIso (Functor.whiskerRight (πTruncGEZero F) _)

/-- The degree `0` term of `τ^{≤0} τ^{≥0} F` is its cohomology in degree `0`, the complex being
concentrated in degree `0`. -/
private def evalTruncLEZeroIso :
    truncLEZero F ⋙ eval _ _ 0 ≅ truncLEZero F ⋙ homologyFunctor _ _ 0 :=
  NatIso.ofComponents
    (fun K ↦
      (((truncLEZero F).obj K).iCyclesIso 0 1 (by simp)
          ((isZero_truncLEZero_X K one_ne_zero).eq_of_tgt _ _)).symm ≪≫
        ((truncLEZero F).obj K).isoHomologyπ (-1) 0 (by simp)
          ((isZero_truncLEZero_X K (by omega)).eq_of_src _ _))
    fun {K L} f ↦ by
      simp only [Iso.trans_hom, Iso.symm_hom, isoHomologyπ_hom, Category.assoc,
        Functor.comp_map, eval_map, homologyFunctor_map, homologyπ_naturality]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      rw [← cancel_mono (iCycles _ 0)]
      simp

/-- The colimit axiom for `τ^{≤0} τ^{≥0} F`: its cohomology vanishes outside degree `0`, and in
degree `0` it is the cohomology of `τ^{≥0} F`, a homotopy K-sheaf. -/
private lemma exists_isColimit_quasiIso_desc_truncLEZero (hF : F.IsPure) (K : Compacts X) :
    ∃ (c : Cocone ((Set.mono_coe K.compactNhds).functor.op ⋙ truncLEZero F)) (hc : IsColimit c),
      QuasiIso (hc.desc ((truncLEZero F).coconeOfCompacts K)) := by
  refine exists_isColimit_quasiIso_desc_of_nonempty_isColimit_homology _ K fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    obtain ⟨c, hc, _⟩ := (isHomotopyKSheaf_truncGEZero hF).exists_isColimit_quasiIso_desc K
    exact (nonempty_isColimit_coconeOfCompacts_iff_of_iso K homologyTruncLEZeroIso).2
      (nonempty_isColimit_coconeOfCompacts_homology _ K hc 0)
  · -- away from degree `0`, all the cohomology groups involved vanish
    have hz (L : Compacts X) : IsZero ((truncLEZero F ⋙ homologyFunctor _ _ n).obj (op L)) :=
      ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_truncLEZero_X (op L) hn)
    exact ⟨{ desc s := (hz K).to_ s.pt
             fac s L := (hz _).eq_of_src _ _
             uniq s m _ := (hz K).eq_of_src _ _ }⟩

/-- **Pardon, Proposition A.5.4.** For a pure homotopy K-sheaf `F` of complexes of modules on a
compact Hausdorff space `X` and a natural number `n`, the cohomology of the global sections `F(X)`
in degree `n` is the degree `n` compact-cover Čech cohomology of the K-sheaf `K ↦ H^0(F(K))`. -/
def homologyIsoCompactCoverCechCohomology (hF : F.IsPure) (n : ℕ) :
    (F.obj (op ⊤)).homology n ≅
      (compactCoverCechCohomology X (ModuleCat.{u} R) n).obj (F ⋙ homologyFunctor _ _ 0) :=
  have hG := isHomotopyKSheaf_truncGEZero hF
  have := quasiIso_πTruncGEZero_app hF (op ⊤)
  have := isIso_compactCoverCechHypercohomologyAugmentation (truncGEZero F) hG.acyclic_bot
    (fun _ _ _ _ h ↦ hG.quasiIso_mayerVietorisDesc h) 0 (fun K _ hq ↦ isZero_truncGEZero_X K hq) n
  have := isIso_compactCoverCechHypercohomology_map_of_forall_quasiIso_app_singleton
    (ιTruncLEZero F) 0
    (fun K q hq ↦ isZero_truncLEZero_X K (by omega)) (fun K _ hq ↦ isZero_truncGEZero_X K hq)
    (exists_isColimit_quasiIso_desc_truncLEZero hF) hG.exists_isColimit_quasiIso_desc
    (quasiIso_ιTruncLEZero_app hF _ fun i _ ↦ hF.acyclic_bot i)
    (fun x ↦ quasiIso_ιTruncLEZero_app hF _ fun i hi ↦ hF.exactAt_singleton x (by omega)) n
  asIso (homologyMap ((πTruncGEZero F).app (op ⊤)) n) ≪≫
    asIso (compactCoverCechHypercohomologyAugmentation (truncGEZero F) n) ≪≫
    (asIso ((compactCoverCechHypercohomology X (ModuleCat.{u} R) n).map
      (ιTruncLEZero F))).symm ≪≫
    TauCeti.CategoryTheory.cechHypercohomologyIsoOfIsZero _ _ (truncLEZero F) 0
      (fun K _ hq ↦ isZero_truncLEZero_X K hq) n n (zero_add _) ≪≫
    (compactCoverCechCohomology X (ModuleCat.{u} R) n).mapIso
      (evalTruncLEZeroIso ≪≫ homologyTruncLEZeroIso ≪≫ homologyTruncGEZeroIso.symm)

end TopCat.KPresheaf.IsPure
