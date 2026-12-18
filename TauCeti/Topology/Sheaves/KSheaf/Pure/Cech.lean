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
public import TauCeti.Algebra.Homology.TotalComplex.Functor
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.Embedding.TruncGEHomology
import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
import TauCeti.Algebra.Homology.Embedding.CochainComplex
import TauCeti.Algebra.Homology.Embedding.TruncLE
import TauCeti.Algebra.Homology.Functor.QuasiIso
import TauCeti.Topology.Sheaves.KSheaf.Cech.Stalk
import TauCeti.Topology.Sheaves.KSheaf.Kernel
import TauCeti.Topology.Sheaves.KSheaf.ShortExact
import TauCeti.Topology.Sheaves.KSheaf.Total
import TauCeti.Algebra.Homology.TotalComplex.Basic
import TauCeti.Algebra.Homology.TotalComplex.Colimit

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

The file also proves the second half of Proposition A.5.4, for finite sequences. Let
`F_a ⟶ F_(a+1) ⟶ ⋯ ⟶ F_b` be pure homotopy K-sheaves whose adjacent maps compose to zero, that
is a K-presheaf of double complexes with columns `F_p` vanishing outside `[a, b]`. The cohomology
of the total complex of the global sections is the compact-cover Čech hypercohomology of the
complex of K-sheaves `H^0(F_a) ⟶ ⋯ ⟶ H^0(F_b)`, with `H^0(F_p)` in degree `p`
(`TopCat.KPresheaf.homologyTotalComplexIsoCompactCoverCechHypercohomology`). Two-term totals,
such as the cone `[C_(n-1-•)(N, N∖Z) ⟶ C_(n-•)(M, M∖Z)]` in Pardon's Lemma A.6.4, are of this
form.

The proof compares `F` with two canonical truncations.

* The values of `F` have no cohomology in negative degrees (Lemma A.5.3), so the projection
  `F ⟶ τ^{≥0} F` onto the canonical truncation is a quasi-isomorphism on every compact set. Its
  kernel is therefore acyclic, so `τ^{≥0} F` is again a homotopy K-sheaf (homotopy K-sheaves are
  closed under quotients by homotopy K-sheaves), so its global sections compute its compact-cover
  Čech hypercohomology (Pardon, Proposition A.4.14;
  `TopCat.KPresheaf.isIso_compactCoverCechHypercohomologyAugmentation`).
* The canonical truncation `τ^{≤0} τ^{≥0} F` is concentrated in degree `0`, where it is
  `H^0 F`. Its inclusion into `τ^{≥0} F` is a quasi-isomorphism on every stalk, because the stalks
  of `F` have cohomology only in degree `0`, so it induces isomorphisms on compact-cover Čech
  hypercohomology (Pardon, Proposition A.4.18;
  `TopCat.KPresheaf.isIso_compactCoverCechHypercohomology_map_of_forall_quasiIso_app_singleton`).
  The Čech hypercohomology of a complex concentrated in degree `0` is the Čech cohomology of its
  degree `0` term (`TauCeti.CategoryTheory.cechHypercohomologyIsoOfIsZero`).

For a finite sequence the same truncations are applied to every column. The total complex of the
columns `τ^{≥0} F_p` is a homotopy K-sheaf by Pardon's Lemma A.2.11
(`TopCat.KPresheaf.isHomotopyKSheaf_totalComplex`), the total complex of the columns
`τ^{≤0} τ^{≥0} F_p` satisfies the colimit axiom by the same lemma for that axiom alone
(`TopCat.KPresheaf.exists_isColimit_quasiIso_desc_totalComplex`), and columnwise
quasi-isomorphisms of double complexes with finitely many columns induce quasi-isomorphisms of
total complexes (`HomologicalComplex₂.quasiIso_total_map_of_finite_antidiagonals`). The double
complex of the `τ^{≤0} τ^{≥0} F_p` is concentrated in the row `0`, so its total complex is that
row, the complex of the `H^0(F_p)`.

## Main definitions

* `TopCat.KPresheaf.IsPure.homologyIsoCompactCoverCechCohomology`: for a pure homotopy K-sheaf `F`
  on a compact Hausdorff space and `n : ℕ`, the isomorphism `H^n(F(X)) ≅ H^n_Čech(X; H^0 F)`
  with the compact-cover Čech cohomology of the K-sheaf `K ↦ H^0(F(K))`.
* `TopCat.KPresheaf.homologyTotalComplexIsoCompactCoverCechHypercohomology`: for a finite sequence
  of pure homotopy K-sheaves `F_p` and `n : ℤ`, the isomorphism from the cohomology of the total
  complex of the global sections to the compact-cover Čech hypercohomology of the complex of the
  `H^0(F_p)`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, §4.3 (Proposition 4.3.3 and
  Theorem 4.3.4), Appendix A.2 (Lemma A.2.11), Appendix A.4 (Proposition A.4.14 and Proposition
  A.4.18) and Appendix A.5 (Definition A.5.1, Lemma A.5.3 and Proposition A.5.4).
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

/-- The components of `πTruncGEZero F` are the projections onto the truncations. -/
private lemma πTruncGEZero_app (K : (Compacts X)ᵒᵖ) :
    (πTruncGEZero F).app K =
      HomologicalComplex.πTruncGE (F.obj K) (ComplexShape.embeddingUpIntGE 0) :=
  rfl

/-- The components of `ιTruncLEZero F` are the inclusions of the truncations. -/
private lemma ιTruncLEZero_app (K : (Compacts X)ᵒᵖ) :
    (ιTruncLEZero F).app K =
      HomologicalComplex.ιTruncLE ((truncGEZero F).obj K) (ComplexShape.embeddingUpIntLE 0) :=
  rfl

-- The values of `truncGEZero F` are, by definition of the truncation functor, the truncations
-- of the values of `F`, for which Mathlib provides this instance.

/-- The values of `τ^{≥0} F` are strictly concentrated in nonnegative degrees. -/
private instance (K : (Compacts X)ᵒᵖ) : ((truncGEZero F).obj K).IsStrictlyGE 0 :=
  inferInstanceAs (((F.obj K).truncGE 0).IsStrictlyGE 0)

/-- The terms of `τ^{≥0} F` vanish in negative degrees. -/
private lemma isZero_truncGEZero_X (K : (Compacts X)ᵒᵖ) {q : ℤ} (hq : q < 0) :
    IsZero (((truncGEZero F).obj K).X q) :=
  CochainComplex.isZero_of_isStrictlyGE _ 0 q hq

/-- The terms of `τ^{≤0} τ^{≥0} F` vanish outside degree `0`. -/
private lemma isZero_truncLEZero_X (K : (Compacts X)ᵒᵖ) {q : ℤ} (hq : q ≠ 0) :
    IsZero (((truncLEZero F).obj K).X q) :=
  ((truncGEZero F).obj K).isZero_truncLE_X_of_ne 0 q hq

variable [CompactSpace X] [T2Space X]

/-- Since `F` has no cohomology in negative degrees, the projection onto `τ^{≥0} F` is a
quasi-isomorphism on every compact set. -/
private lemma quasiIso_πTruncGEZero_app (hF : F.IsPure) (K : (Compacts X)ᵒᵖ) :
    QuasiIso ((πTruncGEZero F).app K) := by
  rw [πTruncGEZero_app, quasiIso_πTruncGE_iff_isSupported]
  exact ((F.obj K).isGE_iff 0).2 fun _ hi ↦ hF.exactAt_of_neg K.unop hi

/-- `τ^{≥0} F` is a homotopy K-sheaf: it is the quotient of `F` by the kernel of the projection,
which is acyclic on every compact set. -/
private lemma isHomotopyKSheaf_truncGEZero (hF : F.IsPure) :
    (truncGEZero F).IsHomotopyKSheaf := by
  have (K : (Compacts X)ᵒᵖ) : Epi ((πTruncGEZero F).app K) := by
    rw [πTruncGEZero_app]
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
  rw [ιTruncLEZero_app, quasiIso_ιTruncLE_iff_isSupported]
  exact (((truncGEZero F).obj K).isLE_iff 0).2 fun i hi ↦
    (exactAt_iff_of_quasiIsoAt ((πTruncGEZero F).app K) i).1 (hK i hi)

/-- The cohomology of `τ^{≤0} τ^{≥0} F` in degree `0` is that of `τ^{≥0} F`. -/
private def homologyTruncLEZeroIso :
    truncLEZero F ⋙ homologyFunctor _ _ 0 ≅ truncGEZero F ⋙ homologyFunctor _ _ 0 :=
  have := ((ιTruncLEZero F).isIso_whiskerRight_homologyFunctor_iff 0).2 fun K ↦ by
    rw [ιTruncLEZero_app]
    exact HomologicalComplex.quasiIsoAt_ιTruncLE _ _ (j := 0) (j' := 0) (by simp)
  asIso (Functor.whiskerRight (ιTruncLEZero F) _)

variable (R) in
/-- The degree `0` term of `τ^{≤0} τ^{≥0} K` is the cohomology `H^0(K)`, naturally in `K`. -/
private def truncLEZeroXIsoHomology :
    (ComplexShape.embeddingUpIntGE 0).truncGEFunctor (ModuleCat.{u} R) ⋙
        (ComplexShape.embeddingUpIntLE 0).truncLEFunctor (ModuleCat.{u} R) ⋙
          HomologicalComplex.eval _ _ 0 ≅
      homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) 0 :=
  have (K : CochainComplex (ModuleCat.{u} R) ℤ) :
      IsIso (homologyMap (K.πTruncGE 0) 0) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).1 (CochainComplex.quasiIsoAt_πTruncGE K 0 0 le_rfl)
  NatIso.ofComponents
    (fun (K : CochainComplex (ModuleCat.{u} R) ℤ) ↦ (K.truncGE 0).truncLEXIsoHomology 0 ≪≫
      (asIso (homologyMap (K.πTruncGE 0) 0)).symm)
    fun {K L : CochainComplex (ModuleCat.{u} R) ℤ} f ↦ by
      dsimp
      rw [reassoc_of% CochainComplex.truncLEXIsoHomology_hom_naturality (K.truncGE 0)
        (L := L.truncGE 0) (truncGEMap f (ComplexShape.embeddingUpIntGE 0)) 0, Category.assoc]
      refine (cancel_epi ((K.truncGE 0).truncLEXIsoHomology 0).hom).2 ?_
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← homologyMap_comp,
        ← homologyMap_comp]
      congr 1
      exact (((ComplexShape.embeddingUpIntGE 0).πTruncGENatTrans _).naturality f).symm

/-- The colimit axiom for `τ^{≤0} τ^{≥0} F`: its cohomology vanishes outside degree `0`, and in
degree `0` it is the cohomology of `τ^{≥0} F`, a homotopy K-sheaf. -/
private lemma exists_isColimit_quasiIso_desc_truncLEZero (hF : F.IsPure) (K : Compacts X) :
    ∃ (c : Cocone ((Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ truncLEZero F))
      (hc : IsColimit c),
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
    (fun _ _ _ _ h ↦ hG.quasiIso_mayerVietorisDesc h) n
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
      (Functor.isoWhiskerLeft F (truncLEZeroXIsoHomology R))

end TopCat.KPresheaf.IsPure

/-! ### Totals of finite sequences of pure homotopy K-sheaves -/

namespace TopCat.KPresheaf

open ComplexShape HomologicalComplex₂ IsPure

variable {X : TopCat.{u}} {R : Type u} [Ring R]

variable (R) in
/-- The canonical truncation `τ^{≥0}` applied to every column of a double complex. -/
private abbrev truncGEZeroColumns :
    HomologicalComplex₂ (ModuleCat.{u} R) (up ℤ) (up ℤ) ⥤
      HomologicalComplex₂ (ModuleCat.{u} R) (up ℤ) (up ℤ) :=
  ((embeddingUpIntGE 0).truncGEFunctor (ModuleCat.{u} R)).mapHomologicalComplex (up ℤ)

variable (R) in
/-- The canonical truncation `τ^{≤0} τ^{≥0}` applied to every column of a double complex. -/
private abbrev truncLEZeroColumns :
    HomologicalComplex₂ (ModuleCat.{u} R) (up ℤ) (up ℤ) ⥤
      HomologicalComplex₂ (ModuleCat.{u} R) (up ℤ) (up ℤ) :=
  ((embeddingUpIntGE 0).truncGEFunctor (ModuleCat.{u} R) ⋙
    (embeddingUpIntLE 0).truncLEFunctor (ModuleCat.{u} R)).mapHomologicalComplex (up ℤ)

variable (R) in
/-- The projection of every column of a double complex onto its truncation `τ^{≥0}`. -/
private def πTruncGEZeroColumns : 𝟭 _ ⟶ truncGEZeroColumns R where
  app L :=
    { f p := (L.X p).πTruncGE (embeddingUpIntGE 0)
      comm' p q _ := (((embeddingUpIntGE 0).πTruncGENatTrans _).naturality (L.d p q)).symm }
  naturality _ _ φ := by
    ext p : 1
    exact ((embeddingUpIntGE 0).πTruncGENatTrans _).naturality (φ.f p)

variable (R) in
/-- The inclusion of `τ^{≤0} τ^{≥0}` into `τ^{≥0}`, in every column of a double complex. -/
private def ιTruncLEZeroColumns : truncLEZeroColumns R ⟶ truncGEZeroColumns R where
  app L :=
    { f p := ((L.X p).truncGE (embeddingUpIntGE 0)).ιTruncLE (embeddingUpIntLE 0)
      comm' p q _ := (((embeddingUpIntLE 0).ιTruncLENatTrans _).naturality
        (((embeddingUpIntGE 0).truncGEFunctor _).map (L.d p q))).symm }
  naturality _ _ φ := by
    ext p : 1
    exact ((embeddingUpIntLE 0).ιTruncLENatTrans _).naturality
      (((embeddingUpIntGE 0).truncGEFunctor _).map (φ.f p))

variable (F : KPresheaf (HomologicalComplex₂ (ModuleCat.{u} R) (up ℤ) (up ℤ)) X) (a b : ℤ)
  (hF : ∀ K p, p < a ∨ b < p → IsZero ((F.obj K).X p))

include hF in
/-- The columns of `τ^{≥0} F` vanish outside `[a, b]`. -/
private lemma isZero_truncGEZeroColumns_X (K : (Compacts X)ᵒᵖ) (p : ℤ) (hp : p < a ∨ b < p) :
    IsZero (((F ⋙ truncGEZeroColumns R).obj K).X p) :=
  ((embeddingUpIntGE 0).truncGEFunctor _).map_isZero (hF K p hp)

include hF in
/-- The columns of `τ^{≤0} τ^{≥0} F` vanish outside `[a, b]`. -/
private lemma isZero_truncLEZeroColumns_X (K : (Compacts X)ᵒᵖ) (p : ℤ) (hp : p < a ∨ b < p) :
    IsZero (((F ⋙ truncLEZeroColumns R).obj K).X p) :=
  ((embeddingUpIntGE 0).truncGEFunctor _ ⋙ (embeddingUpIntLE 0).truncLEFunctor _).map_isZero
    (hF K p hp)

/-- The total complex of `τ^{≤0} τ^{≥0} F`, whose columns are concentrated in degree `0`, is the
complex of K-presheaves `p ↦ H^0(F_p)`: it is the row `0` of the double complex, whose terms are
the `H^0(F_p)`. -/
private def totalComplexTruncLEZeroColumnsIso
    [∀ K, ((F ⋙ truncLEZeroColumns R).obj K).HasTotal (up ℤ)] :
    (F ⋙ truncLEZeroColumns R).totalComplex (up ℤ) ≅
      F ⋙ (homologyFunctor (ModuleCat.{u} R) (up ℤ) 0).mapHomologicalComplex (up ℤ) :=
  letI (K : (Compacts X)ᵒᵖ) :
      ((F ⋙ truncLEZeroColumns R ⋙ HomologicalComplex₂.flipFunctor _ _ _).obj K).HasTotal
        (up ℤ) :=
    inferInstanceAs (((HomologicalComplex₂.flipFunctor _ _ _).obj
      ((F ⋙ truncLEZeroColumns R).obj K)).HasTotal (up ℤ))
  -- the rows `q ≠ 0` vanish, the columns of `τ^{≤0} τ^{≥0} F` being concentrated in degree `0`
  have hrow (K : (Compacts X)ᵒᵖ) (q : ℤ) (hq : q ≠ 0) :
      IsZero (((F ⋙ truncLEZeroColumns R ⋙ HomologicalComplex₂.flipFunctor _ _ _).obj K).X q) :=
    (IsZero.iff_id_eq_zero _).2 (by
      ext p : 1
      exact (isZero_truncLEZero_X (F := F ⋙ eval _ _ p) K hq).eq_of_src _ _)
  (NatIso.ofComponents (fun K ↦ ((F ⋙ truncLEZeroColumns R).obj K).totalFlipIso (up ℤ))
      fun f ↦ total_map_flip_totalFlipIso_hom ((F ⋙ truncLEZeroColumns R).map f) (up ℤ) :
    (F ⋙ truncLEZeroColumns R ⋙ HomologicalComplex₂.flipFunctor _ _ _).totalComplex (up ℤ) ≅
      (F ⋙ truncLEZeroColumns R).totalComplex (up ℤ)).symm ≪≫
  ((F ⋙ truncLEZeroColumns R ⋙ HomologicalComplex₂.flipFunctor _ _ _).shiftIsoTotalComplexOfIsZero
    0 hrow).symm ≪≫
  Functor.isoWhiskerLeft _
    (shiftFunctorZero' (CochainComplex (ModuleCat.{u} R) ℤ) (-0) (by simp)) ≪≫
  Functor.rightUnitor _ ≪≫
  -- the row `0` is the complex of the `H^0(F_p)`
  NatIso.ofComponents
    (fun K ↦ HomologicalComplex.Hom.isoOfComponents
      (fun p ↦ (truncLEZeroXIsoHomology R).app ((F.obj K).X p))
      fun p q _ ↦ ((truncLEZeroXIsoHomology R).hom.naturality ((F.obj K).d p q)).symm)
    fun f ↦ by
      ext p : 1
      simp only [comp_f, Hom.isoOfComponents_hom_f]
      exact (truncLEZeroXIsoHomology R).hom.naturality ((F.map f).f p)

/-- The column `p` of `τ^{≤0} τ^{≥0} F` is `τ^{≤0} τ^{≥0} F_p`. -/
private def truncLEZeroColumnsEvalIso (p : ℤ) :
    truncLEZero (F ⋙ eval _ _ p) ≅ (F ⋙ truncLEZeroColumns R) ⋙ eval _ _ p :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    -- both sides are, by definition, `τ^{≤0} τ^{≥0}` applied to the column `p` of `F.map _`
    rfl

include hF in
/-- The total complex of `τ^{≥0} F` vanishes in degrees below `a`. -/
private lemma isZero_totalComplex_truncGEZeroColumns_X
    [∀ K, ((F ⋙ truncGEZeroColumns R).obj K).HasTotal (up ℤ)] (K : (Compacts X)ᵒᵖ) (q : ℤ)
    (hq : q < a) : IsZero ((((F ⋙ truncGEZeroColumns R).totalComplex (up ℤ)).obj K).X q) :=
  (IsZero.iff_id_eq_zero _).2 <| total.hom_ext _ fun p r h ↦ IsZero.eq_of_src (by
    simp only [ComplexShape.π_def] at h
    by_cases hp : p < a ∨ b < p
    · exact (eval _ _ _).map_isZero (isZero_truncGEZeroColumns_X F a b hF K p hp)
    -- the column `p` of `τ^{≥0} F` is, by definition, `τ^{≥0} F_p`
    · exact isZero_truncGEZero_X (F := F ⋙ eval _ _ p) K (by omega)) _ _

include hF in
/-- The total complex of `τ^{≤0} τ^{≥0} F` vanishes in degrees below `a`. -/
private lemma isZero_totalComplex_truncLEZeroColumns_X
    [∀ K, ((F ⋙ truncLEZeroColumns R).obj K).HasTotal (up ℤ)] (K : (Compacts X)ᵒᵖ) (q : ℤ)
    (hq : q < a) : IsZero ((((F ⋙ truncLEZeroColumns R).totalComplex (up ℤ)).obj K).X q) :=
  (IsZero.iff_id_eq_zero _).2 <| total.hom_ext _ fun p r h ↦ IsZero.eq_of_src (by
    simp only [ComplexShape.π_def] at h
    by_cases hp : p < a ∨ b < p
    · exact (eval _ _ _).map_isZero (isZero_truncLEZeroColumns_X F a b hF K p hp)
    -- the column `p` of `τ^{≤0} τ^{≥0} F` is, by definition, `τ^{≤0} τ^{≥0} F_p`
    · exact isZero_truncLEZero_X (F := F ⋙ eval _ _ p) K (by omega)) _ _

variable [CompactSpace X] [T2Space X] [∀ K, (F.obj K).HasTotal (up ℤ)]
  (hcol : ∀ p, a ≤ p → p ≤ b → IsPure (F ⋙ eval _ _ p))

/-- The projection of `F` onto `τ^{≥0} F`, column by column. -/
private abbrev πTruncGEZeroColumnsApp : F ⟶ F ⋙ truncGEZeroColumns R :=
  F.rightUnitor.inv ≫ Functor.whiskerLeft F (πTruncGEZeroColumns R)

include hF hcol in
/-- Since the columns of `F` have no cohomology in negative degrees, the projection onto
`τ^{≥0} F` induces a quasi-isomorphism of total complexes on every compact set. -/
private lemma quasiIso_totalComplex_πTruncGEZeroColumns_app
    [∀ K, ((F ⋙ truncGEZeroColumns R).obj K).HasTotal (up ℤ)] (K : (Compacts X)ᵒᵖ) :
    QuasiIso ((NatTrans.totalComplex (up ℤ) (πTruncGEZeroColumnsApp F)).app K) :=
  quasiIso_total_map_of_finite_antidiagonals _ (finite_antidiagonals_of_isZero_X _ a b (hF K))
    (finite_antidiagonals_of_isZero_X _ a b (isZero_truncGEZeroColumns_X F a b hF K))
    (Or.inl fun p ↦ by
      by_cases hp : p < a ∨ b < p
      · exact quasiIso_of_acyclic _ (acyclic_of_isZero _ (hF K p hp))
          (acyclic_of_isZero _ (isZero_truncGEZeroColumns_X F a b hF K p hp))
      -- the column `p` of the projection is, by definition, the projection of `F_p`
      · have h := quasiIso_πTruncGEZero_app (hcol p (by omega) (by omega)) K
        rw [πTruncGEZero_app] at h
        exact h)

omit [∀ K, (F.obj K).HasTotal (up ℤ)] in
include hF hcol in
/-- The inclusion of `τ^{≤0} τ^{≥0} F` into `τ^{≥0} F` induces a quasi-isomorphism of total
complexes at a compact set where the cohomology of the columns of `F` vanishes in positive
degrees, in particular on every stalk. -/
private lemma quasiIso_totalComplex_ιTruncLEZeroColumns_app
    [∀ K, ((F ⋙ truncGEZeroColumns R).obj K).HasTotal (up ℤ)]
    [∀ K, ((F ⋙ truncLEZeroColumns R).obj K).HasTotal (up ℤ)] (K : (Compacts X)ᵒᵖ)
    (hK : ∀ p, a ≤ p → p ≤ b → ∀ i : ℤ, 0 < i → ((F.obj K).X p).ExactAt i) :
    QuasiIso ((NatTrans.totalComplex (up ℤ)
      (Functor.whiskerLeft F (ιTruncLEZeroColumns R))).app K) :=
  quasiIso_total_map_of_finite_antidiagonals _
    (finite_antidiagonals_of_isZero_X _ a b (isZero_truncLEZeroColumns_X F a b hF K))
    (finite_antidiagonals_of_isZero_X _ a b (isZero_truncGEZeroColumns_X F a b hF K))
    (Or.inl fun p ↦ by
      by_cases hp : p < a ∨ b < p
      · exact quasiIso_of_acyclic _
          (acyclic_of_isZero _ (isZero_truncLEZeroColumns_X F a b hF K p hp))
          (acyclic_of_isZero _ (isZero_truncGEZeroColumns_X F a b hF K p hp))
      -- the column `p` of the inclusion is, by definition, the inclusion for `F_p`
      · have h := quasiIso_ιTruncLEZero_app (hcol p (by omega) (by omega)) K
          (hK p (by omega) (by omega))
        rw [ιTruncLEZero_app] at h
        exact h)

include hF hcol in
/-- **Pardon, Proposition A.5.4, for finite sequences.** Let `F` be a K-presheaf of double
complexes of modules on a compact Hausdorff space `X`, that is a finite sequence
`F_a ⟶ F_(a+1) ⟶ ⋯ ⟶ F_b` of K-presheaves of cochain complexes `F_p = (F -).X p` whose adjacent
maps compose to zero, with `F_p = 0` for `p ∉ [a, b]`. If every `F_p` with `a ≤ p ≤ b` is a pure
homotopy K-sheaf, then the cohomology of the total complex of the global sections `F(X)` in degree
`n` is the degree `n` compact-cover Čech hypercohomology of the complex of K-sheaves
`H^0(F_a) ⟶ H^0(F_(a+1)) ⟶ ⋯ ⟶ H^0(F_b)`, with `H^0(F_p)` in degree `p`. -/
def homologyTotalComplexIsoCompactCoverCechHypercohomology (n : ℤ) :
    ((F.totalComplex (up ℤ)).obj (op ⊤)).homology n ≅
      (compactCoverCechHypercohomology X (ModuleCat.{u} R) n).obj
        (F ⋙ (homologyFunctor (ModuleCat.{u} R) (up ℤ) 0).mapHomologicalComplex (up ℤ)) :=
  letI (K : (Compacts X)ᵒᵖ) : ((F ⋙ truncGEZeroColumns R).obj K).HasTotal (up ℤ) :=
    hasTotal_of_isZero_X _ a b (isZero_truncGEZeroColumns_X F a b hF K)
  letI (K : (Compacts X)ᵒᵖ) : ((F ⋙ truncLEZeroColumns R).obj K).HasTotal (up ℤ) :=
    hasTotal_of_isZero_X _ a b (isZero_truncLEZeroColumns_X F a b hF K)
  -- the total complex of `τ^{≥0} F` is a homotopy K-sheaf (Pardon, Lemma A.2.11); its column `p`
  -- is, by definition, `τ^{≥0} F_p`
  have hG : IsHomotopyKSheaf ((F ⋙ truncGEZeroColumns R).totalComplex (up ℤ)) :=
    isHomotopyKSheaf_totalComplex _ a b (isZero_truncGEZeroColumns_X F a b hF)
      fun p hp hp' ↦ isHomotopyKSheaf_truncGEZero (hcol p hp hp')
  have := quasiIso_totalComplex_πTruncGEZeroColumns_app F a b hF hcol (op ⊤)
  have := isIso_compactCoverCechHypercohomologyAugmentation _ hG.acyclic_bot
    (fun _ _ _ _ h ↦ hG.quasiIso_mayerVietorisDesc h) n
  have := isIso_compactCoverCechHypercohomology_map_of_forall_quasiIso_app_singleton
    (NatTrans.totalComplex (up ℤ) (Functor.whiskerLeft F (ιTruncLEZeroColumns R))) a
    (isZero_totalComplex_truncLEZeroColumns_X F a b hF)
    (isZero_totalComplex_truncGEZeroColumns_X F a b hF)
    (exists_isColimit_quasiIso_desc_totalComplex _ a b (isZero_truncLEZeroColumns_X F a b hF)
      fun p hp hp' K ↦ exists_isColimit_quasiIso_desc_of_iso (truncLEZeroColumnsEvalIso F p) K
        (exists_isColimit_quasiIso_desc_truncLEZero (hcol p hp hp') K))
    hG.exists_isColimit_quasiIso_desc
    (quasiIso_totalComplex_ιTruncLEZeroColumns_app F a b hF hcol _
      fun p hp hp' i _ ↦ (hcol p hp hp').acyclic_bot i)
    (fun x ↦ quasiIso_totalComplex_ιTruncLEZeroColumns_app F a b hF hcol _
      fun p hp hp' i hi ↦ (hcol p hp hp').exactAt_singleton x (by omega)) n
  asIso (homologyMap ((NatTrans.totalComplex (up ℤ) (πTruncGEZeroColumnsApp F)).app (op ⊤)) n) ≪≫
    asIso (compactCoverCechHypercohomologyAugmentation _ n) ≪≫
    (asIso ((compactCoverCechHypercohomology X (ModuleCat.{u} R) n).map
      (NatTrans.totalComplex (up ℤ) (Functor.whiskerLeft F (ιTruncLEZeroColumns R))))).symm ≪≫
    (compactCoverCechHypercohomology X (ModuleCat.{u} R) n).mapIso
      (totalComplexTruncLEZeroColumnsIso F)

end TopCat.KPresheaf
