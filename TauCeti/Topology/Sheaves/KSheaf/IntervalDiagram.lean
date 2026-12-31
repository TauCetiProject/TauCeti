/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Embedding.MapExtend
public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram.ExactAt
public import TauCeti.Topology.Sheaves.KSheaf.Pure.Basic
public import TauCeti.Topology.Sheaves.KSheaf.Total
import Mathlib.Data.Fintype.Order

/-!
# Totals of interval diagrams of homotopy K-sheaves

Let `S` be a finite partially ordered set and `F` a K-presheaf on `X` of interval diagrams on `S`
of chain complexes: for each compact set `K` an interval diagram `F(K)`, whose value `F(K)[s, t]`
on an interval `s ≤ t` is a chain complex, restricting functorially in `K`. Its flag total
`K ↦ Tot F(K)` (`TauCeti.IntervalDiagram.totalFunctor`) is the finite homotopy colimit that glues
the local virtual complexes of an implicit atlas into its virtual cochain complex. Read in cochain
degrees `N - •` through the embedding `n ↦ N - n` (`ComplexShape.embeddingUpIntLE N`), as the
relative chains of an atlas are, it is a K-presheaf of cochain complexes.

**Pardon's Lemma A.8.1**
(`TopCat.KPresheaf.isHomotopyKSheaf_comp_intervalDiagramTotalFunctor_comp_extendFunctor`): if every
value `K ↦ F(K)[s, t]`, read in cochain degrees `M - •`, is a homotopy K-sheaf for every `M`, then
so is the total, read in cochain degrees `N - •`. The flag total of `F(K)` is the total complex of
its flag complex, a first-quadrant bicomplex whose column `p` is the coproduct of the
`F(K)[s₀, sₚ]` over the flags `s₀ < ⋯ < sₚ` (`TauCeti.IntervalDiagram.isColimitFlagComplexCofan`).
Flipping it (`TauCeti.IntervalDiagram.totalFunctorIsoFlip`), the columns become the rows, there
are finitely many of them since `S` is finite, and each is a finite coproduct of homotopy
K-sheaves (`TopCat.KPresheaf.isHomotopyKSheaf_of_isColimit_cofan`). The total of a first-quadrant
bicomplex with finitely many rows of homotopy K-sheaves is a homotopy K-sheaf
(`TopCat.KPresheaf.isHomotopyKSheaf_comp_homologicalComplex₂TotalFunctor_comp_extendFunctor`).

The flag length `p` lowers the cochain degree by `p`, so the row `p` is read in cochain degrees
`N - p - •`; this is why the hypothesis is asked for every reading `M - •` of the values. Reading
a K-presheaf of chain complexes in other cochain degrees is a shift, so it is a homotopy K-sheaf in
one reading exactly when it is in every other
(`TopCat.KPresheaf.isHomotopyKSheaf_comp_extendFunctor_embeddingUpIntLE_iff`).

**Interval diagrams of K-presheaves of cochain complexes.** An interval diagram `D` on `S` of
K-presheaves of cochain complexes, read in the chain degrees `N - •`, is such a K-presheaf of
interval diagrams (`TopCat.KPresheaf.intervalDiagramRestriction`), and its flag total, extended back
to cochain degrees, is a K-presheaf of cochain complexes
(`TopCat.KPresheaf.intervalDiagramTotal`), functorial in `D`
(`TopCat.KPresheaf.intervalDiagramTotalMap`). If the values of `D` are homotopy K-sheaves
concentrated in the cochain degrees `≤ N`, the total is a homotopy K-sheaf
(`TopCat.KPresheaf.isHomotopyKSheaf_intervalDiagramTotal`): restricting a value to the chain degrees
and extending back is then its stupid truncation, an isomorphism, so Lemma A.8.1 applies.

**Purity of the total.** If the values `K ↦ F(K)[s, t]`, read in cochain degrees `N - •`, are
pure homotopy K-sheaves (`TopCat.KPresheaf.IsPure`), then so is the total, read in the same
degrees, exactly when the cohomology of its stalks `Tot F({x})` vanishes in negative degrees
(`TopCat.KPresheaf.isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_iff`). The other
conditions of purity always pass to the total: since a flag lowers the cochain degree, the stalk
cohomology of the total vanishes in positive degrees with that of the values, and the local lower
bounds of the finitely many values give a local lower bound for the total, lowered by the length of
the longest flag (`TauCeti.IntervalDiagram.exactAt_extend_total`). The vanishing in negative
degrees is not automatic: for the diagram on `{0 < 1}` whose three values are one pure homotopy
K-sheaf `G`, with zero arrows between distinct intervals, the stalk cohomology of the total in
degree `-1` at `x` is that of `G({x})` in degree `0`. In Pardon's pure gluing (Lemma A.8.2) it
comes from the shape of the open cover over which the diagram is glued.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. **20** (2016), 779–1034, Appendix A.7 (interval
  diagrams, Definition A.7.2), Appendix A.5 (pure homotopy K-sheaves, Definition A.5.1) and
  Appendix A.8 (Lemmas A.8.1 and A.8.2).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace ComplexShape Finset TauCeti
open TauCeti.IntervalDiagram

universe w w' v u

namespace TopCat.KPresheaf

section IntervalDiagramTotal

variable {X : TopCat.{w}} {C : Type u} [Category.{v} C] [Preadditive C] {S : Type w'}
  [PartialOrder S] (D : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)) (N : ℤ)

-- The body is exposed so that the values and maps are definitionally the restricted values and
-- arrows of `D`: the statements of `intervalDiagramRestriction_obj_obj` and its companions
-- typecheck only then.
/-- An interval diagram `D` of K-presheaves of cochain complexes, read in the chain degrees `N - •`
(`ComplexShape.embeddingUpIntLE N`), as a K-presheaf of interval diagrams of chain complexes: its
value on a compact set `K` is the interval diagram `I ↦ D[I](K)` restricted to these degrees. -/
@[expose]
def intervalDiagramRestriction : KPresheaf (IntervalDiagram S (ChainComplex C ℕ)) X :=
  (D ⋙ (Functor.whiskeringRight _ _ _).obj ((embeddingUpIntLE N).restrictionFunctor C)).flip

/-- The value of the diagram of `K` on an interval `I` is `D[I](K)` in chain degrees. -/
@[simp]
theorem intervalDiagramRestriction_obj_obj (K : (Compacts X)ᵒᵖ)
    (x : (NonemptyInterval S)ᵒᵖ) :
    ((intervalDiagramRestriction D N).obj K).obj x =
      ((D.obj x).obj K).restriction (embeddingUpIntLE N) :=
  (rfl)

/-- The arrows of the diagram of `K` are the arrows of `D` at `K`, in chain degrees. -/
theorem intervalDiagramRestriction_obj_map (K : (Compacts X)ᵒᵖ)
    {x y : (NonemptyInterval S)ᵒᵖ} (f : x ⟶ y) :
    ((intervalDiagramRestriction D N).obj K).map f =
      HomologicalComplex.restrictionMap ((D.map f).app K) (embeddingUpIntLE N) :=
  (rfl)

/-- For `K ⊆ L`, the map of diagrams from `L` to `K` is the restriction of every value of `D`. -/
theorem intervalDiagramRestriction_map_app {K L : (Compacts X)ᵒᵖ} (h : K ⟶ L)
    (x : (NonemptyInterval S)ᵒᵖ) :
    ((intervalDiagramRestriction D N).map h).app x =
      HomologicalComplex.restrictionMap ((D.obj x).map h) (embeddingUpIntLE N) :=
  (rfl)

variable {D} {D' : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)} (f : D ⟶ D')

/-- A map of interval diagrams of K-presheaves of cochain complexes, read in the chain degrees
`N - •`. -/
def intervalDiagramRestrictionMap :
    intervalDiagramRestriction D N ⟶ intervalDiagramRestriction D' N :=
  (flipFunctor _ _ _).map (Functor.whiskerRight f _)

/-- The component of the map in chain degrees at a compact set `K` and an interval `I` is the
component of `f` in chain degrees. -/
@[simp]
theorem intervalDiagramRestrictionMap_app_app (K : (Compacts X)ᵒᵖ) (x : (NonemptyInterval S)ᵒᵖ) :
    ((intervalDiagramRestrictionMap N f).app K).app x =
      HomologicalComplex.restrictionMap ((f.app x).app K) (embeddingUpIntLE N) :=
  (rfl)

variable (D) in
/-- Reading the identity of `D` in chain degrees gives the identity. -/
@[simp]
theorem intervalDiagramRestrictionMap_id :
    intervalDiagramRestrictionMap N (𝟙 D) = 𝟙 (intervalDiagramRestriction D N) :=
  NatTrans.ext <| funext fun _ ↦ NatTrans.ext <| funext fun _ ↦
    HomologicalComplex.restrictionMap_id _ _

/-- Reading a composite of maps of interval diagrams in chain degrees is the composite of the
maps read in chain degrees. -/
@[reassoc, simp]
theorem intervalDiagramRestrictionMap_comp
    {D'' : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)} (g : D' ⟶ D'') :
    intervalDiagramRestrictionMap N (f ≫ g) =
      intervalDiagramRestrictionMap N f ≫ intervalDiagramRestrictionMap N g := by
  rw [intervalDiagramRestrictionMap, Functor.whiskerRight_comp, Functor.map_comp]
  -- The two sides differ only in writing `intervalDiagramRestriction D N`, … as the flips of
  -- `D ⋙ (whiskeringRight _ _ _).obj restrictionFunctor`, … they are by definition.
  rfl

@[simp]
theorem intervalDiagramRestrictionMap_zero :
    intervalDiagramRestrictionMap N (0 : D ⟶ D') = 0 := by
  refine NatTrans.ext (funext fun K ↦ NatTrans.ext (funext fun x ↦ ?_))
  simp only [intervalDiagramRestrictionMap_app_app, NatTrans.app_zero]
  exact ((embeddingUpIntLE N).restrictionFunctor C).map_zero _ _

variable (D) [HasZeroObject C] [HasFiniteCoproducts C] [HasCoproducts.{w'} C]

-- The body is exposed so that the values and restrictions are definitionally the extended totals
-- (`intervalDiagramTotal_obj`, `intervalDiagramTotal_map`).
/-- **The flag total of an interval diagram of K-presheaves of cochain complexes**, formed in the
chain degrees `N - •`: the K-presheaf whose value on a compact set `K` is the flag total
(`TauCeti.IntervalDiagram.total`) of the diagram `I ↦ D[I](K)` restricted to these degrees,
extended back to the cochain degrees `q ∈ ℤ`. A flag of length `p` lowers the cochain degree
by `p`. -/
@[expose]
noncomputable def intervalDiagramTotal : KPresheaf (CochainComplex C ℤ) X :=
  intervalDiagramRestriction D N ⋙ IntervalDiagram.totalFunctor S C ⋙
    (embeddingUpIntLE N).extendFunctor C

/-- The value of the total on a compact set `K` is the total of the diagram of `K` in chain degrees,
extended to cochain degrees. -/
@[simp]
theorem intervalDiagramTotal_obj (K : (Compacts X)ᵒᵖ) :
    (intervalDiagramTotal D N).obj K =
      ((intervalDiagramRestriction D N).obj K).total.extend (embeddingUpIntLE N) :=
  (rfl)

/-- The restrictions of the total are induced by the restrictions of the values of `D`. -/
theorem intervalDiagramTotal_map {K L : (Compacts X)ᵒᵖ} (h : K ⟶ L) :
    (intervalDiagramTotal D N).map h =
      HomologicalComplex.extendMap
        (IntervalDiagram.totalMap ((intervalDiagramRestriction D N).map h)) (embeddingUpIntLE N) :=
  (rfl)

variable {D}

/-- **The map of flag totals** induced by a map `f` of interval diagrams of K-presheaves of cochain
complexes. -/
noncomputable def intervalDiagramTotalMap : intervalDiagramTotal D N ⟶ intervalDiagramTotal D' N :=
  Functor.whiskerRight (intervalDiagramRestrictionMap N f)
    (IntervalDiagram.totalFunctor S C ⋙ (embeddingUpIntLE N).extendFunctor C)

/-- On a compact set `K`, the map of flag totals is the map of extended totals induced by the
components of `f` at `K`. -/
theorem intervalDiagramTotalMap_app (K : (Compacts X)ᵒᵖ) :
    (intervalDiagramTotalMap N f).app K =
      HomologicalComplex.extendMap
        (IntervalDiagram.totalMap ((intervalDiagramRestrictionMap N f).app K))
        (embeddingUpIntLE N) :=
  (rfl)

variable (D) in
/-- The map of flag totals induced by the identity of `D` is the identity. -/
@[simp]
theorem intervalDiagramTotalMap_id :
    intervalDiagramTotalMap N (𝟙 D) = 𝟙 (intervalDiagramTotal D N) := by
  rw [intervalDiagramTotalMap, intervalDiagramRestrictionMap_id, Functor.whiskerRight_id']
  -- `intervalDiagramTotal D N` is by definition the composite
  -- `intervalDiagramRestriction D N ⋙ totalFunctor ⋙ extendFunctor`, whose identity this is.
  rfl

/-- The map of flag totals induced by a composite is the composite of the induced maps. -/
@[reassoc, simp]
theorem intervalDiagramTotalMap_comp
    {D'' : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)} (g : D' ⟶ D'') :
    intervalDiagramTotalMap N (f ≫ g) =
      intervalDiagramTotalMap N f ≫ intervalDiagramTotalMap N g := by
  rw [intervalDiagramTotalMap, intervalDiagramRestrictionMap_comp, Functor.whiskerRight_comp]
  -- The two sides differ only in writing the totals `intervalDiagramTotal D N`, … as the
  -- composites `intervalDiagramRestriction D N ⋙ totalFunctor ⋙ extendFunctor` they are by
  -- definition.
  rfl

@[simp]
theorem intervalDiagramTotalMap_zero :
    intervalDiagramTotalMap N (0 : D ⟶ D') = 0 := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [intervalDiagramTotalMap_app, intervalDiagramRestrictionMap_zero, NatTrans.app_zero,
    IntervalDiagram.totalMap_zero, NatTrans.app_zero]
  exact ((embeddingUpIntLE N).extendFunctor C).map_zero _ _

/-- The map of flag totals is an isomorphism on a compact set `K` when every component of `f` at
`K` is. -/
theorem isIso_intervalDiagramTotalMap_app (K : (Compacts X)ᵒᵖ)
    (hf : ∀ x, IsIso ((f.app x).app K)) : IsIso ((intervalDiagramTotalMap N f).app K) := by
  have (x : (NonemptyInterval S)ᵒᵖ) : IsIso (((intervalDiagramRestrictionMap N f).app K).app x) :=
    Functor.map_isIso ((embeddingUpIntLE N).restrictionFunctor C) ((f.app x).app K)
  have := NatIso.isIso_of_isIso_app ((intervalDiagramRestrictionMap N f).app K)
  exact Functor.map_isIso (IntervalDiagram.totalFunctor S C ⋙ (embeddingUpIntLE N).extendFunctor C)
    ((intervalDiagramRestrictionMap N f).app K)

end IntervalDiagramTotal

variable {X : TopCat.{w}} [T2Space X] {C : Type u} [Category.{v} C] [Abelian C]
  [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C] [WeaklyLocallyCompactSpace X]
  {S : Type w'} [PartialOrder S] [HasCoproducts.{w'} C]

variable (F : KPresheaf (IntervalDiagram S (ChainComplex C ℕ)) X)

omit [T2Space X] [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C]
  [WeaklyLocallyCompactSpace X] in
/-- The row `q` of the flipped flag bicomplexes of `F`, read in cochain degrees `M - •`, as the
cofan of the values `K ↦ F(K)[s₀, s_q]` over the flags `s₀ < ⋯ < s_q`. -/
private noncomputable def flagRowCofan (q : ℕ) (M : ℤ) :
    Cofan fun s : {s : Finset (LinearExtension S) // IsFlag s ∧ #s = q + 1} ↦
      F ⋙ (evaluation _ _).obj (op (flagInterval s.property.1)) ⋙
        (embeddingUpIntLE M).extendFunctor C :=
  Cofan.mk (F ⋙ flagComplexFunctor S (ChainComplex C ℕ) ⋙
      HomologicalComplex₂.flipFunctor C (down ℕ) (down ℕ) ⋙
        (HomologicalComplex.eval C (down ℕ) q).mapHomologicalComplex (down ℕ) ⋙
          (embeddingUpIntLE M).extendFunctor C)
    fun s ↦
      { app K := ((embeddingUpIntLE M).extendFunctor C).map
          ((F.obj K).flagComplexι s.property.1 s.property.2)
        -- the map of the row `q` of the flipped flag bicomplexes is the component `q` of the map of
        -- flag complexes, on which `flagComplexι_flagComplexMap_f` acts summand by summand
        naturality _ _ h :=
          (((embeddingUpIntLE M).extendFunctor C).map_comp _ _).symm.trans <|
            (congrArg ((embeddingUpIntLE M).extendFunctor C).map
              (flagComplexι_flagComplexMap_f (F.map h) s.property.1 s.property.2).symm).trans
                (((embeddingUpIntLE M).extendFunctor C).map_comp _ _) }

omit [T2Space X] [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C]
  [WeaklyLocallyCompactSpace X] in
/-- The row `q` of the flipped flag bicomplexes of `F` is the coproduct of the values of `F` over
the flags with `q + 1` vertices, at every compact set, so as a K-presheaf. -/
private noncomputable def isColimitFlagRowCofan (q : ℕ) (M : ℤ) :
    IsColimit (flagRowCofan F q M) :=
  evaluationJointlyReflectsColimits _ fun K ↦ (isColimitMapCoconeCofanMkEquiv _ _ _).symm <|
    isColimitMapCoconeCofanMkEquiv ((embeddingUpIntLE M).extendFunctor C) _ _ <|
      isColimitOfPreserves ((embeddingUpIntLE M).extendFunctor C)
        ((F.obj K).isColimitFlagComplexCofan q)

/-- **The total of an interval diagram of homotopy K-sheaves is a homotopy K-sheaf** (Pardon,
Lemma A.8.1). Let `S` be a finite partially ordered set and `F` a K-presheaf of interval diagrams
on `S` of chain complexes. If for every interval `I` of `S` and every integer `M` the values
`K ↦ F(K)[I]`, read in cochain degrees `M - •`, form a homotopy K-sheaf, then the flag totals
`K ↦ Tot F(K)`, read in cochain degrees `N - •`, form a homotopy K-sheaf. -/
theorem isHomotopyKSheaf_comp_intervalDiagramTotalFunctor_comp_extendFunctor [Finite S]
    (hF : ∀ (I : NonemptyInterval S) (M : ℤ), IsHomotopyKSheaf
      (F ⋙ (evaluation _ _).obj (op I) ⋙ (embeddingUpIntLE M).extendFunctor C))
    (N : ℤ) :
    IsHomotopyKSheaf
      (F ⋙ IntervalDiagram.totalFunctor S C ⋙ (embeddingUpIntLE N).extendFunctor C) := by
  have := Fintype.ofFinite (LinearExtension S)
  -- The rows of the flipped flag bicomplexes are its columns, which vanish from the cardinality
  -- of `S` on and are finite coproducts of the values of `F`.
  refine (isHomotopyKSheaf_comp_homologicalComplex₂TotalFunctor_comp_extendFunctor
    (F ⋙ flagComplexFunctor S (ChainComplex C ℕ) ⋙
      HomologicalComplex₂.flipFunctor C (down ℕ) (down ℕ))
    (Fintype.card (LinearExtension S)) N (fun K p q hq ↦ ?_) fun q _ ↦ ?_).of_iso
      (Functor.isoWhiskerLeft F (Functor.isoWhiskerRight (totalFunctorIsoFlip S C) _)).symm
  · exact (HomologicalComplex.eval _ _ p).map_isZero
      ((F.obj K).flagFunctor.isZero_orderedCechComplex_X hq)
  · exact isHomotopyKSheaf_of_isColimit_cofan (isColimitFlagRowCofan F q (N - q)) fun s ↦
      hF _ _

/-- **The total of an interval diagram of pure homotopy K-sheaves is pure exactly when its stalks
have no cohomology in negative degrees.** Let `S` be a finite partially ordered set and `F` a
K-presheaf of interval diagrams on `S` of chain complexes such that, for every interval `I` of `S`,
the values `K ↦ F(K)[I]`, read in cochain degrees `N - •`, form a pure homotopy K-sheaf. Then the
flag totals `K ↦ Tot F(K)`, read in cochain degrees `N - •`, form a pure homotopy K-sheaf if and
only if the cohomology of every stalk `Tot F({x})` vanishes in negative degrees.

The other conditions of purity hold for the total in any case. It is a homotopy K-sheaf by
Pardon's Lemma A.8.1. A flag with `p + 1` vertices lowers the cochain degree by `p`, so the stalk
cohomology of the total vanishes in positive degrees with that of the values, and the local lower
bounds of the finitely many values give one for the total, lowered by the length of the longest
flag (`TauCeti.IntervalDiagram.exactAt_extend_total`). -/
theorem isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_iff [Finite S] {N : ℤ}
    (hF : ∀ I : NonemptyInterval S,
      IsPure (F ⋙ (evaluation _ _).obj (op I) ⋙ (embeddingUpIntLE N).extendFunctor C)) :
    IsPure (F ⋙ IntervalDiagram.totalFunctor S C ⋙ (embeddingUpIntLE N).extendFunctor C) ↔
      ∀ (x : X) {i : ℤ}, i < 0 →
        ((F ⋙ IntervalDiagram.totalFunctor S C ⋙ (embeddingUpIntLE N).extendFunctor C).obj
          (op {x})).ExactAt i := by
  have := Fintype.ofFinite (LinearExtension S)
  have : Finite (NonemptyInterval S) := Finite.of_injective _ NonemptyInterval.toProd_injective
  refine ⟨fun h x _ hi ↦ h.exactAt_singleton x hi.ne,
    fun h ↦ ⟨?_, fun x i hi ↦ ?_, locallyBoundedBelow_iff.2 fun x ↦ ?_⟩⟩
  · exact isHomotopyKSheaf_comp_intervalDiagramTotalFunctor_comp_extendFunctor F
      (fun I M ↦ (isHomotopyKSheaf_comp_extendFunctor_embeddingUpIntLE_iff
        (F ⋙ (evaluation _ _).obj (op I)) M N).2 (hF I).toIsHomotopyKSheaf) N
  · -- In positive degrees `N - n`, every summand of the total is read in a degree `≤ N - n`.
    rcases hi.lt_or_gt with hi | hi
    · exact h x hi
    refine IntervalDiagram.exactAt_extend_total _ N i fun s hs ↦
      (hF (flagInterval hs)).exactAt_singleton x ?_
    have := hs.nonempty.card_pos
    omega
  · -- The local lower bounds of the values give one for the total, lowered by `#S - 1`.
    choose U hU M hM using fun I ↦ (hF I).locallyBoundedBelow.exists_mem_nhds x
    obtain ⟨M₀, hM₀⟩ := Finite.exists_ge M
    refine ⟨⋂ I, U I, Filter.iInter_mem.2 hU, M₀ + 1 - Nat.card (LinearExtension S), fun K hK i hi ↦
      IntervalDiagram.exactAt_extend_total _ N i fun s hs ↦
        hM _ K (hK.trans (Set.iInter_subset _ _)) _ ?_⟩
    have hs' : #s ≤ Nat.card (LinearExtension S) := by
      rw [← Nat.card_eq_finsetCard s]
      exact Finite.card_subtype_le _
    have := hM₀ (flagInterval hs)
    omega

/-- **The flag total of an interval diagram of homotopy K-sheaves concentrated in degrees `≤ N` is
a homotopy K-sheaf** (Pardon, Lemma A.8.1). Let `S` be a finite partially ordered set and `D` an
interval diagram on `S` of K-presheaves of cochain complexes whose values are homotopy K-sheaves
concentrated in the cochain degrees `≤ N`. Then the flag total of `D`, formed in the chain degrees
`N - •`, is a homotopy K-sheaf: restricting a value to these degrees and extending back is its
stupid truncation, which is an isomorphism. -/
theorem isHomotopyKSheaf_intervalDiagramTotal [Finite S]
    (D : IntervalDiagram S (KPresheaf (CochainComplex C ℤ) X)) (N : ℤ)
    (hD : ∀ I, (D.obj I).IsHomotopyKSheaf) (hN : ∀ I K, ((D.obj I).obj K).IsStrictlyLE N) :
    (intervalDiagramTotal D N).IsHomotopyKSheaf := by
  refine isHomotopyKSheaf_comp_intervalDiagramTotalFunctor_comp_extendFunctor
    (intervalDiagramRestriction D N) (fun I M ↦ ?_) N
  refine (isHomotopyKSheaf_comp_extendFunctor_embeddingUpIntLE_iff
    (intervalDiagramRestriction D N ⋙ (evaluation _ _).obj (op I)) M N).2 ?_
  let π := Functor.whiskerLeft (D.obj (op I)) ((embeddingUpIntLE N).πStupidTruncNatTrans C)
  have (K : (Compacts X)ᵒᵖ) : IsIso (π.app K) :=
    have := hN (op I) K
    -- the component of `π` at `K` is the stupid truncation map of `D[I](K)`
    inferInstanceAs (IsIso (((D.obj (op I)).obj K).πStupidTrunc (embeddingUpIntLE N)))
  have : IsIso π := NatIso.isIso_of_isIso_app π
  -- The values on `I` of the diagram in chain degrees are those of `D`, restricted
  -- (`flip_comp_evaluation`), and restricting and extending back is by definition the stupid
  -- truncation (`HomologicalComplex.stupidTrunc`).
  have h : D.obj (op I) ⋙ (embeddingUpIntLE N).stupidTruncFunctor C =
      (intervalDiagramRestriction D N ⋙ (evaluation _ _).obj (op I)) ⋙
        (embeddingUpIntLE N).extendFunctor C := by
    rw [intervalDiagramRestriction, flip_comp_evaluation]
    rfl
  exact (hD (op I)).of_iso ((Functor.rightUnitor _).symm ≪≫ asIso π ≪≫ eqToIso h)

end TopCat.KPresheaf
