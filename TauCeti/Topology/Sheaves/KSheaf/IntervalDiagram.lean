/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Embedding.ExtendHomology.ExactAt
public import TauCeti.Algebra.Homology.Embedding.MapExtend
public import TauCeti.Algebra.Homology.Embedding.Restriction.Shift
public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram.ExactAt
public import TauCeti.Topology.Sheaves.KSheaf.Pure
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

**Purity of the total.** If the values `K ↦ F(K)[s, t]`, read in cochain degrees `N - •`, are
pure homotopy K-sheaves (`TopCat.KPresheaf.IsPure`), then so is the total, read in the same
degrees, exactly when the cohomology of its stalks `Tot F({x})` vanishes in negative degrees
(`TopCat.KPresheaf.isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_iff`). The other
conditions of purity always pass to the total: since a flag lowers the cochain degree, the stalk
cohomology of the total vanishes in positive degrees with that of the values, and the local lower
bounds of the finitely many values give a local lower bound for the total, lowered by the length of
the longest flag (`TauCeti.IntervalDiagram.exactAt_total`). The vanishing in negative degrees is not
automatic: for the diagram on `{0 < 1}` whose three values are one pure homotopy K-sheaf `G`,
with zero arrows between distinct intervals, the stalk cohomology of the total in degree `-1` at
`x` is that of `G({x})` in degree `0`. In Pardon's pure gluing (Lemma A.8.2) it comes from the
shape of the open cover over which the diagram is glued.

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

omit [HasCoproducts.{w'} C] in
/-- Reading a K-presheaf of chain complexes in the cochain degrees `M - •` instead of `N - •` is
a shift, so it is a homotopy K-sheaf in one reading exactly when it is in the other. -/
theorem isHomotopyKSheaf_comp_extendFunctor_embeddingUpIntLE_iff
    (G : KPresheaf (ChainComplex C ℕ) X) (M N : ℤ) :
    IsHomotopyKSheaf (G ⋙ (embeddingUpIntLE M).extendFunctor C) ↔
      IsHomotopyKSheaf (G ⋙ (embeddingUpIntLE N).extendFunctor C) := by
  have key (M N : ℤ) (h : IsHomotopyKSheaf (G ⋙ (embeddingUpIntLE N).extendFunctor C)) :
      IsHomotopyKSheaf (G ⋙ (embeddingUpIntLE M).extendFunctor C) :=
    (h.comp_shiftFunctor (N - M)).of_iso (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G
      (CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift C (N - M) (by omega)).symm)
  exact ⟨key N M, key M N⟩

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
flag (`TauCeti.IntervalDiagram.exactAt_total`). -/
theorem isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_iff [Finite S] {N : ℤ}
    (hF : ∀ I : NonemptyInterval S,
      IsPure (F ⋙ (evaluation _ _).obj (op I) ⋙ (embeddingUpIntLE N).extendFunctor C)) :
    IsPure (F ⋙ IntervalDiagram.totalFunctor S C ⋙ (embeddingUpIntLE N).extendFunctor C) ↔
      ∀ (x : X) {i : ℤ}, i < 0 →
        ((F ⋙ IntervalDiagram.totalFunctor S C ⋙ (embeddingUpIntLE N).extendFunctor C).obj
          (op {x})).ExactAt i := by
  have := Fintype.ofFinite (LinearExtension S)
  have : Finite (NonemptyInterval S) := Finite.of_injective _ NonemptyInterval.toProd_injective
  refine ⟨fun h x _ hi ↦ h.exactAt_singleton x hi.ne, fun h ↦ ⟨?_, fun x i hi ↦ ?_, fun x ↦ ?_⟩⟩
  · exact isHomotopyKSheaf_comp_intervalDiagramTotalFunctor_comp_extendFunctor F
      (fun I M ↦ (isHomotopyKSheaf_comp_extendFunctor_embeddingUpIntLE_iff
        (F ⋙ (evaluation _ _).obj (op I)) M N).2 (hF I).toIsHomotopyKSheaf) N
  · -- In positive degrees `N - n`, every summand of the total is read in a degree `≤ N - n`.
    rcases hi.lt_or_gt with hi | hi
    · exact h x hi
    refine (HomologicalComplex.extend_exactAt_iff_forall _ _ i).2 fun n hn ↦
      IntervalDiagram.exactAt_total _ n fun s hs hsn ↦ ?_
    refine (HomologicalComplex.extend_exactAt_iff _ (embeddingUpIntLE N) rfl).1 <|
      (hF (flagInterval hs)).exactAt_singleton x ?_
    have := hs.nonempty.card_pos
    simp only [embeddingUpIntLE_f] at hn ⊢
    omega
  · -- The local lower bounds of the values give one for the total, lowered by `#S - 1`.
    choose U hU M hM using fun I ↦ (hF I).exists_mem_nhds_exactAt x
    obtain ⟨M₀, hM₀⟩ := Finite.exists_ge M
    refine ⟨⋂ I, U I, Filter.iInter_mem.2 hU, M₀ + 1 - Nat.card S, fun K hK i hi ↦ ?_⟩
    refine (HomologicalComplex.extend_exactAt_iff_forall _ _ i).2 fun n hn ↦
      IntervalDiagram.exactAt_total _ n fun s hs hsn ↦ ?_
    refine (HomologicalComplex.extend_exactAt_iff _ (embeddingUpIntLE N) rfl).1 <|
      hM _ K (hK.trans (Set.iInter_subset _ _)) _ ?_
    have hs' : #s ≤ Nat.card S := by
      rw [← Nat.card_eq_finsetCard s]
      exact Finite.card_subtype_le _
    have := hM₀ (flagInterval hs)
    simp only [embeddingUpIntLE_f] at hn ⊢
    omega

end TopCat.KPresheaf
