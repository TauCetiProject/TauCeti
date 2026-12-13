/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.SupClosed
public import TauCeti.Topology.Sheaves.KSheaf.IntervalDiagram

/-!
# Purity of a total glued along a family of subsets

Let `S` be a finite partially ordered set and `F` a K-presheaf on `X` of interval diagrams on `S`
of chain complexes, whose values `K ↦ F(K)[s, t]`, read in cochain degrees `N - •`, are pure
homotopy K-sheaves (`TopCat.KPresheaf.IsPure`). Its flag total `K ↦ Tot F(K)` is the finite
homotopy colimit that glues them. In Pardon's pure gluing (Lemma A.8.2) the values are attached
to a family of subsets `U s` of `X` indexed by `S`: away from `U s ∩ U t` the value `F[s, t]` has
no stalk cohomology, and over `U s ∩ U t` all values carry the same stalk cohomology, so the
arrows of the diagram are quasi-isomorphisms on stalks there. This file shows that the total is
then again pure, provided the family has the shape of Pardon's covers.

* `TopCat.KPresheaf.isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_of_isGreatest`:
  suppose that `U s ∩ U u ⊆ U t` for `s ≤ t ≤ u`, and that the indices `s` with `x ∈ U s` have a
  greatest element at every point `x` lying in some `U s`. If the stalk `F({x})[s, t]` is
  acyclic for `x ∉ U s ∩ U t`, and every arrow `F({x})[s, t] ⟶ F({x})[s, t']` shrinking an
  interval at its upper end is a quasi-isomorphism for `x ∈ U s ∩ U t`, then the total is pure.
* `TopCat.KPresheaf.isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_of_inter_subset_sup`:
  the same conclusion for Pardon's covers. If `S` has binary suprema and
  `U s ∩ U t ⊆ U (s ⊔ t)`, then the indices at each point of some `U s` have a greatest element.
  For the subsets of a finite index set ordered by inclusion these are the hypotheses of
  Lemma A.8.2; the `U s` need not cover `X`.

At a point `x` outside every `U s` all values of the stalk diagram `F({x})` are acyclic, and so is
the stalk of the total (`TauCeti.IntervalDiagram.exactAt_extend_total`). Otherwise the indices `s`
with `x ∈ U s` form an order-connected set `T` with a greatest element `m`, and the stalk diagram
`F({x})` is acyclic on the intervals not contained in `T`. By Pardon's Lemma A.7.3, relative to
`T` (`TauCeti.IntervalDiagram.quasiIso_vertexι`), the inclusion of the stalk `F({x})[m, m]` in the
stalk of the total is a quasi-isomorphism. So the stalk cohomology of the
total is that of `F[m, m]`, which vanishes outside degree `0`. This is the only condition of purity
that does not pass from the values to the total by itself
(`TopCat.KPresheaf.isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_iff`).

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. **20** (2016), 779–1034, Appendix A.5 (pure homotopy
  K-sheaves, Definition A.5.1), Appendix A.7 (Lemma A.7.3) and Appendix A.8 (Lemma A.8.2).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace ComplexShape TauCeti

universe w w' v u

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} [T2Space X] {C : Type u} [Category.{v} C] [Abelian C]
  [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C] [WeaklyLocallyCompactSpace X]
  {S : Type w'} [Finite S] [HasCoproducts.{w'} C]

section PartialOrder

variable [PartialOrder S] (F : KPresheaf (IntervalDiagram S (ChainComplex C ℕ)) X) {N : ℤ}

/-- **The total of pure homotopy K-sheaves supported along an order-connected family is pure.**
Let `S` be a finite partially ordered set and `F` a K-presheaf of interval diagrams on `S` of chain
complexes whose values `K ↦ F(K)[I]`, read in cochain degrees `N - •`, are pure homotopy
K-sheaves. Let `U : S → Set X` satisfy `U s ∩ U u ⊆ U t` for `s ≤ t ≤ u`, and suppose that at
every point `x` lying in some `U s` the indices `s` with `x ∈ U s` have a greatest element. If
the stalk `F({x})[s, t]` is acyclic whenever `x ∉ U s ∩ U t`, and every arrow
`F({x})[s, t] ⟶ F({x})[s, t']` shrinking an interval at its upper end is a quasi-isomorphism
whenever `x ∈ U s ∩ U t`, then the flag totals `K ↦ Tot F(K)`, read in cochain degrees `N - •`,
form a pure homotopy K-sheaf. -/
theorem isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_of_isGreatest
    (hF : ∀ I : NonemptyInterval S,
      IsPure (F ⋙ (evaluation _ _).obj (op I) ⋙ (embeddingUpIntLE N).extendFunctor C))
    (U : S → Set X) (hU : ∀ ⦃s t u : S⦄, s ≤ t → t ≤ u → U s ∩ U u ⊆ U t)
    (hm : ∀ x : X, {s | x ∈ U s}.Nonempty → ∃ m, IsGreatest {s | x ∈ U s} m)
    (hA₀ : ∀ (x : X) (I : NonemptyInterval S), x ∉ U I.fst ∩ U I.snd →
      ((F.obj (op {x})).obj (op I)).Acyclic)
    (hA : ∀ (x : X) ⦃I J : NonemptyInterval S⦄ (h : I ≤ J), I.fst = J.fst →
      x ∈ U J.fst ∩ U J.snd → QuasiIso ((F.obj (op {x})).map (homOfLE h).op)) :
    IsPure (F ⋙ IntervalDiagram.totalFunctor S C ⋙ (embeddingUpIntLE N).extendFunctor C) := by
  refine (isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_iff F hF).2 fun x i hi ↦ ?_
  by_cases hx : {s | x ∈ U s}.Nonempty
  swap
  · -- No `U s` contains `x`, so every value of the stalk diagram at `x` is acyclic, and so is the
    -- stalk of the total.
    exact IntervalDiagram.exactAt_extend_total _ N i fun _ _ ↦
      (HomologicalComplex.extend_exactAt_iff_forall _ _ _).2 fun n _ ↦
        hA₀ x _ (fun h ↦ hx ⟨_, h.1⟩) n
  obtain ⟨m, hm⟩ := hm x hx
  -- The stalk diagram at `x` is acyclic off the order-connected set of indices `s` with
  -- `x ∈ U s`, so the value at its greatest element `m` computes the stalk of the total.
  have hT : Set.OrdConnected {s | x ∈ U s} := ⟨fun _ hs _ hu _ ht ↦ hU ht.1 ht.2 ⟨hs, hu⟩⟩
  have := (F.obj (op {x})).quasiIso_vertexι hT hm (fun I hI ↦ hA₀ x I hI)
    fun _ _ h h' hs ht ↦ hA x h h' ⟨hs, ht⟩
  exact (exactAt_iff_of_quasiIsoAt (HomologicalComplex.extendMap
    ((F.obj (op {x})).vertexι m) (embeddingUpIntLE N)) i).1
      ((hF (NonemptyInterval.pure m)).exactAt_singleton x hi.ne)

end PartialOrder

section SemilatticeSup

variable [SemilatticeSup S] (F : KPresheaf (IntervalDiagram S (ChainComplex C ℕ)) X) {N : ℤ}

/-- **The total of pure homotopy K-sheaves glued along a sup-closed family is pure** (the purity
in Pardon's Lemma A.8.2). Let `S` be a finite join-semilattice, such as the subsets of a finite
index set, and `F` a K-presheaf of interval diagrams on `S` of chain complexes whose values
`K ↦ F(K)[I]`, read in cochain degrees `N - •`, are pure homotopy K-sheaves. Let
`U : S → Set X` satisfy `U s ∩ U u ⊆ U t` for `s ≤ t ≤ u` and `U s ∩ U t ⊆ U (s ⊔ t)`; the `U s`
need not cover `X`. If the stalk `F({x})[s, t]` is acyclic whenever `x ∉ U s ∩ U t`, and every arrow
`F({x})[s, t] ⟶ F({x})[s, t']` shrinking an interval at its upper end is a quasi-isomorphism
whenever `x ∈ U s ∩ U t`, then the flag totals `K ↦ Tot F(K)`, read in cochain degrees `N - •`,
form a pure homotopy K-sheaf. -/
theorem isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_of_inter_subset_sup
    (hF : ∀ I : NonemptyInterval S,
      IsPure (F ⋙ (evaluation _ _).obj (op I) ⋙ (embeddingUpIntLE N).extendFunctor C))
    (U : S → Set X) (hU : ∀ ⦃s t u : S⦄, s ≤ t → t ≤ u → U s ∩ U u ⊆ U t)
    (hsup : ∀ s t : S, U s ∩ U t ⊆ U (s ⊔ t))
    (hA₀ : ∀ (x : X) (I : NonemptyInterval S), x ∉ U I.fst ∩ U I.snd →
      ((F.obj (op {x})).obj (op I)).Acyclic)
    (hA : ∀ (x : X) ⦃I J : NonemptyInterval S⦄ (h : I ≤ J), I.fst = J.fst →
      x ∈ U J.fst ∩ U J.snd → QuasiIso ((F.obj (op {x})).map (homOfLE h).op)) :
    IsPure (F ⋙ IntervalDiagram.totalFunctor S C ⋙ (embeddingUpIntLE N).extendFunctor C) := by
  refine isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_of_isGreatest F hF U hU
    (fun x ⟨s₀, hs₀⟩ ↦ ?_) hA₀ hA
  -- The indices `s` with `x ∈ U s` form a finite nonempty set closed under `⊔`, so their
  -- supremum is its greatest element.
  classical
  have := Fintype.ofFinite S
  let t := Finset.univ.filter fun s ↦ x ∈ U s
  have ht : t.Nonempty := ⟨s₀, by simpa [t] using hs₀⟩
  refine ⟨t.sup' ht id, ?_, fun s hs ↦ Finset.le_sup' id (by simpa [t] using hs)⟩
  exact SupClosed.finsetSup'_mem (fun s hs u hu ↦ hsup s u ⟨hs, hu⟩) ht fun s hs ↦ by
    simpa [t] using hs

end SemilatticeSup

end TopCat.KPresheaf
