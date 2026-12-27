/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.KSheaf.IntervalDiagram
public import TauCeti.Topology.Sheaves.KSheaf.LocalHom
public import TauCeti.Topology.Sheaves.KSheaf.QuasiIso
import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram.Edge
import TauCeti.Order.SupClosed
import TauCeti.Topology.Sets.Compacts

/-!
# Pure gluing: the total glued along a family of subsets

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

The data of Pardon's Lemma A.8.2, isomorphisms of `H^0 F[s, t]` with the extension by zero of a
K-sheaf `G` from `U s ∩ U t` compatible with the arrows, enter as morphisms `e I : H^0 F[I] ⟶ G`
compatible with the arrows of the diagram and invertible on the compact subsets of
`U I.fst ∩ U I.snd`, together with the acyclicity of the stalks `F({x})[s, t]` for
`x ∉ U s ∩ U t`; the stalk conditions of the purity criterion follow. For complexes of modules,
the degree-zero cohomology of the total is then identified with `G`
(`TopCat.KPresheaf.pureGluingIso`). For this every point should have some `U s` as a
neighbourhood, as for an open cover.

* `TopCat.KPresheaf.isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_of_isIso_app`:
  the total is pure. This holds for complexes in any abelian category satisfying `AB5`.
* `TopCat.KPresheaf.pureGluingIso`: the isomorphism `G ≅ H^0(Tot F)`.
* `TopCat.KPresheaf.e_app_comp_pureGluingIso_hom_app`: on a compact subset of `U s`, after
  `e [s, s]`, it is the map induced by the inclusion of `F[s, s]` in the total. Equivalently
  (`TopCat.KPresheaf.homologyMap_comp_pureGluingIso_inv_app`), its inverse after that map is
  `e [s, s]`.
* `TopCat.KPresheaf.eq_pureGluingIso_hom`: it is the only morphism with this property.

On a compact subset `K` of `U s` the comparison is `e [s, s]` inverted followed by the inclusion of
`F[s, s]` in the total, an isomorphism on `H^0` because the inclusion is a quasi-isomorphism at the
points of `U s` (`TopCat.KPresheaf.quasiIso_app_of_isPure`). On `K ⊆ U s ∩ U u` with
`s ≤ u` the comparisons through `s` and `u` agree, since the edge of the flag `s < u` in the total
is a homotopy between the two vertex inclusions (`TauCeti.IntervalDiagram.edgeHomotopy`); through
`s ⊔ t` this extends to any two indices. Morphisms into the K-sheaf `H^0(Tot F)` are determined by,
and glue from, compatible data on the compact sets that are small for the cover
(`TopCat.KPresheaf.IsKSheaf.glueHom`).

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. **20** (2016), 779–1034, Appendix A.5 (pure homotopy
  K-sheaves, Definition A.5.1), Appendix A.7 (Lemma A.7.3) and Appendix A.8 (Lemma A.8.2).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace ComplexShape TauCeti

universe w w' v u

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} [T2Space X] [WeaklyLocallyCompactSpace X]

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasFilteredColimitsOfSize.{w, w} C]
  [AB5OfSize.{w, w} C] {S : Type w'} [Finite S] [HasCoproducts.{w'} C]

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
    IsPure (F ⋙ IntervalDiagram.totalFunctor S C ⋙ (embeddingUpIntLE N).extendFunctor C) :=
  isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_of_isGreatest F hF U hU
    (fun _ hx ↦ SupClosed.exists_isGreatest (fun s hs u hu ↦ hsup s u ⟨hs, hu⟩) (Set.toFinite _)
      hx) hA₀ hA

variable
  (hF : ∀ I : NonemptyInterval S,
    IsPure (F ⋙ (evaluation _ _).obj (op I) ⋙ (embeddingUpIntLE N).extendFunctor C))
  (U : S → Set X) (hU : ∀ ⦃s t u : S⦄, s ≤ t → t ≤ u → U s ∩ U u ⊆ U t)
  (hsup : ∀ s t : S, U s ∩ U t ⊆ U (s ⊔ t))
  (hA₀ : ∀ (x : X) (I : NonemptyInterval S), x ∉ U I.fst ∩ U I.snd →
    ((F.obj (op {x})).obj (op I)).Acyclic)
  {G : KPresheaf C X}
  (e : ∀ I : NonemptyInterval S, (F ⋙ (evaluation _ _).obj (op I) ⋙
    (embeddingUpIntLE N).extendFunctor C) ⋙ HomologicalComplex.homologyFunctor C _ 0 ⟶ G)
  (he : ∀ ⦃I J : NonemptyInterval S⦄ (h : I ≤ J) (x : X),
    HomologicalComplex.homologyMap (HomologicalComplex.extendMap
      ((F.obj (op {x})).map (homOfLE h).op) (embeddingUpIntLE N)) 0 ≫ (e I).app (op {x}) =
        (e J).app (op {x}))
  (he_iso : ∀ I : NonemptyInterval S, ∀ x ∈ U I.fst ∩ U I.snd, IsIso ((e I).app (op {x})))

omit [WeaklyLocallyCompactSpace X] [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C]
  [Finite S] [HasCoproducts.{w'} C] in
include hF hU he he_iso in
/-- At a point of `U J.fst ∩ U J.snd`, the arrows of the stalk diagram out of `F[J]` are
quasi-isomorphisms: they are isomorphisms on the cohomology in degree `0`, through the
identifications `e`, and the stalks have no other cohomology. -/
private lemma quasiIso_map_singleton {I J : NonemptyInterval S} (h : I ≤ J) {x : X}
    (hx : x ∈ U J.fst ∩ U J.snd) : QuasiIso ((F.obj (op {x})).map (homOfLE h).op) := by
  have hIJ := NonemptyInterval.le_def.1 h
  have hxI : x ∈ U I.fst ∩ U I.snd :=
    ⟨hU hIJ.1 (I.fst_le_snd.trans hIJ.2) hx, hU (hIJ.1.trans I.fst_le_snd) hIJ.2 hx⟩
  rw [← HomologicalComplex.quasiIso_extendMap_iff _ (embeddingUpIntLE N), quasiIso_iff]
  intro i
  by_cases hi : i = 0
  · subst hi
    have := he_iso I x hxI
    have : IsIso (HomologicalComplex.homologyMap (HomologicalComplex.extendMap
        ((F.obj (op {x})).map (homOfLE h).op) (embeddingUpIntLE N)) 0 ≫ (e I).app (op {x})) := by
      rw [he h x]
      exact he_iso J x hx
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact IsIso.of_isIso_comp_right _ ((e I).app (op {x}))
  · exact (quasiIsoAt_iff_exactAt _ _ ((hF J).exactAt_singleton x hi)).2
      ((hF I).exactAt_singleton x hi)

omit [WeaklyLocallyCompactSpace X] [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C] in
include hF hU hsup hA₀ he he_iso in
/-- At a point `x` of `U s`, the inclusion of the stalk `F({x})[s, s]` in the stalk of the total
is a quasi-isomorphism. For the greatest index `m` with `x ∈ U m` this is Pardon's Lemma A.7.3
relative to the indices `t` with `x ∈ U t`; for `s ≤ m` the edge homotopy of `[s, m]` compares
the two vertices through quasi-isomorphisms. -/
private lemma quasiIso_vertexι_singleton {s : S} {x : X} (hx : x ∈ U s) :
    QuasiIso ((F.obj (op {x})).vertexι s) := by
  obtain ⟨m, hm⟩ := SupClosed.exists_isGreatest (s := {t | x ∈ U t})
    (fun s hs u hu ↦ hsup s u ⟨hs, hu⟩) (Set.toFinite _) ⟨s, hx⟩
  have hT : Set.OrdConnected {t | x ∈ U t} := ⟨fun _ ht _ hu _ hv ↦ hU hv.1 hv.2 ⟨ht, hu⟩⟩
  have hvm : QuasiIso ((F.obj (op {x})).vertexι m) :=
    (F.obj (op {x})).quasiIso_vertexι hT hm (fun I hI ↦ hA₀ x I hI)
      fun _ _ h _ hs ht ↦ quasiIso_map_singleton F hF U hU e he he_iso h ⟨hs, ht⟩
  -- compare the vertices `s ≤ m` along the edge homotopy of the interval `[s, m]`
  let I : NonemptyInterval S := ⟨(s, m), hm.2 hx⟩
  have hI : x ∈ U I.fst ∩ U I.snd := ⟨hx, hm.1⟩
  have := quasiIso_map_singleton F hF U hU e he he_iso I.pure_fst_le hI
  have := quasiIso_map_singleton F hF U hU e he he_iso I.pure_snd_le hI
  have hvm' : QuasiIso ((F.obj (op {x})).vertexι I.snd) := hvm
  have H := (F.obj (op {x})).edgeHomotopy I
  have : QuasiIso ((F.obj (op {x})).map (homOfLE I.pure_fst_le).op ≫
      (F.obj (op {x})).vertexι I.fst) := by
    refine (quasiIso_iff _).2 fun i ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).2 ?_
    rw [← H.homologyMap_eq i]
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).1 inferInstance
  exact quasiIso_of_comp_left ((F.obj (op {x})).map (homOfLE I.pure_fst_le).op)
    ((F.obj (op {x})).vertexι I.fst)

include hF hU hsup hA₀ he he_iso in
/-- **The total of a pure gluing is pure** (the purity in Pardon's Lemma A.8.2, from the data of
the pure gluing). Let `S` be a finite join-semilattice and `F` a K-presheaf of interval diagrams on
`S` of chain complexes in an abelian category, whose values `K ↦ F(K)[I]`, read in cochain degrees
`N - •`, are pure homotopy K-sheaves. Let `U : S → Set X` satisfy `U s ∩ U u ⊆ U t` for
`s ≤ t ≤ u` and `U s ∩ U t ⊆ U (s ⊔ t)`, and let the stalk `F({x})[s, t]` be acyclic whenever
`x ∉ U s ∩ U t`.
Given morphisms `e I : H^0 F[I] ⟶ G` to a K-presheaf `G`, compatible with the arrows of the
diagram and invertible at the points of `U I.fst ∩ U I.snd`, both on stalks, the flag totals
`K ↦ Tot F(K)`, read in cochain degrees `N - •`, form a pure homotopy K-sheaf. The stalk
quasi-isomorphism hypothesis of
`TopCat.KPresheaf.isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_of_inter_subset_sup`
follows from `e`. -/
theorem isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_of_isIso_app :
    IsPure (F ⋙ IntervalDiagram.totalFunctor S _ ⋙ (embeddingUpIntLE N).extendFunctor _) :=
  isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_of_inter_subset_sup F hF U hU hsup
    hA₀ fun _ _ _ h _ hx ↦ quasiIso_map_singleton F hF U hU e he he_iso h hx

end SemilatticeSup

end Abelian

section Module

/-! ### The degree-zero cohomology of a pure gluing -/

variable {R : Type w} [Ring R] {S : Type w'} [SemilatticeSup S] [Finite S]
  [HasCoproducts.{w'} (ModuleCat.{w} R)]
  (F : KPresheaf (IntervalDiagram S (ChainComplex (ModuleCat.{w} R) ℕ)) X)

omit [T2Space X] [WeaklyLocallyCompactSpace X] [Finite S] in
/-- The inclusion of the value on the one-point interval `[s, s]` in the flag total, read in
cochain degrees `N - •`, as a morphism of K-presheaves of cochain complexes. -/
private noncomputable def vertexExt (N : ℤ) (s : S) :
    F ⋙ (evaluation _ _).obj (op (NonemptyInterval.pure s)) ⋙
        (embeddingUpIntLE N).extendFunctor (ModuleCat.{w} R) ⟶
      F ⋙ IntervalDiagram.totalFunctor S (ModuleCat.{w} R) ⋙
        (embeddingUpIntLE N).extendFunctor (ModuleCat.{w} R) :=
  Functor.whiskerRight (Functor.whiskerLeft F (IntervalDiagram.vertexNatTrans S _ s))
    ((embeddingUpIntLE N).extendFunctor (ModuleCat.{w} R))

omit [T2Space X] [WeaklyLocallyCompactSpace X] [Finite S] in
private lemma vertexExt_app (N : ℤ) (s : S) (K : Compacts X) :
    (vertexExt F N s).app (op K) =
      HomologicalComplex.extendMap ((F.obj (op K)).vertexι s) (embeddingUpIntLE N) :=
  (rfl)

variable {N : ℤ}
  (hF : ∀ I : NonemptyInterval S,
    IsPure (F ⋙ (evaluation _ _).obj (op I) ⋙ (embeddingUpIntLE N).extendFunctor _))
  (U : S → Set X) (hcov : ∀ x : X, ∃ s, U s ∈ nhds x)
  (hU : ∀ ⦃s t u : S⦄, s ≤ t → t ≤ u → U s ∩ U u ⊆ U t)
  (hsup : ∀ s t : S, U s ∩ U t ⊆ U (s ⊔ t))
  (hA₀ : ∀ (x : X) (I : NonemptyInterval S), x ∉ U I.fst ∩ U I.snd →
    ((F.obj (op {x})).obj (op I)).Acyclic)
  {G : KPresheaf (ModuleCat.{w} R) X} (hG : G.IsKSheaf)
  (e : ∀ I : NonemptyInterval S, (F ⋙ (evaluation _ _).obj (op I) ⋙
    (embeddingUpIntLE N).extendFunctor _) ⋙ HomologicalComplex.homologyFunctor _ _ 0 ⟶ G)
  (he : ∀ ⦃I J : NonemptyInterval S⦄ (h : I ≤ J) (K : Compacts X),
    HomologicalComplex.homologyMap (HomologicalComplex.extendMap ((F.obj (op K)).map (homOfLE h).op)
      (embeddingUpIntLE N)) 0 ≫ (e I).app (op K) = (e J).app (op K))
  (he_iso : ∀ (I : NonemptyInterval S) (K : Compacts X), (K : Set X) ⊆ U I.fst ∩ U I.snd →
    IsIso ((e I).app (op K)))

include hF hU hsup hA₀ he he_iso in
/-- The flag totals form a pure homotopy K-sheaf: the data `e` on all compact sets restrict to the
stalk data of
`TopCat.KPresheaf.isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_of_isIso_app`. -/
private lemma isPure_total :
    IsPure (F ⋙ IntervalDiagram.totalFunctor S _ ⋙ (embeddingUpIntLE N).extendFunctor _) :=
  isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_of_isIso_app F hF U hU hsup hA₀ e
    (fun _ _ h x ↦ he h {x}) fun I x hx ↦ he_iso I {x} (by simpa using hx)

include hF hU hsup hA₀ he he_iso in
/-- On a compact subset of `U s`, the inclusion of `F[s, s]` in the total is an isomorphism on
the cohomology in degree `0`. -/
private lemma isIso_homologyMap_vertexExt {s : S} {K : Compacts X} (hK : (K : Set X) ⊆ U s) :
    IsIso (HomologicalComplex.homologyMap ((vertexExt F N s).app (op K)) 0) := by
  have := quasiIso_app_of_isPure (vertexExt F N s) (hF _)
    (isPure_total F hF U hU hsup hA₀ e he he_iso) K (fun x hx ↦ ?_)
  · exact (quasiIsoAt_iff_isIso_homologyMap _ _).1 inferInstance
  · have := quasiIso_vertexι_singleton F hF U hU hsup hA₀ e (fun _ _ h x ↦ he h {x})
      (fun I x hx ↦ he_iso I {x} (by simpa using hx)) (hK hx)
    rw [vertexExt_app]
    have : QuasiIso (HomologicalComplex.extendMap ((F.obj (op {x})).vertexι s)
      (embeddingUpIntLE N)) := inferInstance
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).1 ((quasiIso_iff _).1 this 0)

omit [T2Space X] [WeaklyLocallyCompactSpace X] [Finite S] in
include he_iso in
/-- On a compact subset `K` of `U s`, the identification `e` of `H^0 F[s, s]` with `G` is an
isomorphism; its inverse followed by the inclusion of `F[s, s]` in the total compares `G` with the
cohomology of the total on `K`. -/
private noncomputable def localMap {s : S} {K : Compacts X} (hK : (K : Set X) ⊆ U s) :
    G.obj (op K) ⟶ ((F ⋙ IntervalDiagram.totalFunctor S _ ⋙ (embeddingUpIntLE N).extendFunctor _) ⋙
      HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0).obj (op K) :=
  haveI := he_iso (.pure s) K (Set.subset_inter hK hK)
  inv ((e (.pure s)).app (op K)) ≫
    (Functor.whiskerRight (vertexExt F N s) (HomologicalComplex.homologyFunctor _ _ 0)).app (op K)

omit [T2Space X] [WeaklyLocallyCompactSpace X] [Finite S] in
private lemma e_app_comp_localMap {s : S} {K : Compacts X} (hK : (K : Set X) ⊆ U s) :
    (e (.pure s)).app (op K) ≫ localMap F U e he_iso hK =
      HomologicalComplex.homologyMap
        (HomologicalComplex.extendMap ((F.obj (op K)).vertexι s) (embeddingUpIntLE N)) 0 := by
  rw [localMap, IsIso.hom_inv_id_assoc, Functor.whiskerRight_app,
    HomologicalComplex.homologyFunctor_map, vertexExt_app]
  -- the two sides now differ only in how their source and target objects are written: as values
  -- of composites of functors at `K` on the left (`Functor.comp_obj`), unfolded on the right
  rfl

omit [T2Space X] [WeaklyLocallyCompactSpace X] [Finite S] in
/-- On a compact subset `K` of `U s`, the comparison is `e [s, s]` inverted, followed by the map
induced on `H^0` by the inclusion of `F(K)[s, s]` in the total. -/
private lemma localMap_eq_inv_comp {s : S} {K : Compacts X} (hK : (K : Set X) ⊆ U s)
    [IsIso ((e (.pure s)).app (op K))] :
    localMap F U e he_iso hK = inv ((e (.pure s)).app (op K)) ≫ HomologicalComplex.homologyMap
      (HomologicalComplex.extendMap ((F.obj (op K)).vertexι s) (embeddingUpIntLE N)) 0 :=
  (IsIso.eq_inv_comp _).2 (e_app_comp_localMap F U e he_iso hK)

omit [T2Space X] [WeaklyLocallyCompactSpace X] [Finite S] in
include he in
/-- For `s ≤ u` and a compact `K ⊆ U s ∩ U u`, the comparisons through `s` and through `u` agree:
the edge homotopy of `[s, u]` identifies them on the cohomology of `F[s, u]`, which `e` identifies
with `G` on `K`. -/
private lemma localMap_eq_of_le {s u : S} (hsu : s ≤ u) {K : Compacts X} (hs : (K : Set X) ⊆ U s)
    (hu : (K : Set X) ⊆ U u) : localMap F U e he_iso hs = localMap F U e he_iso hu := by
  let I : NonemptyInterval S := ⟨(s, u), hsu⟩
  have := he_iso I K (Set.subset_inter hs hu)
  have := he_iso (.pure s) K (Set.subset_inter hs hs)
  have := he_iso (.pure u) K (Set.subset_inter hu hu)
  -- `inv (e [s, s]) = inv (e [s, u]) ≫ H^0(arrow)`, and likewise for `u`
  have ha : inv ((e (.pure s)).app (op K)) = inv ((e I).app (op K)) ≫
      HomologicalComplex.homologyMap (HomologicalComplex.extendMap
        ((F.obj (op K)).map (homOfLE I.pure_fst_le).op) (embeddingUpIntLE N)) 0 :=
    IsIso.inv_eq_of_inv_hom_id (by rw [Category.assoc, he, IsIso.inv_hom_id])
  have hb : inv ((e (.pure u)).app (op K)) = inv ((e I).app (op K)) ≫
      HomologicalComplex.homologyMap (HomologicalComplex.extendMap
        ((F.obj (op K)).map (homOfLE I.pure_snd_le).op) (embeddingUpIntLE N)) 0 :=
    IsIso.inv_eq_of_inv_hom_id (by rw [Category.assoc, he, IsIso.inv_hom_id])
  have hH :=
    (((F.obj (op K)).edgeHomotopy I).extend (embeddingUpIntLE N)).homologyMap_eq 0
  rw [HomologicalComplex.extendMap_comp, HomologicalComplex.extendMap_comp,
    HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hH
  rw [localMap_eq_inv_comp, localMap_eq_inv_comp, ha, hb, Category.assoc, Category.assoc]
  -- `I.fst` and `I.snd` are `s` and `u` by definition of `I`
  exact congrArg (inv ((e I).app (op K)) ≫ ·) hH.symm

omit [T2Space X] [WeaklyLocallyCompactSpace X] [Finite S] in
include he hsup in
/-- For a compact `K ⊆ U s ∩ U t`, the comparisons through `s` and through `t` agree: both agree
with the one through `s ⊔ t`. -/
private lemma localMap_eq {s t : S} {K : Compacts X} (hs : (K : Set X) ⊆ U s)
    (ht : (K : Set X) ⊆ U t) : localMap F U e he_iso hs = localMap F U e he_iso ht :=
  (localMap_eq_of_le F U e he he_iso le_sup_left hs (fun _ hx ↦ hsup s t ⟨hs hx, ht hx⟩)).trans
    (localMap_eq_of_le F U e he he_iso le_sup_right ht (fun _ hx ↦ hsup s t ⟨hs hx, ht hx⟩)).symm

omit [T2Space X] [WeaklyLocallyCompactSpace X] [Finite S] in
include he hsup in
/-- The comparisons on the compact sets inside some `U s` are natural for inclusions. -/
private lemma localMap_naturality {K L : Compacts X} (hLK : L ≤ K) {s : S}
    (hK : (K : Set X) ⊆ U s) {t : S} (hL : (L : Set X) ⊆ U t) :
    G.map (opHomOfLE hLK) ≫ localMap F U e he_iso hL =
      localMap F U e he_iso hK ≫ ((F ⋙ IntervalDiagram.totalFunctor S _ ⋙
        (embeddingUpIntLE N).extendFunctor _) ⋙ HomologicalComplex.homologyFunctor _ _ 0).map
          (opHomOfLE hLK) := by
  rw [localMap_eq F U hsup e he he_iso hL ((SetLike.coe_subset_coe.2 hLK).trans hK)]
  have := he_iso (.pure s) K (Set.subset_inter hK hK)
  have := he_iso (.pure s) L (Set.subset_inter (by exact (SetLike.coe_subset_coe.2 hLK).trans hK)
    (by exact (SetLike.coe_subset_coe.2 hLK).trans hK))
  simp only [localMap, Category.assoc, ← NatTrans.naturality, IsIso.eq_inv_comp]
  rw [← NatTrans.naturality_assoc, IsIso.hom_inv_id_assoc]

/-- The morphism `G ⟶ H^0(Tot F)` glued from the comparisons on the compact subsets of the
`U s`. -/
private noncomputable def pureGluingHom :
    G ⟶ (F ⋙ IntervalDiagram.totalFunctor S _ ⋙ (embeddingUpIntLE N).extendFunctor _) ⋙
      HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0 :=
  (isPure_total F hF U hU hsup hA₀ e he he_iso).isKSheaf_homology_zero.glueHom
    (fun x ↦ Compacts.exists_mem_nhds_forall_exists_subset (hcov x))
    (fun _ _ hLK ⟨s, hs⟩ ↦ ⟨s, (SetLike.coe_subset_coe.2 hLK).trans hs⟩)
    (fun _ hK ↦ localMap F U e he_iso hK.choose_spec)
    fun _ _ hLK _ ↦ localMap_naturality F U hsup e he he_iso hLK _ _

private lemma pureGluingHom_app {s : S} {K : Compacts X} (hK : (K : Set X) ⊆ U s) :
    (pureGluingHom F hF U hcov hU hsup hA₀ e he he_iso).app (op K) =
      localMap F U e he_iso hK := by
  rw [pureGluingHom, IsKSheaf.glueHom_app _ _ _ _ _ ⟨s, hK⟩]
  exact localMap_eq F U hsup e he he_iso _ _

include hG in
private lemma isIso_pureGluingHom : IsIso (pureGluingHom F hF U hcov hU hsup hA₀ e he he_iso) :=
  IsKSheaf.isIso_glueHom _ _ _ _ _ hG fun K hK ↦ by
    have := he_iso (.pure hK.choose) K (Set.subset_inter hK.choose_spec hK.choose_spec)
    have := isIso_homologyMap_vertexExt F hF U hU hsup hA₀ e he he_iso hK.choose_spec
    simp only [localMap, Functor.whiskerRight_app, HomologicalComplex.homologyFunctor_map]
    infer_instance

/-- **Pure gluing** (Pardon, Lemma A.8.2). Let `S` be a finite join-semilattice, such as the
subsets of a finite index set, and `F` a K-presheaf on `X` of interval diagrams on `S` of chain
complexes of `R`-modules, whose values `K ↦ F(K)[I]`, read in cochain degrees `N - •`, are pure
homotopy K-sheaves. Let `U : S → Set X` be a family of subsets such that every point has some
`U s` as a neighbourhood (for instance an open cover), with `U s ∩ U u ⊆ U t` for `s ≤ t ≤ u`
and `U s ∩ U t ⊆ U (s ⊔ t)`, such that the stalk `F({x})[s, t]` is acyclic whenever
`x ∉ U s ∩ U t`. Let `G` be a K-sheaf of `R`-modules with identifications
`e I : H^0 F[I] ⟶ G`, compatible with the arrows of the diagram, that are isomorphisms on the
compact subsets of `U I.fst ∩ U I.snd`: this is what an isomorphism of `H^0 F[s, t]` with the
extension by zero of `G` from `U s ∩ U t` provides. Then the total `K ↦ Tot F(K)` is pure
(`TopCat.KPresheaf.isPure_comp_intervalDiagramTotalFunctor_comp_extendFunctor_of_isIso_app`) and
its cohomology in degree `0` is isomorphic to `G`. The isomorphism is the unique morphism
`G ⟶ H^0(Tot F)` which on the compact subsets of each `U s` is `e [s, s]` inverted, followed by the
inclusion of `F[s, s]` in the total (`TopCat.KPresheaf.e_app_comp_pureGluingIso_hom_app`,
`TopCat.KPresheaf.homologyMap_comp_pureGluingIso_inv_app`,
`TopCat.KPresheaf.eq_pureGluingIso_hom`). -/
noncomputable def pureGluingIso :
    G ≅ (F ⋙ IntervalDiagram.totalFunctor S _ ⋙ (embeddingUpIntLE N).extendFunctor _) ⋙
      HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0 :=
  haveI := isIso_pureGluingHom F hF U hcov hU hsup hA₀ hG e he he_iso
  asIso (pureGluingHom F hF U hcov hU hsup hA₀ e he he_iso)

/-- On a compact subset `K` of `U s`, the pure gluing isomorphism `G ≅ H^0(Tot F)` composed with
the identification `e [s, s] : H^0 F[s, s] ⟶ G` is the map induced on the cohomology in degree `0`
by the inclusion of `F(K)[s, s]` in the total. -/
@[reassoc]
theorem e_app_comp_pureGluingIso_hom_app {s : S} {K : Compacts X} (hK : (K : Set X) ⊆ U s) :
    (e (.pure s)).app (op K) ≫
        (pureGluingIso F hF U hcov hU hsup hA₀ hG e he he_iso).hom.app (op K) =
      HomologicalComplex.homologyMap
        (HomologicalComplex.extendMap ((F.obj (op K)).vertexι s) (embeddingUpIntLE N)) 0 := by
  rw [pureGluingIso, asIso_hom, pureGluingHom_app F hF U hcov hU hsup hA₀ e he he_iso hK,
    e_app_comp_localMap]

/-- On a compact subset `K` of `U s`, the inverse of the pure gluing isomorphism, after the map
induced on the cohomology in degree `0` by the inclusion of `F(K)[s, s]` in the total, is the
identification `e [s, s] : H^0 F[s, s] ⟶ G`. -/
@[reassoc]
theorem homologyMap_comp_pureGluingIso_inv_app {s : S} {K : Compacts X}
    (hK : (K : Set X) ⊆ U s) :
    HomologicalComplex.homologyMap
        (HomologicalComplex.extendMap ((F.obj (op K)).vertexι s) (embeddingUpIntLE N)) 0 ≫
      (pureGluingIso F hF U hcov hU hsup hA₀ hG e he he_iso).inv.app (op K) =
    (e (.pure s)).app (op K) :=
  -- the map induced by the inclusion of `F(K)[s, s]` is `e [s, s]` followed by the isomorphism
  (congrArg (· ≫ (pureGluingIso F hF U hcov hU hsup hA₀ hG e he he_iso).inv.app (op K))
    (e_app_comp_pureGluingIso_hom_app F hF U hcov hU hsup hA₀ hG e he he_iso hK).symm).trans
    (by rw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id])

/-- **Uniqueness of the pure gluing isomorphism.** A morphism `G ⟶ H^0(Tot F)` which, on the
compact subsets `K` of each `U s`, composed with `e [s, s]` is the map induced by the inclusion of
`F(K)[s, s]` in the total, is the pure gluing isomorphism. -/
theorem eq_pureGluingIso_hom {φ : G ⟶ (F ⋙ IntervalDiagram.totalFunctor S _ ⋙
      (embeddingUpIntLE N).extendFunctor _) ⋙ HomologicalComplex.homologyFunctor _ _ 0}
    (hφ : ∀ (s : S) (K : Compacts X), (K : Set X) ⊆ U s →
      (e (.pure s)).app (op K) ≫ φ.app (op K) = HomologicalComplex.homologyMap
        (HomologicalComplex.extendMap ((F.obj (op K)).vertexι s) (embeddingUpIntLE N)) 0) :
    φ = (pureGluingIso F hF U hcov hU hsup hA₀ hG e he he_iso).hom := by
  refine (isPure_total F hF U hU hsup hA₀ e he he_iso).isKSheaf_homology_zero
    |>.hom_ext_of_forall_app_eq (fun x ↦ Compacts.exists_mem_nhds_forall_exists_subset (hcov x))
      fun K ⟨s, hK⟩ ↦ ?_
  have := he_iso (.pure s) K (Set.subset_inter hK hK)
  rw [← cancel_epi ((e (.pure s)).app (op K)), hφ s K hK,
    e_app_comp_pureGluingIso_hom_app F hF U hcov hU hsup hA₀ hG e he he_iso hK]

end Module

end TopCat.KPresheaf
