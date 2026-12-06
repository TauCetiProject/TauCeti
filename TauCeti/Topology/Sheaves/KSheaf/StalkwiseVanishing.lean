/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact
public import TauCeti.Topology.Sheaves.KSheaf.Homotopy
public import TauCeti.Topology.Sheaves.KSheaf.Pullback
public import TauCeti.Topology.Sheaves.KSheaf.ToPresheaf
public import TauCeti.Topology.Sets.Compacts

/-!
# Vanishing of the cohomology of homotopy K-sheaves on stalks

The cohomology of a K-presheaf `F` of cochain complexes on a space `X` is *locally bounded below*
(`TopCat.KPresheaf.LocallyBoundedBelow`) if every point has a neighbourhood `U` and an integer `N`
such that `H^i(F(K)) = 0` for all compact `K ⊆ U` and all `i ≤ N`. This condition is preserved by
pullback along continuous maps (`TopCat.KPresheaf.LocallyBoundedBelow.pullback`) and by mapping
cones (`TopCat.KPresheaf.LocallyBoundedBelow.mappingConeFunctor`, by
`CochainComplex.exactAt_mappingCone`). For homotopy K-sheaves of complexes of modules on a locally
compact Hausdorff space, it lets vanishing of the cohomology of the stalks `F({x})` pass to every
compact set. This rests on two facts about homotopy K-sheaves.

* **Stalkwise vanishing propagates up one degree**
  (`TopCat.KPresheaf.IsHomotopyKSheaf.exactAt_of_forall_exactAt_singleton`). Let `W ⊆ X` be a
  set such that `H^i(F(K)) = 0` for all compact `K ⊆ W`. If the stalks `H^(i + 1)(F({x}))` vanish
  for `x ∈ W`, then `H^(i + 1)(F(K)) = 0` for all compact `K ⊆ W`. A class on `K` extends to a
  compact neighbourhood of `K`, and near each point of `K` it then vanishes, because cohomology
  commutes with the colimit over compact neighbourhoods. Finitely many of these neighbourhoods
  cover `K`, and by the Mayer–Vietoris axiom and the vanishing in degree `i` a class on a union of
  two compact sets in `W` is determined by its restrictions to them. The same argument shows that
  a K-sheaf of modules with zero stalks is zero
  (`TopCat.KPresheaf.IsKSheaf.isZero_obj_of_forall_isZero_singleton`).
* **Vanishing below a degree is local**
  (`TopCat.KPresheaf.IsHomotopyKSheaf.exactAt_of_forall_mem_nhds`): if every point has a
  neighbourhood on whose compact subsets the cohomology vanishes in degrees `≤ n`, then it vanishes
  in degrees `≤ n` on every compact set. A compact set is a finite union of compact sets inside
  such neighbourhoods, and the Mayer–Vietoris axiom glues the vanishing.

Together they show that a homotopy K-sheaf whose cohomology is locally bounded below, and whose
stalks have no cohomology in degrees `≤ n`, has no cohomology in degrees `≤ n` on any compact set
(`TopCat.KPresheaf.IsHomotopyKSheaf.exactAt_of_forall_exactAt_singleton_of_le`): the first fact,
applied near a point from its local lower bound `N` up to degree `n`, gives vanishing near every
point, and the second makes it global. In particular such a homotopy K-sheaf with acyclic stalks is
acyclic (`TopCat.KPresheaf.IsHomotopyKSheaf.acyclic_of_forall_acyclic_singleton`).

The same colimit argument shows that, for a closed set `Z`, vanishing of the cohomology on the
compact sets inside `Z` and on those disjoint from `Z` implies vanishing on every compact set
(`TopCat.KPresheaf.IsHomotopyKSheaf.exactAt_of_forall_subset_or_disjoint`): a class on `K`
vanishes near `K ∩ Z`, say on `K ∩ M` for a compact neighbourhood `M` of `K ∩ Z`, and on the part
of `K` outside the interior of `M`, which misses `Z`, so it vanishes by the Mayer–Vietoris axiom.

These results are used for pure homotopy K-sheaves (`TopCat.KPresheaf.IsPure`, Pardon,
Lemmas A.5.3 and A.5.5) and for the stalkwise criterion for quasi-isomorphisms (Pardon,
Corollary A.4.19).

The stalkwise argument chases elements through filtered colimits, so it is stated for modules over
a ring rather than in an arbitrary abelian category: in a general Grothendieck abelian category an
object mapping to zero in a filtered colimit need not already map to zero at some stage.

## Main definitions

* `TopCat.KPresheaf.LocallyBoundedBelow`: K-presheaves of cochain complexes with locally bounded
  below cohomology.

## Main results

* `TopCat.KPresheaf.LocallyBoundedBelow.pullback`: pullback along a continuous map preserves
  locally bounded below cohomology.
* `TopCat.KPresheaf.LocallyBoundedBelow.mappingConeFunctor`: the mapping cone of a morphism of
  K-presheaves with locally bounded below cohomology has locally bounded below cohomology.
* `TopCat.KPresheaf.IsHomotopyKSheaf.exactAt_of_forall_exactAt_singleton`: stalkwise vanishing
  propagates one degree up.
* `TopCat.KPresheaf.IsKSheaf.isZero_obj_of_forall_isZero_singleton`: a K-sheaf of modules with
  zero stalks is zero.
* `TopCat.KPresheaf.IsHomotopyKSheaf.exactAt_of_forall_exactAt_singleton_of_le`,
  `TopCat.KPresheaf.IsHomotopyKSheaf.acyclic_of_forall_acyclic_singleton`: for locally bounded below
  cohomology, vanishing on the stalks up to a degree, or in all degrees, implies vanishing on every
  compact set.
* `TopCat.KPresheaf.IsHomotopyKSheaf.exactAt_of_forall_subset_or_disjoint`: vanishing of
  cohomology on the compact sets inside a closed set `Z` and on those disjoint from `Z` implies
  vanishing on all compact sets.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Appendix A.4 and Appendix A.5.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex Topology

universe w v u

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} [T2Space X]

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] {F : KPresheaf (CochainComplex C ℤ) X}

/-- The cohomology of a K-presheaf `F` of cochain complexes is *locally bounded below* if every
point has a neighbourhood `U` and an integer `N` such that the cohomology of `F(K)` vanishes in
degrees `≤ N` for every compact `K ⊆ U`. -/
def LocallyBoundedBelow (F : KPresheaf (CochainComplex C ℤ) X) : Prop :=
  ∀ x : X, ∃ U ∈ 𝓝 x, ∃ N : ℤ, ∀ K : Compacts X, (K : Set X) ⊆ U → ∀ i ≤ N,
    (F.obj (op K)).ExactAt i

omit [T2Space X] in
/-- Unfolding characterisation of `TopCat.KPresheaf.LocallyBoundedBelow`. -/
theorem locallyBoundedBelow_iff : F.LocallyBoundedBelow ↔
    ∀ x : X, ∃ U ∈ 𝓝 x, ∃ N : ℤ, ∀ K : Compacts X, (K : Set X) ⊆ U → ∀ i ≤ N,
      (F.obj (op K)).ExactAt i :=
  Iff.rfl

omit [T2Space X] in
/-- If the cohomology of `F` is locally bounded below, then every point `x` has a neighbourhood
`U` and an integer `N` such that the cohomology of `F(K)` vanishes in degrees `≤ N` for every
compact `K ⊆ U`. -/
theorem LocallyBoundedBelow.exists_mem_nhds (hF : F.LocallyBoundedBelow) (x : X) :
    ∃ U ∈ 𝓝 x, ∃ N : ℤ, ∀ K : Compacts X, (K : Set X) ⊆ U → ∀ i ≤ N,
      (F.obj (op K)).ExactAt i :=
  hF x

omit [T2Space X] in
/-- Locally bounded below cohomology is preserved by pullback along a continuous map: the
preimage of a neighbourhood of `f x` on which the cohomology of `F` vanishes below `N` is a
neighbourhood of `x` on which the cohomology of the pullback vanishes below `N`. -/
theorem LocallyBoundedBelow.pullback {Y : TopCat.{w}} (f : X ⟶ Y)
    {F : KPresheaf (CochainComplex C ℤ) Y} (hF : F.LocallyBoundedBelow) :
    ((KPresheaf.pullback f).obj F).LocallyBoundedBelow := by
  refine locallyBoundedBelow_iff.2 fun x ↦ ?_
  obtain ⟨U, hU, N, hN⟩ := hF.exists_mem_nhds (f x)
  exact ⟨f ⁻¹' U, f.hom.continuous.continuousAt hU, N, fun K hK i hi ↦ by
    simpa only [pullback_obj_obj, unop_op] using
      hN _ (by simpa [Compacts.coe_map] using hK) i hi⟩

omit [T2Space X] in
/-- The mapping cone `K ↦ cone (τ_K)` of a morphism `τ : F ⟶ G` of K-presheaves of cochain
complexes whose cohomology is locally bounded below has locally bounded below cohomology: near a
point, it vanishes below the lower bounds of `F` and `G`, the one of `F` lowered by one. -/
theorem LocallyBoundedBelow.mappingConeFunctor {F G : KPresheaf (CochainComplex C ℤ) X}
    (τ : F ⟶ G) (hF : F.LocallyBoundedBelow) (hG : G.LocallyBoundedBelow) :
    LocallyBoundedBelow (NatTrans.mappingConeFunctor τ) := by
  refine locallyBoundedBelow_iff.2 fun x ↦ ?_
  obtain ⟨U, hU, N, hN⟩ := hF.exists_mem_nhds x
  obtain ⟨V, hV, M, hM⟩ := hG.exists_mem_nhds x
  refine ⟨U ∩ V, Filter.inter_mem hU hV, min (N - 1) M, fun L hL i hi ↦ ?_⟩
  exact CochainComplex.exactAt_mappingCone _ rfl
    (hM L (hL.trans Set.inter_subset_right) i (by omega))
    (hN L (hL.trans Set.inter_subset_left) (i + 1) (by omega))

end Abelian

section Module

variable {R : Type w} [Ring R]

/-- The restrictions of `G` form a pullback square on every bicartesian square of compact sets
whose union lies in `W`. -/
private def IsPullbackOn (G : KPresheaf (ModuleCat.{w} R) X) (W : Set X) : Prop :=
  ∀ ⦃K₁ K₂ K₃ K₄ : Compacts X⦄ (h : Lattice.BicartSq K₁ K₂ K₃ K₄), (K₄ : Set X) ⊆ W →
    IsPullback (G.map (opHomOfLE h.le₂₄)) (G.map (opHomOfLE h.le₃₄)) (G.map (opHomOfLE h.le₁₂))
      (G.map (opHomOfLE h.le₁₃))

/-- A class on a compact set `K ⊆ W` vanishes if its restrictions to the pieces `K ∩ L a` of a
finite cover vanish, provided restrictions to two compact sets form a pullback square on their
union inside `W`. -/
private theorem eq_zero_of_forall_map_inf_eq_zero (G : KPresheaf (ModuleCat.{w} R) X)
    {W : Set X} (hbot : IsZero (G.obj (op ⊥)))
    (hpb : IsPullbackOn G W)
    {ι : Type*} (L : ι → Compacts X) (s : Finset ι) :
    ∀ K : Compacts X, (K : Set X) ⊆ W → (K : Set X) ⊆ ⋃ a ∈ s, (L a : Set X) →
      ∀ x : G.obj (op K), (∀ a ∈ s, (G.map (opHomOfLE (inf_le_left : K ⊓ L a ≤ K))).hom x = 0) →
        x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro K _ hK x _
    obtain rfl : K = ⊥ := Compacts.ext (by simpa using hK)
    exact (ModuleCat.subsingleton_of_isZero hbot).elim _ _
  | insert a s _ ih =>
    intro K hKW hK x hx
    -- split `K` into `K ∩ L a` and `K ∩ ⋃ s`
    let K' : Compacts X := K ⊓ s.sup L
    have sq : Lattice.BicartSq ((K ⊓ L a) ⊓ K') (K ⊓ L a) K' K := by
      refine ⟨Compacts.ext ?_, rfl⟩
      simp only [K', Compacts.coe_sup, Compacts.coe_inf, Compacts.coe_finset_sup,
        Finset.sup_set_eq_biUnion, ← Set.inter_union_distrib_left]
      simpa [Finset.set_biUnion_insert] using hK
    -- a class killed by both restrictions of a pullback square is zero
    refine Types.ext_of_isPullback ((CategoryTheory.forget _).map_isPullback (hpb sq hKW))
      (x₁ := x) (y₁ := 0) (by simpa using hx a (Finset.mem_insert_self a s)) ?_
    suffices (G.map (opHomOfLE sq.le₃₄)).hom x = 0 by simpa using this
    refine ih K' (by rw [Compacts.coe_inf]; exact Set.inter_subset_left.trans hKW)
      (by simp [K', Compacts.coe_finset_sup])
      _ fun b hb ↦ ?_
    -- restricting from `K` to `K' ∩ L b` factors through `K ∩ L b`
    rw [map_opHomOfLE_comp_map_opHomOfLE_apply, ← map_opHomOfLE_comp_map_opHomOfLE_apply G
      (inf_le_left : K ⊓ L b ≤ K) (inf_le_inf_right _ inf_le_left),
      hx b (Finset.mem_insert_of_mem hb), map_zero]

variable [WeaklyLocallyCompactSpace X]

/-- If `G(K')` is the colimit of `G` over the compact neighbourhoods of `K'` and is subsingleton,
then a class on a compact neighbourhood `L` of `K'` vanishes on a smaller compact neighbourhood
of `K'`. -/
private theorem exists_le_map_eq_zero {G : KPresheaf (ModuleCat.{w} R) X} {K' L : Compacts X}
    (hc : IsColimit (G.coconeOfCompacts K')) (hz : Subsingleton (G.obj (op K')))
    (hL : L ∈ K'.compactNhds) (y : G.obj (op L)) :
    ∃ M ∈ K'.compactNhds, ∃ hM : M ≤ L, (G.map (opHomOfLE hM)).hom y = 0 := by
  obtain ⟨⟨M, hM⟩, f, _, hfg⟩ := Concrete.isColimit_exists_of_rep_eq _ hc
    (i := op ⟨L, hL⟩) (j := op ⟨L, hL⟩) y 0 (hz.elim _ _)
  -- The diagram of `coconeOfCompacts K'` sends `f` to the restriction from `L` to `M`, so `hfg`
  -- says that `y` restricts to zero on `M`.
  refine ⟨M, hM, leOfHom f.unop, ?_⟩
  rw [mono_coe_functor_op_comp_map] at hfg
  simpa using hfg

/-- A K-presheaf of modules vanishes on the compact subsets of `W` if it vanishes at `∅`, its
values are colimits over compact neighbourhoods, its stalks at the points of `W` vanish, and
restrictions to two compact sets form a pullback square on their union inside `W`. -/
private theorem isZero_obj_of_forall_isZero_singleton_aux (G : KPresheaf (ModuleCat.{w} R) X)
    {W : Set X} (hbot : IsZero (G.obj (op ⊥)))
    (hpb : IsPullbackOn G W)
    (hcolim : ∀ K : Compacts X, Nonempty (IsColimit (G.coconeOfCompacts K)))
    (hstalk : ∀ x ∈ W, IsZero (G.obj (op {x}))) (K : Compacts X) (hKW : (K : Set X) ⊆ W) :
    IsZero (G.obj (op K)) := by
  refine ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0 fun x ↦ ?_)
  -- `x` is the restriction of a class `y` on a compact neighbourhood `L` of `K`
  obtain ⟨hc⟩ := hcolim K
  obtain ⟨⟨L, hL⟩, y, rfl⟩ := Concrete.isColimit_exists_rep _ hc x
  rw [coconeOfCompacts_ι_app]
  -- near each point `p` of `K`, the class `y` vanishes, since the stalk at `p` does
  have hloc : ∀ p ∈ K, ∃ M : Compacts X, (M : Set X) ∈ 𝓝 p ∧
      ∃ hM : M ≤ L, (G.map (opHomOfLE hM)).hom y = 0 := by
    intro p hp
    have hLp : L ∈ ({p} : Compacts X).compactNhds := by
      intro q
      rw [(Compacts.mem_singleton _ _).1 q.property]
      exact hL ⟨p, hp⟩
    obtain ⟨M, hMp, hML, hy⟩ := exists_le_map_eq_zero (hcolim {p}).some
      (ModuleCat.subsingleton_of_isZero (hstalk p (hKW hp))) hLp y
    exact ⟨M, hMp ⟨p, (Compacts.mem_singleton _ _).2 rfl⟩, hML, hy⟩
  choose! M hM hML hMy using hloc
  obtain ⟨t, ht, hKt⟩ := K.isCompact.elim_nhds_subcover (fun p ↦ M p) hM
  refine eq_zero_of_forall_map_inf_eq_zero G hbot hpb M t K hKW hKt
    ((G.map (opHomOfLE (Compacts.subset_of_mem_compactNhds hL))).hom y) fun p hp ↦ ?_
  -- restricting from `L` to `K ∩ M p` factors through `M p`
  refine (map_opHomOfLE_comp_map_opHomOfLE_apply G (Compacts.subset_of_mem_compactNhds hL)
    inf_le_left y).trans ?_
  rw [← map_opHomOfLE_comp_map_opHomOfLE_apply G (hML p (ht p hp)) inf_le_right, hMy p (ht p hp),
    map_zero]

/-- A K-sheaf of modules on a locally compact Hausdorff space whose stalks `G({x})` all vanish is
zero. -/
theorem IsKSheaf.isZero_obj_of_forall_isZero_singleton {G : KPresheaf (ModuleCat.{w} R) X}
    (hG : G.IsKSheaf) (h : ∀ x : X, IsZero (G.obj (op {x}))) (K : Compacts X) :
    IsZero (G.obj (op K)) :=
  isZero_obj_of_forall_isZero_singleton_aux G (W := Set.univ)
    hG.nonempty_isTerminal.some.isZero (fun _ _ _ _ h' _ ↦ hG.isPullback h')
    hG.nonempty_isColimit_coconeOfCompacts (fun x _ ↦ h x) K (Set.subset_univ _)

/-- In a homotopy K-sheaf of complexes of modules on a locally compact Hausdorff space, let `W` be
a set such that the cohomology of `F(K)` vanishes in degree `i` for every compact `K ⊆ W`. If the
cohomology of the stalks `F({x})` vanishes in degree `i + 1` at every point of `W`, then the
cohomology of `F(K)` vanishes in degree `i + 1` for every compact `K ⊆ W`. -/
theorem IsHomotopyKSheaf.exactAt_of_forall_exactAt_singleton
    {F : KPresheaf (CochainComplex (ModuleCat.{w} R) ℤ) X} (hF : F.IsHomotopyKSheaf) {W : Set X}
    {i j : ℤ} (hij : i + 1 = j) (hi : ∀ K : Compacts X, (K : Set X) ⊆ W → (F.obj (op K)).ExactAt i)
    (hj : ∀ x ∈ W, (F.obj (op {x})).ExactAt j) (K : Compacts X) (hKW : (K : Set X) ⊆ W) :
    (F.obj (op K)).ExactAt j := by
  rw [exactAt_iff_isZero_homology]
  refine isZero_obj_of_forall_isZero_singleton_aux (F ⋙ homologyFunctor _ _ j)
    (hF.acyclic_bot j).isZero_homology (fun _ _ _ _ h hW ↦ ?_) (fun K ↦ ?_)
    (fun x hx ↦ (exactAt_iff_isZero_homology _ _).1 (hj x hx)) K hKW
  · have := hF.quasiIso_mayerVietorisDesc h
    exact F.isPullback_homologyMap h hij
      (hi _ ((SetLike.coe_subset_coe.2 (h.le₁₂.trans h.le₂₄)).trans hW))
  · obtain ⟨_, hc, _⟩ := hF.exists_isColimit_quasiIso_desc K
    exact F.nonempty_isColimit_coconeOfCompacts_homology K hc j

/-- **Stalkwise vanishing up to a degree.** Let `F` be a homotopy K-sheaf of complexes of modules
on a locally compact Hausdorff space whose cohomology is locally bounded below: every point has a
neighbourhood `U` and an integer `N` such that the cohomology of `F(K)` vanishes in degrees `≤ N`
for every compact `K ⊆ U`. If the cohomology of every stalk `F({x})` vanishes in degrees `≤ n`,
then the cohomology of `F(K)` vanishes in degrees `≤ n` for every compact `K`. -/
theorem IsHomotopyKSheaf.exactAt_of_forall_exactAt_singleton_of_le
    {F : KPresheaf (CochainComplex (ModuleCat.{w} R) ℤ) X} (hF : F.IsHomotopyKSheaf)
    (hlb : F.LocallyBoundedBelow)
    {n : ℤ} (hn : ∀ x : X, ∀ i ≤ n, (F.obj (op {x})).ExactAt i) (K : Compacts X) {i : ℤ}
    (hi : i ≤ n) : (F.obj (op K)).ExactAt i := by
  refine hF.exactAt_of_forall_mem_nhds (n := n) (fun x ↦ ?_) K hi
  obtain ⟨U, hU, N, hN⟩ := hlb.exists_mem_nhds x
  refine ⟨U, hU, fun K' hK' i' hi' ↦ ?_⟩
  -- near `x`, the vanishing propagates from degree `N` up to degree `n` through the stalks
  have step (k : ℕ) : ∀ i ≤ N + k, i ≤ n → ∀ K : Compacts X, (K : Set X) ⊆ U →
      (F.obj (op K)).ExactAt i := by
    induction k with
    | zero => exact fun i hi _ K hK ↦ hN K hK i (by omega)
    | succ k ih =>
      intro i hi hin K hK
      by_cases hik : i ≤ N + k
      · exact ih i hik hin K hK
      · exact hF.exactAt_of_forall_exactAt_singleton (sub_add_cancel i 1)
          (fun K hK ↦ ih (i - 1) (by omega) (by omega) K hK)
          (fun x _ ↦ hn x i hin) K hK
  exact step (i' - N).toNat i' (by omega) hi' K' hK'

/-- **Acyclic stalks.** A homotopy K-sheaf of complexes of modules on a locally compact Hausdorff
space whose cohomology is locally bounded below, and whose stalks `F({x})` are all acyclic, is
acyclic on every compact set. -/
theorem IsHomotopyKSheaf.acyclic_of_forall_acyclic_singleton
    {F : KPresheaf (CochainComplex (ModuleCat.{w} R) ℤ) X} (hF : F.IsHomotopyKSheaf)
    (hlb : F.LocallyBoundedBelow)
    (h : ∀ x : X, (F.obj (op {x})).Acyclic) (K : Compacts X) : (F.obj (op K)).Acyclic :=
  fun i ↦ hF.exactAt_of_forall_exactAt_singleton_of_le hlb (n := i) (fun x j _ ↦ h x j) K le_rfl

/-- In a homotopy K-sheaf of complexes of modules on a locally compact Hausdorff space, let `Z` be
a closed set. If the cohomology of `F(K)` vanishes in degrees `≤ n` for every compact `K` inside
`Z` and for every compact `K` disjoint from `Z`, then it vanishes in degrees `≤ n` for every
compact `K`. -/
theorem IsHomotopyKSheaf.exactAt_of_forall_subset_or_disjoint
    {F : KPresheaf (CochainComplex (ModuleCat.{w} R) ℤ) X} (hF : F.IsHomotopyKSheaf) {Z : Set X}
    (hZ : IsClosed Z) {n : ℤ}
    (h : ∀ K : Compacts X, (K : Set X) ⊆ Z ∨ Disjoint (K : Set X) Z → ∀ i ≤ n,
      (F.obj (op K)).ExactAt i)
    (K : Compacts X) {i : ℤ} (hi : i ≤ n) : (F.obj (op K)).ExactAt i := by
  let G : KPresheaf (ModuleCat.{w} R) X := F ⋙ homologyFunctor _ (ComplexShape.up ℤ) i
  have hcolim (K : Compacts X) : Nonempty (IsColimit (G.coconeOfCompacts K)) :=
    let ⟨_, hc, _⟩ := hF.exists_isColimit_quasiIso_desc K
    F.nonempty_isColimit_coconeOfCompacts_homology K hc i
  have hsub (K : Compacts X) (hK : (K : Set X) ⊆ Z ∨ Disjoint (K : Set X) Z) :
      Subsingleton (G.obj (op K)) :=
    ModuleCat.subsingleton_of_isZero ((exactAt_iff_isZero_homology _ _).1 (h K hK i hi))
  rw [exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton]
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  -- `x` is the restriction of a class `y` on a compact neighbourhood `L` of `K`
  obtain ⟨⟨L, hL⟩, y, rfl⟩ := Concrete.isColimit_exists_rep _ (hcolim K).some x
  rw [coconeOfCompacts_ι_app]
  -- `L` is also a compact neighbourhood of the compact part `K ∩ Z` of `K` in `Z`, where the
  -- cohomology vanishes, so `y` vanishes on a smaller compact neighbourhood `M` of `K ∩ Z`
  let KZ : Compacts X := ⟨K ∩ Z, K.isCompact.inter_right hZ⟩
  obtain ⟨M, hM, hML, hy⟩ := exists_le_map_eq_zero (hcolim KZ).some
    (hsub KZ (Or.inl Set.inter_subset_right)) (fun p ↦ hL ⟨p.val, p.property.1⟩) y
  -- `K` is the union of `K ∩ M` and of the part `B` of `K` outside the interior of `M`, which is
  -- disjoint from `Z`
  let B : Compacts X := ⟨K \ interior M, K.isCompact.diff isOpen_interior⟩
  have hB : Disjoint (B : Set X) Z := Set.disjoint_left.2 fun p hp hpZ ↦
    hp.2 (mem_interior_iff_mem_nhds.2 (hM ⟨p, hp.1, hpZ⟩))
  have sq : Lattice.BicartSq ((K ⊓ M) ⊓ B) (K ⊓ M) B K := by
    refine ⟨Compacts.ext <| Set.Subset.antisymm ?_ fun p hp ↦ ?_, rfl⟩
    · rw [Compacts.coe_sup, Compacts.coe_inf]
      exact Set.union_subset Set.inter_subset_left Set.sdiff_subset
    · rw [Compacts.coe_sup, Compacts.coe_inf]
      by_cases hpM : p ∈ interior M
      · exact Or.inl ⟨hp, interior_subset hpM⟩
      · exact Or.inr ⟨hp, hpM⟩
  have hKB : Disjoint ((((K ⊓ M) ⊓ B : Compacts X)) : Set X) Z :=
    hB.mono_left (by rw [Compacts.coe_inf]; exact Set.inter_subset_right)
  -- a class vanishing on both pieces vanishes, since the cohomology of `(K ∩ M) ∩ B` vanishes in
  -- degree `i - 1`
  have := hF.quasiIso_mayerVietorisDesc sq
  refine Types.ext_of_isPullback ((CategoryTheory.forget _).map_isPullback
    (F.isPullback_homologyMap sq (sub_add_cancel i 1) (h _ (Or.inr hKB) (i - 1) (by omega))))
    (y₁ := 0) ?_ ((hsub B (Or.inr hB)).elim _ _)
  -- restricting from `L` to `K ∩ M` factors through `M`; the goal writes the restriction from
  -- `K` to `K ∩ M` as `homologyMap (F.map _) i`, which is `G.map _` by definition of `G`
  -- (`HomologicalComplex.homologyFunctor_map`)
  have hKL : K ≤ L := Compacts.subset_of_mem_compactNhds hL
  suffices (G.map (opHomOfLE sq.le₂₄)).hom ((G.map (opHomOfLE hKL)).hom y) = 0 by
    exact this.trans (by simp)
  rw [map_opHomOfLE_comp_map_opHomOfLE_apply, ← map_opHomOfLE_comp_map_opHomOfLE_apply G hML
    inf_le_right, hy, map_zero]

end Module

end TopCat.KPresheaf
