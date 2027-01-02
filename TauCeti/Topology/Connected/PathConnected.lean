/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Order.Atoms.Finite
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Topology.UnitInterval.PathConnected

/-!
# Path-connected unions and intersections

If every member of a family of path-connected sets contains a path-connected set `C`, and two
distinct members meet inside `C`, then every pairwise intersection of the family is path
connected: it is a member of the family or `C` itself. This is the hypothesis on pairwise
intersections in the generation half of the Seifert--van Kampen theorem, and the form in which it
holds for the summands of a wedge sum.

Every space has a choice of base point in each path component, the representative of its class
in `ZerothHomotopy`.

Finite partial unions are path connected when each member is path connected and, whenever an
index `k` covers an index `i`, the member `U k` meets the union of the `U j` with `j ≤ i`. The
partial unions use Mathlib's `partialSups`, indexed by any partial order with finite lower
intervals `Iic i`, such as `ℕ`, `Fin (n + 1)` or `Finset α`. The index need not be linear
and need not have a successor function: an index may cover several others, and each such cover
carries its own overlap condition.

If a set is covered by two path-connected subsets but is not itself path connected, then each of
the two subsets is a path component of it.

Two sets whose interiors cover a path-connected space and whose intersection is path connected are
themselves path connected. This is the path-connectedness input to the two-set van Kampen theorem,
without any local path-connectedness assumption.

Finitely many points of a path-connected set lie on one path in it, and so in a compact
path-connected subset.

A function which, near each point of a path, agrees with its value at that point takes the same
value at the two ends of the path. In particular, so does a function which takes equal values at
points joined inside some neighbourhood of each point.

## Main declarations

* `TauCeti.isPathConnected_inter_of_pairwise`: pairwise intersections of such a family are path
  connected.
* `TauCeti.isPathConnected_partialSups`: path connectedness of successive finite unions.
* `TauCeti.isPathConnected_of_interior_cover`: two sets whose interiors cover a path-connected
  space and whose intersection is path connected are both path connected.
* `IsPathConnected.pathComponentIn_eq_of_not_isPathConnected`: if a set that is not path connected
  is covered by two path-connected subsets, each of them is one of its path components.
* `IsPathConnected.exists_isCompact_isPathConnected_between`: a finite subset of a path-connected
  set `t` lies in a compact path-connected subset of `t`.
* `PathConnectedSpace.pathComponent_eq_univ`: in a path-connected space, every path component
  is `Set.univ`.
* `TauCeti.mem_of_joined_of_forall_pathComponentIn_subset`: a path in `S ⊆ T` starting in a union
  of path components of `T` ends in it.
* `TauCeti.exists_pathComponent_representative`: a choice of base point in each path component.
* `Path.eq_of_eventually_eq`: a function locally constant along a path takes the same value at its
  two ends.
* `Path.eq_of_joinedIn_nhds`: a function constant on pairs of points joined inside a neighbourhood
  of each point takes the same value at the two ends of a path.
-/

public section

open Set Topology

/-! ### Locally constant functions along a path -/

/-- A function which, near each point of a path, agrees with its value at that point takes the
same value at the two ends of the path. -/
theorem Path.eq_of_eventually_eq {X α : Type*} [TopologicalSpace X] {f : X → α} {x y : X}
    (γ : Path x y) (h : ∀ t, ∀ᶠ s in 𝓝 t, f (γ s) = f (γ t)) : f x = f y := by
  simpa using ((IsLocallyConstant.iff_eventually_eq _).2 h).apply_eq_of_preconnectedSpace 0 1

/-- A function which takes equal values at any two points joined inside some neighbourhood of each
point takes the same value at the two ends of a path. -/
theorem Path.eq_of_joinedIn_nhds {X α : Type*} [TopologicalSpace X] {f : X → α} {x y : X}
    (γ : Path x y) (h : ∀ z, ∃ N ∈ 𝓝 z, ∀ ⦃a b⦄, JoinedIn N a b → f a = f b) : f x = f y := by
  refine γ.eq_of_eventually_eq fun t ↦ ?_
  obtain ⟨N, hN, hf⟩ := h (γ t)
  -- Near `t` the path stays in the path component of `γ ⁻¹' N` containing `t`.
  filter_upwards [pathComponentIn_mem_nhds (γ.continuous.continuousAt.preimage_mem_nhds hN)]
    with s hs
  refine (hf ((hs.map γ.continuous.continuousOn).mono ?_)).symm
  rintro _ ⟨u, hu, rfl⟩
  exact hu

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {U : ι → Set X} {C : Set X}

/-- If every member of the family contains `C` and two distinct members meet inside `C`, then
every pairwise intersection is path connected as soon as `C` and the members are. -/
theorem isPathConnected_inter_of_pairwise (hUp : ∀ i, IsPathConnected (U i))
    (hC : IsPathConnected C) (hCU : ∀ i, C ⊆ U i) (hUC : Pairwise fun i j ↦ U i ∩ U j ⊆ C)
    (i j : ι) : IsPathConnected (U i ∩ U j) := by
  rcases eq_or_ne i j with rfl | hij
  · simpa using hUp i
  · rwa [(hUC hij).antisymm (subset_inter (hCU i) (hCU j))]

/-- Finite partial unions are path connected if every member `U i` with `i ≤ n` is path
connected and, for every index `i` covered by an index `k ≤ n`, the member `U k` meets the union
of the `U j` with `j ≤ i`. On `ℕ` the covers are `i ⋖ i + 1`, so this asks that each new member
meet the preceding union. The index need not be linear: an index may cover several others, and the
overlap condition is asked of each of these covers. -/
theorem isPathConnected_partialSups [PartialOrder ι] [LocallyFiniteOrderBot ι] (U : ι → Set X)
    (n : ι) (hU : ∀ i ≤ n, IsPathConnected (U i))
    (hOverlap : ∀ ⦃i k : ι⦄, i ⋖ k → k ≤ n → (partialSups U i ∩ U k).Nonempty) :
    IsPathConnected (partialSups U n) := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
  obtain ⟨x, hx⟩ := (hU n le_rfl).nonempty
  refine ⟨x, le_partialSups U n hx, fun {y} hy ↦ ?_⟩
  simp only [partialSups_eq_biSup, iSup_eq_iUnion, mem_iUnion] at hy
  obtain ⟨j, hjn, hy⟩ := hy
  rcases hjn.eq_or_lt with rfl | hjn
  · exact ((hU j le_rfl).joinedIn x hx y hy).mono (le_partialSups U j)
  -- `n` covers some `i ≥ j`, so `y` joins `x` inside `partialSups U i ∪ U n`.
  let := LocallyFiniteOrder.ofFiniteIcc fun a b : ι ↦ (finite_Iic b).subset Icc_subset_Iic_self
  obtain ⟨i, hji, hin⟩ := exists_le_covBy_of_lt hjn
  have hi := (ih i hin.lt (fun k hk ↦ hU k (hk.trans hin.le))
    fun _ _ hkl hl ↦ hOverlap hkl (hl.trans hin.le)).union (hU n le_rfl) (hOverlap hin le_rfl)
  exact (hi.joinedIn x (.inr hx) y (.inl (le_partialSups_of_le U hji hy))).mono
    (union_subset ((partialSups U).monotone hin.le) (le_partialSups U n))

/-- If a set `A` is covered by two path-connected subsets `B` and `C` but is not itself path
connected, then `B` is a path component of `A`. -/
theorem _root_.IsPathConnected.pathComponentIn_eq_of_not_isPathConnected {A B : Set X} {x : X}
    (hB : IsPathConnected B) (hC : IsPathConnected C) (hBA : B ⊆ A) (hCA : C ⊆ A)
    (hABC : A ⊆ B ∪ C) (hx : x ∈ B) (hA : ¬IsPathConnected A) : pathComponentIn A x = B := by
  refine Subset.antisymm (fun q hq ↦ ?_) (hB.subset_pathComponentIn hx hBA)
  by_contra hqB
  have hqC : q ∈ C := (hABC (pathComponentIn_subset hq)).resolve_left hqB
  exact hA ⟨x, hBA hx, fun {z} hz ↦
    (hABC hz).elim (fun hzB ↦ hB.joinedIn _ hx _ hzB |>.mono hBA)
      (fun hzC ↦ (hq : JoinedIn A _ q).trans ((hC.joinedIn _ hqC _ hzC).mono hCA))⟩

/-- A finite subset of a path-connected set `t` lies in a compact path-connected subset of `t`. -/
theorem _root_.IsPathConnected.exists_isCompact_isPathConnected_between {s t : Set X}
    (ht : IsPathConnected t) (hs : s.Finite) (hst : s ⊆ t) :
    ∃ k, IsCompact k ∧ IsPathConnected k ∧ s ⊆ k ∧ k ⊆ t := by
  obtain ⟨a, ha⟩ := ht.nonempty
  obtain ⟨n, f, -, rfl⟩ := hs.fin_param
  obtain ⟨γ, hγ, hf⟩ := ht.exists_path_through_family (Fin.cons a f)
    (Fin.cases ha fun i ↦ hst (mem_range_self i))
  exact ⟨range γ, isCompact_range γ.continuous, isPathConnected_range γ.continuous,
    range_subset_iff.2 fun i ↦ hf i.succ, hγ⟩

/-- In a path-connected space, the path component of any point is the whole space. -/
@[simp]
theorem _root_.PathConnectedSpace.pathComponent_eq_univ [PathConnectedSpace X] (x : X) :
    pathComponent x = Set.univ :=
  Set.eq_univ_of_forall (PathConnectedSpace.joined x)

/-- **Paths in a subset stay in a union of path components of a larger set.** Let `S ⊆ T`, and let
`W` contain the path component in `T` of each of its points. Then a point of `S` joined in `S` to a
point of `W` lies in `W`. -/
theorem mem_of_joined_of_forall_pathComponentIn_subset {S T W : Set X} (hST : S ⊆ T)
    (hW : ∀ x ∈ W, pathComponentIn T x ⊆ W) ⦃y z : S⦄ (hy : (y : X) ∈ W) (hyz : Joined y z) :
    (z : X) ∈ W :=
  hW y hy ⟨hyz.somePath.map continuous_subtypeVal, fun t ↦ hST (hyz.somePath t).property⟩

/-- **Base points of path components.** There is a map sending each point to a point joined to
it, constant on path components. -/
theorem exists_pathComponent_representative :
    ∃ b : X → X, (∀ y, Joined (b y) y) ∧ ∀ {x y}, Joined x y → b x = b y :=
  ⟨fun y ↦ (Quotient.mk (pathSetoid X) y).out, fun y ↦ Quotient.mk_out (s := pathSetoid X) y,
    fun h ↦ congrArg Quotient.out (Quotient.sound (s := pathSetoid X) h)⟩

/-! ### Path connectedness from an interior cover -/

/-- If the interiors of `A` and `B` cover a path-connected space and `A ∩ B` is path connected,
then `A` is path connected. This is the first component of `isPathConnected_of_interior_cover`;
the second follows by swapping `A` and `B`. -/
private theorem isPathConnected_fst_of_interior_cover [PathConnectedSpace X] {A B : Set X}
    (hcover : interior A ∪ interior B = univ) (hAB : IsPathConnected (A ∩ B)) :
    IsPathConnected A := by
  obtain ⟨z, hzA, hzB⟩ := hAB.nonempty
  refine ⟨z, hzA, fun y hy => ?_⟩
  let f : X → Prop := fun w => JoinedIn A z w ∨ JoinedIn B z w
  have hfz : f z := Or.inl (JoinedIn.refl hzA)
  -- A point of `A` (resp. `B`) satisfying `f` is joined to `z` inside `A` (resp. `B`),
  -- because otherwise it lies in `A ∩ B`.
  have hfA : ∀ ⦃w⦄, w ∈ A → f w → JoinedIn A z w := fun w hw h =>
    h.elim id fun h => (hAB.joinedIn z ⟨hzA, hzB⟩ w ⟨hw, h.target_mem⟩).mono inter_subset_left
  have hfB : ∀ ⦃w⦄, w ∈ B → f w → JoinedIn B z w := fun w hw h =>
    h.elim (fun h => (hAB.joinedIn z ⟨hzA, hzB⟩ w ⟨h.target_mem, hw⟩).mono inter_subset_right) id
  -- Near each point `w`, the set `f` is constant on pairs joined inside `A` or inside `B`.
  have hloc : ∀ w, ∃ N ∈ 𝓝 w, ∀ ⦃a b⦄, JoinedIn N a b → f a = f b := fun w => by
    have hw : w ∈ interior A ∪ interior B := by rw [hcover]; exact mem_univ w
    rcases hw with hw | hw
    · refine ⟨A, Filter.mem_of_superset (isOpen_interior.mem_nhds hw) interior_subset, ?_⟩
      intro a b hab
      exact propext ⟨fun h => .inl ((hfA hab.source_mem h).trans hab),
        fun h => .inl ((hfA hab.target_mem h).trans hab.symm)⟩
    · refine ⟨B, Filter.mem_of_superset (isOpen_interior.mem_nhds hw) interior_subset, ?_⟩
      intro a b hab
      exact propext ⟨fun h => .inr ((hfB hab.source_mem h).trans hab),
        fun h => .inr ((hfB hab.target_mem h).trans hab.symm)⟩
  -- Along any path from `z` to `y`, `f` is locally constant, so `f y` holds.
  have hfy : f y := by
    have h := (PathConnectedSpace.somePath z y).eq_of_joinedIn_nhds hloc
    exact h ▸ hfz
  exact hfA hy hfy

/-- **Path connectedness from an interior cover.** If the interiors of two sets cover a
path-connected space and their intersection is path connected, then both sets are path
connected. No local path-connectedness is needed. -/
theorem isPathConnected_of_interior_cover [PathConnectedSpace X] {A B : Set X}
    (hcover : interior A ∪ interior B = univ) (hAB : IsPathConnected (A ∩ B)) :
    IsPathConnected A ∧ IsPathConnected B :=
  ⟨isPathConnected_fst_of_interior_cover hcover hAB,
    isPathConnected_fst_of_interior_cover (by rwa [union_comm]) (by rwa [inter_comm])⟩

end TauCeti
