/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Order.PartialSups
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
* `PathConnectedSpace.pathComponent_eq_univ`: in a path-connected space, every path component
  is `Set.univ`.
* `TauCeti.exists_pathComponent_representative`: a choice of base point in each path component.
* `Path.eq_of_eventually_eq`: a function locally constant along a path takes the same value at its
  two ends.
* `Path.eq_of_joinedIn_nhds`: a function constant on pairs of points joined inside a neighbourhood
  of each point takes the same value at the two ends of a path.
-/

public section

open Set Topology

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

/-- In a path-connected space, the path component of any point is the whole space. -/
@[simp]
theorem _root_.PathConnectedSpace.pathComponent_eq_univ [PathConnectedSpace X] (x : X) :
    pathComponent x = Set.univ :=
  Set.eq_univ_of_forall (PathConnectedSpace.joined x)

/-- **Base points of path components.** There is a map sending each point to a point joined to
it, constant on path components. -/
theorem exists_pathComponent_representative :
    ∃ b : X → X, (∀ y, Joined (b y) y) ∧ ∀ {x y}, Joined x y → b x = b y :=
  ⟨fun y ↦ (Quotient.mk (pathSetoid X) y).out, fun y ↦ Quotient.mk_out (s := pathSetoid X) y,
    fun h ↦ congrArg Quotient.out (Quotient.sound (s := pathSetoid X) h)⟩

/-! ### Path connectedness from an interior cover -/

/-- The part of a path between two parameters `t₀ ≤ t₁` is a path inside any set containing the
corresponding subinterval of the unit interval. -/
private lemma joinedIn_truncate {a b : X} (γ : Path a b) {t₀ t₁ : unitInterval} (h : t₀ ≤ t₁)
    {S : Set X} (hS : ∀ u ∈ Icc t₀ t₁, γ u ∈ S) :
    JoinedIn S (γ t₀) (γ t₁) := by
  refine ⟨(γ.truncateOfLE (t₀ := (t₀ : ℝ)) (t₁ := (t₁ : ℝ)) (by exact_mod_cast h)).cast
    (γ.extend_extends' t₀).symm (γ.extend_extends' t₁).symm, ?_⟩
  intro s
  simp only [Path.cast, Path.truncateOfLE, Path.truncate]
  set u : ℝ := min (max (s : ℝ) (t₀ : ℝ)) (t₁ : ℝ) with hu
  have hu0 : (0 : ℝ) ≤ u := by
    rw [hu]
    exact le_min (le_trans s.property.1 (le_max_left _ _)) t₁.property.1
  have hu1 : u ≤ 1 := by
    rw [hu]
    exact le_trans (min_le_right _ _) t₁.property.2
  let v : unitInterval := ⟨u, hu0, hu1⟩
  have hv : v ∈ Icc t₀ t₁ := by
    constructor
    · change (t₀ : ℝ) ≤ u
      rw [hu]; exact le_min (le_max_right _ _) (by exact_mod_cast h)
    · change u ≤ (t₁ : ℝ)
      rw [hu]; exact min_le_right _ _
  have hmem : γ.extend u ∈ S := by
    rw [Path.extend_apply γ ⟨hu0, hu1⟩]
    simpa [v] using hS v hv
  simpa [hu] using hmem

/-! ### Walking along a partitioned path -/

/-- If consecutive vertices of a path are joined inside `A` or inside `B` according to the cells of
a partition, and `A ∩ B` is path connected, then the endpoints of the path are joined in `A`.

We walk through the cells. In state `A` the current vertex is joined to `z` in `A`; in state `B`
it is joined in `B` to a point of `A ∩ B` that is joined to `z` in `A`. When a `B`-run ends, its
two endpoints lie in `A ∩ B` at the transitions (or at the endpoints of the path), so the run can
be replaced by a path inside `A ∩ B`. -/
private lemma joinedIn_of_cells {A B : Set X} (hAB : IsPathConnected (A ∩ B))
    {z y : X} (hzA : z ∈ A) (hyA : y ∈ A) (γ : Path z y) {t : ℕ → unitInterval} {N : ℕ}
    (ht0 : t 0 = 0) (htN : t N = 1) (r : ℕ → Bool)
    (hseg : ∀ n, (r n = false → JoinedIn A (γ (t n)) (γ (t (n + 1)))) ∧
      (r n = true → JoinedIn B (γ (t n)) (γ (t (n + 1))))) :
    JoinedIn A z y := by
  let p : ℕ → X := fun n => γ (t n)
  have hp0 : p 0 = z := by simp [p, ht0, γ.source]
  have hpN : p N = y := by simp [p, htN, γ.target]
  have inv : ∀ n ≤ N, JoinedIn A z (p n) ∨
      ∃ q ∈ A ∩ B, JoinedIn A z q ∧ p n ∈ B ∧ JoinedIn B q (p n) := by
    intro n hn
    induction n with
    | zero =>
      left
      rw [hp0]
      exact JoinedIn.refl hzA
    | succ n ih =>
      have ih' := ih (Nat.le_of_succ_le hn)
      have hstep := hseg n
      cases hrtype : r n with
      | false =>
        have hAseg : JoinedIn A (p n) (p (n + 1)) := hstep.1 hrtype
        rcases ih' with hA | ⟨q, hq, hzq, hpB, _⟩
        · exact Or.inl (hA.trans hAseg)
        · have hqpn : JoinedIn A q (p n) :=
            (hAB.joinedIn q hq (p n) ⟨hAseg.source_mem, hpB⟩).mono inter_subset_left
          exact Or.inl ((hzq.trans hqpn).trans hAseg)
      | true =>
        have hBseg : JoinedIn B (p n) (p (n + 1)) := hstep.2 hrtype
        rcases ih' with hA | ⟨q, hq, hzq, _, hqB⟩
        · exact Or.inr ⟨p n, ⟨hA.target_mem, hBseg.source_mem⟩, hA, hBseg.target_mem, hBseg⟩
        · exact Or.inr ⟨q, hq, hzq, hBseg.target_mem, hqB.trans hBseg⟩
  rcases inv N le_rfl with hA | ⟨q, hq, hzq, hpNB, _⟩
  · simpa [hpN] using hA
  · have hyB : y ∈ B := hpN ▸ hpNB
    have hqy : JoinedIn A q y := (hAB.joinedIn q hq y ⟨hyA, hyB⟩).mono inter_subset_left
    exact hzq.trans hqy

/-- If the interiors of `A` and `B` cover a path-connected space and `A ∩ B` is path connected,
then `A` is path connected. This is the first component of `isPathConnected_of_interior_cover`;
the second follows by swapping `A` and `B`. -/
private theorem isPathConnected_fst_of_interior_cover [PathConnectedSpace X] {A B : Set X}
    (hcover : interior A ∪ interior B = univ) (hAB : IsPathConnected (A ∩ B)) :
    IsPathConnected A := by
  obtain ⟨z, hzA, _⟩ := hAB.nonempty
  refine ⟨z, hzA, fun y hy => ?_⟩
  let γ : Path z y := PathConnectedSpace.somePath z y
  -- The interiors of `A` and `B` pull back to an open cover of the unit interval along `γ`.
  let c : Bool → Set unitInterval := fun i =>
    γ ⁻¹' (if i then interior B else interior A)
  have hc₁ : ∀ i, IsOpen (c i) := fun i => by
    cases i
    · exact isOpen_interior.preimage γ.continuous
    · exact isOpen_interior.preimage γ.continuous
  have hc₂ : univ ⊆ ⋃ i, c i := by
    intro t _
    have ht : γ t ∈ interior A ∪ interior B := by rw [hcover]; exact mem_univ _
    rcases ht with h | h
    · exact mem_iUnion.2 ⟨false, h⟩
    · exact mem_iUnion.2 ⟨true, h⟩
  -- Refine the cover to a finite partition `0 = t 0 ≤ t 1 ≤ ⋯ ≤ t N = 1`.
  obtain ⟨t, ht0, htmono, ⟨N, hN⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hc₁ hc₂
  let r : ℕ → Bool := fun n => Classical.choose (hsub n)
  have hr : ∀ n, Icc (t n) (t (n + 1)) ⊆ c (r n) := fun n => Classical.choose_spec (hsub n)
  -- Each cell of the partition gives a path inside `A` or inside `B`.
  refine joinedIn_of_cells hAB hzA hy γ ht0 (hN N le_rfl) r fun n => ⟨?_, ?_⟩
  · intro h
    refine joinedIn_truncate γ (htmono n.le_succ) ?_
    intro u hu
    have hmem : γ u ∈ interior A := by simpa [c, h] using hr n hu
    exact interior_subset hmem
  · intro h
    refine joinedIn_truncate γ (htmono n.le_succ) ?_
    intro u hu
    have hmem : γ u ∈ interior B := by simpa [c, h] using hr n hu
    exact interior_subset hmem

/-- **Path connectedness from an interior cover.** If the interiors of two sets cover a
path-connected space and their intersection is path connected, then both sets are path
connected. No local path-connectedness is needed. -/
theorem isPathConnected_of_interior_cover [PathConnectedSpace X] {A B : Set X}
    (hcover : interior A ∪ interior B = univ) (hAB : IsPathConnected (A ∩ B)) :
    IsPathConnected A ∧ IsPathConnected B :=
  ⟨isPathConnected_fst_of_interior_cover hcover hAB,
    isPathConnected_fst_of_interior_cover (by rwa [union_comm]) (by rwa [inter_comm])⟩

end TauCeti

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
