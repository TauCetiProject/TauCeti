/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.SigmaCompact
public import TauCeti.Topology.Sets.Opens

import TauCeti.Order.CompleteLattice.Basic
import TauCeti.Order.SupClosed

/-!
# Mayer–Vietoris induction on open sets

In a second-countable locally compact Hausdorff space, a property of open sets holds on
every open set if it holds on the empty set and on the nonempty members of a basis whose nonempty
binary intersections are again members, passes from two opens and their intersection to their
union, and passes to countable disjoint unions.
This principle applies to cohomological comparison and duality maps.

The topological ingredient is a cover by finite unions of basis members, with disjoint
members in each of three residue classes. It comes from finite basis covers of the compact
shells of an exhaustion. Intersections of disjoint families remain disjoint families after
reindexing, so no continuity assumption for increasing unions is needed.

The same principle holds for the opens contained in a fixed open set `W` that is itself
second-countable, locally compact and Hausdorff, with a basis of `W` and the remaining hypotheses
required only below `W` (`TauCeti.mayerVietoris_induction_le`). It is proved by applying the
principle to the subspace `W`.

For closed sets, a graded variant underlies the computation of local homology `Hₖ(X, X ∖ S)` of
compact sets of a manifold. If a property `P S k` of sets `S` and degrees `k` holds along the empty
set above a degree and passes to `S ∪ T` from `S`, `T` and, one degree up, `S ∩ T`, for closed `S`
and `T`, then it holds above that degree along finite unions of members of a family of closed sets
closed under intersections along which it holds (`TauCeti.mayerVietoris_induction_biUnion`). In a
Hausdorff space it then holds along every compact set once it holds along the compact subsets of
small enough neighbourhoods of each point (`TauCeti.mayerVietoris_induction_isCompact`). The
gluing of local data along a compact set uses a degree-free variant: a property of sets that holds
for the empty set and passes to unions of two compact sets holds for a compact set `A` once each
point of `A` has a compact neighbourhood within `A` with the property
(`IsCompact.induction_on_isCompact`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 18,
  proof of the de Rham theorem (Theorem 18.14).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, §5,
  the Mayer–Vietoris argument for Poincaré duality.
* A. Hatcher, *Algebraic Topology*, Section 3.3, proof of Lemma 3.27, for the variant along
  compact sets.

The construction uses Mathlib's `CompactExhaustion` and finite subcover API.
-/

public section

open Set Topology TopologicalSpace

namespace TopologicalSpace.Opens.IsBasis

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] {B : Set (Opens X)}

/-- Every open set has a countable cover by finite unions of basis members, in which
members separated by at least three indices are disjoint. In particular, each residue
class modulo three is a disjoint family. -/
theorem exists_nat_cover_finite_sup (hB : Opens.IsBasis B) (U : Opens X) :
    ∃ s : ℕ → Finset (Opens X), (∀ n V, V ∈ s n → V ∈ B) ∧
      (∀ i j, i + 3 ≤ j → Disjoint ((s i).sup id) ((s j).sup id)) ∧
      (⨆ n, (s n).sup id) = U := by
  classical
  let K₀ := CompactExhaustion.choice U
  let K := K₀.shiftr
  let C (n : ℕ) : Set X := Subtype.val '' K n
  let V (n : ℕ) : Opens X :=
    ⟨Subtype.val '' interior (K n), U.isOpen.isOpenMap_subtypeVal _ isOpen_interior⟩
  have hC (n : ℕ) : IsCompact (C n) := (K.isCompact n).image continuous_subtypeVal
  have hCV (n : ℕ) : C n ⊆ V (n + 1) := image_mono (K.subset_interior_succ n)
  have hVC (n : ℕ) : (V n : Set X) ⊆ C n := image_mono interior_subset
  have hmono {i j : ℕ} (hij : i ≤ j) : C i ⊆ C j := image_mono (K.subset hij)
  -- shiftr prepends the empty set, so the first shell also covers the innermost points.
  have hzero : C 0 = ∅ := image_empty Subtype.val
  let W (n : ℕ) : Opens X :=
    ⟨(V (n + 2) : Set X) \ C (n - 1), (V (n + 2)).isOpen.sdiff (hC (n - 1)).isClosed⟩
  have hshell (n : ℕ) : C (n + 1) \ (V n : Set X) ⊆ W n := by
    intro x hx
    refine ⟨hCV (n + 1) hx.1, ?_⟩
    cases n with
    | zero => simp [hzero]
    | succ n => exact fun hxC ↦ hx.2 (hCV n hxC)
  choose s hsB hsK hsW using fun n ↦
    hB.exists_finset_sup_le_of_isCompact ((hC (n + 1)).diff (V n).isOpen) (hshell n)
  refine ⟨s, hsB, ?_, ?_⟩
  · intro i j hij
    apply Disjoint.mono (hsW i) (hsW j)
    apply Opens.coe_disjoint.mp
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact hxj.2 (hmono (by omega : i + 2 ≤ j - 1) (hVC (i + 2) hxi.1))
  · apply le_antisymm
    · exact iSup_le fun n x hx ↦ by
        obtain ⟨y, _, rfl⟩ := (hsW n hx).1
        exact y.property
    · intro x hx
      let y : U := ⟨x, hx⟩
      have hy := K₀.mem_sdiff_shiftr_find y
      have hyC : x ∈ C (K₀.find y + 1) := ⟨y, hy.1, rfl⟩
      have hyV : x ∉ V (K₀.find y) := by
        rintro ⟨z, hz, heq⟩
        have hzy : z = y := Subtype.ext heq
        subst z
        exact hy.2 (interior_subset hz)
      exact Opens.mem_iSup.mpr ⟨K₀.find y, hsK _ ⟨hyC, hyV⟩⟩

end TopologicalSpace.Opens.IsBasis

namespace TauCeti

/-- **Mayer–Vietoris induction.** A property of opens in a second-countable locally compact
Hausdorff space holds on every open if it holds on the empty set and on the nonempty members of a
basis `B` whose nonempty binary intersections lie in `B`, is preserved by binary unions when it
holds on the intersection, and is preserved by countable disjoint unions. No hypothesis about
increasing unions is required. -/
theorem mayerVietoris_induction {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] (P : Opens X → Prop)
    (B : Set (Opens X)) (hB : Opens.IsBasis B)
    (hB_inf : ∀ U ∈ B, ∀ V ∈ B, ((U ⊓ V : Opens X) : Set X).Nonempty → U ⊓ V ∈ B)
    (hbot : P ⊥) (hbase : ∀ U ∈ B, (U : Set X).Nonempty → P U)
    (hsup : ∀ U V, P U → P V → P (U ⊓ V) → P (U ⊔ V))
    (hdisjoint : ∀ s : ℕ → Opens X, (∀ i j, i ≠ j → Disjoint (s i) (s j)) →
      (∀ n, P (s n)) → P (⨆ n, s n)) :
    ∀ U, P U := by
  classical
  -- Adjoining `⊥` to `B` gives a basis closed under all binary intersections, on which `P` holds.
  have hB' : Opens.IsBasis (insert ⊥ B) := hB.insert_bot
  have hB'_inf : InfClosed (insert ⊥ B) := infClosed_insert_bot fun U hU V hV hne ↦
    hB_inf U hU V hV (Set.ne_empty_iff_nonempty.1 fun h ↦ hne (Opens.coe_eq_empty.1 h))
  have hbase' : ∀ U ∈ insert ⊥ B, P U := by
    rintro U (rfl | hU)
    · exact hbot
    rcases (U : Set X).eq_empty_or_nonempty with h | h
    · rwa [Opens.coe_eq_empty.1 h]
    · exact hbase U hU h
  let F (U : Opens X) : Prop :=
    ∃ s : Finset (Opens X), (∀ V ∈ s, V ∈ insert ⊥ B) ∧ s.sup id = U
  have hFP {U : Opens X} (hU : F U) : P U := by
    obtain ⟨s, hs, rfl⟩ := hU
    exact finset_sup_of_inf_closed P hB'_inf
      hbot hbase' hsup s hs
  have hF_inf : InfClosed {U | F U} := by
    rintro U ⟨s, hs, rfl⟩ V ⟨t, ht, rfl⟩
    exact InfClosed.exists_finset_sup_inf hB'_inf hs ht
  -- Disjoint countable unions of finite basis unions still have the property.
  -- Their intersections have the same form, indexed by pairs of natural numbers.
  let D (U : Opens X) : Prop := ∃ s : ℕ → Opens X,
    Pairwise (fun i j ↦ Disjoint (s i) (s j)) ∧ (∀ n, F (s n)) ∧ iSup s = U
  have hDP {U : Opens X} (hU : D U) : P U := by
    obtain ⟨s, hs, hF, rfl⟩ := hU
    exact hdisjoint s hs (fun n ↦ hFP (hF n))
  have hD_inf : InfClosed {U | D U} := by
    rintro U ⟨s, hs, hFs, rfl⟩ V ⟨t, ht, hFt, rfl⟩
    exact hF_inf.exists_disjoint_iSup_inf hs ht hFs hFt
  -- Three disjoint families suffice for the shell cover. All intersections needed
  -- by the two binary Mayer–Vietoris steps are covered by hD_inf.
  intro U
  obtain ⟨s, hsB, hsdisj, hsU⟩ := hB'.exists_nat_cover_finite_sup U
  let A (r : ℕ) : Opens X := ⨆ n, (s (3 * n + r)).sup id
  have hDA (r : ℕ) : D (A r) := by
    refine ⟨fun n ↦ (s (3 * n + r)).sup id, ?_, fun n ↦ ⟨_, hsB _, rfl⟩, rfl⟩
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hsdisj _ _ (by omega)
    · exact (hsdisj _ _ (by omega)).symm
  have hcover : (A 0 ⊔ A 1) ⊔ A 2 = U := by
    rw [← hsU, ← iSup_mul_add_eq_iSup three_ne_zero, iSup_fin_three]; simp [A]
  rw [← hcover]
  apply hsup _ _ (hsup _ _ (hDP (hDA 0)) (hDP (hDA 1))
    (hDP (hD_inf (hDA 0) (hDA 1)))) (hDP (hDA 2))
  rw [inf_sup_right]
  exact hsup _ _ (hDP (hD_inf (hDA 0) (hDA 2)))
    (hDP (hD_inf (hDA 1) (hDA 2)))
    (hDP (hD_inf (hD_inf (hDA 0) (hDA 2)) (hD_inf (hDA 1) (hDA 2))))

/-- **Mayer–Vietoris induction below an open set.** Let `W` be an open set that is
second-countable, locally compact and Hausdorff as a subspace. A property of the opens contained
in `W` holds on all of them if it holds on the empty set and on the nonempty members contained in
`W` of a family `B` of opens that is a basis of the topology of `W` and contains the nonempty
binary intersections of its members contained in `W`, is preserved by binary unions of opens
contained in `W` when it holds on their intersection, and is preserved by countable disjoint
unions of opens contained in `W`. -/
theorem mayerVietoris_induction_le {X : Type*} [TopologicalSpace X] (W : Opens X) [T2Space W]
    [LocallyCompactSpace W] [SecondCountableTopology W] (P : Opens X → Prop)
    (B : Set (Opens X)) (hB : ∀ U ≤ W, ∀ x ∈ U, ∃ V ∈ B, x ∈ V ∧ V ≤ U)
    (hB_inf : ∀ U ∈ B, U ≤ W → ∀ V ∈ B, V ≤ W → ((U ⊓ V : Opens X) : Set X).Nonempty →
      U ⊓ V ∈ B)
    (hbot : P ⊥) (hbase : ∀ U ∈ B, U ≤ W → (U : Set X).Nonempty → P U)
    (hsup : ∀ U V, U ≤ W → V ≤ W → P U → P V → P (U ⊓ V) → P (U ⊔ V))
    (hdisjoint : ∀ s : ℕ → Opens X, (∀ n, s n ≤ W) → (∀ i j, i ≠ j → Disjoint (s i) (s j)) →
      (∀ n, P (s n)) → P (⨆ n, s n)) :
    ∀ U ≤ W, P U := by
  -- Transport the induction to the opens of the subspace `W`, through the image of the
  -- inclusion, which identifies them with the opens of `X` contained in `W`.
  let ι : Opens W → Opens X := fun V ↦
    ⟨Subtype.val '' (V : Set W), W.isOpen.isOpenMap_subtypeVal _ V.isOpen⟩
  let κ : Opens X → Opens W := Opens.comap ⟨Subtype.val, continuous_subtypeVal⟩
  have hι_coe (V : Opens W) : (ι V : Set X) = Subtype.val '' (V : Set W) := Opens.coe_mk
  have hικ (U : Opens X) (hU : U ≤ W) : ι (κ U) = U := by
    refine Opens.ext ?_
    rw [hι_coe, Opens.coe_comap, ContinuousMap.coe_mk, image_preimage_eq_inter_range,
      Subtype.range_coe_subtype]
    exact inter_eq_left.2 (SetLike.coe_subset_coe.2 hU)
  have hκι (V : Opens W) : κ (ι V) = V := by
    refine Opens.ext ?_
    rw [Opens.coe_comap, ContinuousMap.coe_mk, hι_coe]
    exact preimage_image_eq _ Subtype.val_injective
  have hιW (V : Opens W) : ι V ≤ W := by
    rw [← SetLike.coe_subset_coe, hι_coe]
    exact Subtype.coe_image_subset _ _
  have hι_inf (V V' : Opens W) : ι (V ⊓ V') = ι V ⊓ ι V' :=
    Opens.ext (image_inter Subtype.val_injective)
  have hι_sup (V V' : Opens W) : ι (V ⊔ V') = ι V ⊔ ι V' := Opens.ext (image_union _ _ _)
  have hι_bot : ι ⊥ = ⊥ := Opens.ext (image_empty _)
  have hι_iSup (s : ℕ → Opens W) : ι (⨆ n, s n) = ⨆ n, ι (s n) :=
    Opens.ext (by simp only [ι, Opens.coe_iSup, Opens.coe_mk, image_iUnion])
  have hι_disjoint {V V' : Opens W} (h : Disjoint V V') : Disjoint (ι V) (ι V') := by
    rw [disjoint_iff, ← hι_inf, disjoint_iff.1 h, hι_bot]
  have hι_nonempty {V : Opens W} (h : (V : Set W).Nonempty) : (ι V : Set X).Nonempty := by
    rw [hι_coe]
    exact h.image _
  have hbasis : Opens.IsBasis {V : Opens W | ι V ∈ B} := by
    refine Opens.isBasis_iff_nbhd.2 fun {V'} y hy ↦ ?_
    have hyV' : (y : X) ∈ ι V' := by
      rw [← SetLike.mem_coe, hι_coe]
      exact mem_image_of_mem _ hy
    obtain ⟨V, hVB, hyV, hVV'⟩ := hB (ι V') (hιW V') y hyV'
    refine ⟨κ V, ?_, Opens.mem_comap.2 hyV, (Opens.comap_mono _ hVV').trans_eq (hκι V')⟩
    rwa [Set.mem_ofPred_eq, hικ V (hVV'.trans (hιW V'))]
  intro U hU
  rw [← hικ U hU]
  refine mayerVietoris_induction (fun V ↦ P (ι V)) _ hbasis
    (fun V hV V' hV' h ↦ by
      simpa only [Set.mem_ofPred_eq, hι_inf] using
        hB_inf _ hV (hιW V) _ hV' (hιW V') (by simpa only [hι_inf] using hι_nonempty h))
    (by simpa only [hι_bot] using hbot) (fun V hV h ↦ hbase _ hV (hιW V) (hι_nonempty h)) ?_ ?_
    (κ U)
  · intro V V' hV hV' hVV'
    rw [hι_sup]
    exact hsup _ _ (hιW V) (hιW V') hV hV' (by rwa [← hι_inf])
  · intro s hs hPs
    rw [hι_iSup]
    exact hdisjoint _ (fun n ↦ hιW (s n)) (fun i j hij ↦ hι_disjoint (hs i j hij)) hPs

section Closed

variable {X : Type*} [TopologicalSpace X] {P : Set X → ℕ → Prop} {n : ℕ}

/-- **Mayer–Vietoris induction over finite unions of closed sets.** Let `P S k` be a property of
sets `S` and degrees `k`, such as the vanishing of the local homology `Hₖ(X, X ∖ S)`. Suppose that
above degree `n` it holds along the empty set and passes to `S ∪ T` in degree `k` from `S` and `T`
in degree `k` and `S ∩ T` in degree `k + 1`, for closed `S` and `T`. If `𝒢` is a family of closed
sets which is closed under binary intersections and along each of which `P` holds above degree
`n`, then `P` holds above degree `n` along every finite union of members of `𝒢`. -/
theorem mayerVietoris_induction_biUnion (hempty : ∀ k, n < k → P ∅ k)
    (hunion : ∀ S T : Set X, IsClosed S → IsClosed T → ∀ k, n < k → P S k → P T k →
      P (S ∩ T) (k + 1) → P (S ∪ T) k)
    {𝒢 : Set (Set X)} (hc : ∀ G ∈ 𝒢, IsClosed G) (hi : ∀ G ∈ 𝒢, ∀ G' ∈ 𝒢, G ∩ G' ∈ 𝒢)
    (hz : ∀ G ∈ 𝒢, ∀ k, n < k → P G k) {ι : Type*} (s : Finset ι) {G : ι → Set X}
    (hG : ∀ i ∈ s, G i ∈ 𝒢) {k : ℕ} (hk : n < k) :
    P (⋃ i ∈ s, G i) k := by
  classical
  induction s using Finset.induction_on generalizing G k with
  | empty => simpa using hempty k hk
  | insert b s _ ih =>
    have hb := hG b (Finset.mem_insert_self b s)
    have hs (i) (hi : i ∈ s) : G i ∈ 𝒢 := hG i (Finset.mem_insert_of_mem hi)
    rw [Finset.set_biUnion_insert]
    refine hunion _ _ (hc _ hb) (isClosed_biUnion_finset fun i hi ↦ hc _ (hs i hi)) k hk
      (hz _ hb k hk) (ih hs hk) ?_
    -- The intersection of `G b` with the union is the union of the intersections `G b ∩ G i`.
    rw [inter_iUnion₂]
    exact ih (G := fun i ↦ G b ∩ G i) (fun i hi' ↦ hi _ hb _ (hs i hi')) (by lia)

/-- **Mayer–Vietoris induction along compact sets is local.** Let `P` be a property of sets and
degrees as in `TauCeti.mayerVietoris_induction_biUnion`, in a Hausdorff space. Suppose every point
has a neighbourhood `U` such that `P` holds above degree `n` along every compact subset of `U`.
Then `P` holds above degree `n` along every compact set: a compact set is a finite union of compact
pieces, each in such a neighbourhood, and the intersection of two pieces again lies in one. -/
theorem mayerVietoris_induction_isCompact [T2Space X] (hempty : ∀ k, n < k → P ∅ k)
    (hunion : ∀ S T : Set X, IsClosed S → IsClosed T → ∀ k, n < k → P S k → P T k →
      P (S ∩ T) (k + 1) → P (S ∪ T) k)
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ B ⊆ U, IsCompact B → ∀ k, n < k → P B k)
    {A : Set X} (hA : IsCompact A) {k : ℕ} (hk : n < k) : P A k := by
  choose U hU hUz using h
  obtain ⟨t, -, hAt⟩ := hA.elim_nhds_subcover (fun x ↦ interior (U x))
    fun x _ ↦ interior_mem_nhds.2 (hU x)
  obtain ⟨K, hKc, hKU, rfl⟩ :=
    hA.finite_compact_cover t _ (fun _ _ ↦ isOpen_interior) hAt
  refine mayerVietoris_induction_biUnion hempty hunion
    (𝒢 := {B | IsCompact B ∧ ∃ x, B ⊆ U x})
    (fun B hB ↦ hB.1.isClosed) (fun B hB B' hB' ↦ ?_) (fun B hB ↦ ?_) t
    (fun x _ ↦ ⟨hKc x, x, (hKU x).trans interior_subset⟩) hk
  · obtain ⟨x, hx⟩ := hB.2
    exact ⟨hB.1.inter_right hB'.1.isClosed, x, inter_subset_left.trans hx⟩
  · obtain ⟨x, hx⟩ := hB.2
    exact hUz x B hx hB.1

/-- **Induction over a compact set along compact pieces.** Let `P` be a property of sets that
holds for the empty set and passes from compact sets `S` and `T` to `S ∪ T`. If every point of a
compact set `A` has a neighbourhood within `A` which is a compact subset of `A` with property `P`,
then `A` has property `P`. Unlike `IsCompact.induction_on`, `P` need not pass to subsets, and it is
only used along compact sets. -/
theorem _root_.IsCompact.induction_on_isCompact {A : Set X} (hA : IsCompact A) {P : Set X → Prop}
    (hempty : P ∅) (hunion : ∀ S T : Set X, IsCompact S → IsCompact T → P S → P T → P (S ∪ T))
    (hloc : ∀ x ∈ A, ∃ K ∈ 𝓝[A] x, K ⊆ A ∧ IsCompact K ∧ P K) : P A := by
  -- Induct over `A`: the part of `A` in `t` lies in a compact `K ⊆ A` with property `P`.
  obtain ⟨K, -, hAK, hKA, hK⟩ : ∃ K, IsCompact K ∧ A ∩ A ⊆ K ∧ K ⊆ A ∧ P K := by
    refine hA.induction_on (p := fun t ↦ ∃ K, IsCompact K ∧ t ∩ A ⊆ K ∧ K ⊆ A ∧ P K)
      ⟨∅, isCompact_empty, by simp, empty_subset _, hempty⟩
      (fun s t hst ⟨K, hKc, htK, hKA, hK⟩ ↦
        ⟨K, hKc, (inter_subset_inter_left _ hst).trans htK, hKA, hK⟩)
      (fun s t ⟨K, hKc, hsK, hKA, hK⟩ ⟨K', hK'c, htK', hK'A, hK'⟩ ↦
        ⟨K ∪ K', hKc.union hK'c, union_inter_distrib_right s t A ▸ union_subset_union hsK htK',
          union_subset hKA hK'A, hunion K K' hKc hK'c hK hK'⟩) fun x hx ↦ ?_
    obtain ⟨K, hK, hKA, hKc, hPK⟩ := hloc x hx
    exact ⟨K, hK, K, hKc, inter_subset_left, hKA, hPK⟩
  rwa [subset_antisymm hKA (inter_self A ▸ hAK)] at hK

end Closed

end TauCeti
