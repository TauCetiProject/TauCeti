/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.LinearAlgebra.Dimension.SubspaceRank
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Solid and complemented sets of rank `k`

Let `C` be a set in a topological vector space `E` over a field `𝕜`, typically a closed set
invariant under multiplication by scalars, such as a cone of rank `k`.

* `TauCeti.IsSolidOfRank 𝕜 C k`: some linear subspace `W` of dimension `k` has all its nonzero
  vectors in the interior of `C` (the set is *`k`-solid*).
* `TauCeti.IsComplementedOfRank 𝕜 C k`: some closed linear subspace `H` of codimension `k`
  (that is, with `E ⧸ H` of rank `k`) meets `C` only at `0` (the set is *complemented*).

The two notions bound the rank of `C` (`TauCeti.subspaceRank`) from both sides: a `k`-solid set
containing `0` has rank at least `k` (`TauCeti.IsSolidOfRank.le_subspaceRank`), a set
complemented of rank `k` has rank at most `k` (`TauCeti.IsComplementedOfRank.subspaceRank_le`),
and in finite dimension `n` a `k`-solid set leaves rank at most `n - k` to the closure of its
complement (`TauCeti.IsSolidOfRank.subspaceRank_closure_compl_le`), with equality when the set is
also complemented of rank `k` (`TauCeti.subspaceRank_closure_compl_eq`).

Complementedness is what makes a cone of rank `k` usable as a coordinate system: a set is
complemented of rank `k` exactly when some continuous linear surjection `Θ` onto a
`k`-dimensional space vanishes on `C` only at `0`
(`TauCeti.isComplementedOfRank_iff_exists_continuousLinearMap`), so `Θ` is injective on every set
whose differences lie in `C`. A `k`-dimensional subspace inside `C` is then an algebraic, hence
topological, complement of the kernel `H`
(`TauCeti.isCompl_of_subset_of_forall_mem_eq_zero`). In finite dimension `n`, the closure of the
complement of `C` is `(n - k)`-solid exactly when the closure of the interior of `C` is
complemented of rank `k` (`TauCeti.isSolidOfRank_closure_compl_iff`).

## References

* L. A. Sánchez, *Cones of rank 2 and the Poincaré–Bendixson property for a new class of
  monotone systems*, J. Differential Equations 246 (2009), 1978–1990, Definition 2.
* L. Feng, Y. Wang, J. Wu, *Semiflows "monotone with respect to high-rank cones" on a Banach
  space*, SIAM J. Math. Anal. 49 (2017); arXiv:1603.05129, §2.
-/

public section

open Module Set Submodule Filter Topology

namespace TauCeti

section DivisionRing

variable (𝕜 : Type*) {E F : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- A set `C` is *`k`-solid* when some linear subspace of dimension `k` has all its nonzero
vectors in the interior of `C`. -/
def IsSolidOfRank (C : Set E) (k : ℕ) : Prop :=
  ∃ W : Submodule 𝕜 E, Module.rank 𝕜 W = k ∧ (W : Set E) \ {0} ⊆ interior C

/-- A set `C` is *complemented of rank `k`* when some closed linear subspace `H` of codimension
`k`, that is with `E ⧸ H` of rank `k`, meets `C` only at `0`. -/
def IsComplementedOfRank (C : Set E) (k : ℕ) : Prop :=
  ∃ H : Submodule 𝕜 E, IsClosed (H : Set E) ∧ Module.rank 𝕜 (E ⧸ H) = k ∧ (H : Set E) ∩ C ⊆ {0}

variable {𝕜} {C D : Set E} {j k : ℕ}

/-- Unfolding of `TauCeti.IsSolidOfRank`. -/
theorem isSolidOfRank_iff :
    IsSolidOfRank 𝕜 C k ↔
      ∃ W : Submodule 𝕜 E, Module.rank 𝕜 W = k ∧ (W : Set E) \ {0} ⊆ interior C :=
  Iff.rfl

/-- Unfolding of `TauCeti.IsComplementedOfRank`. -/
theorem isComplementedOfRank_iff :
    IsComplementedOfRank 𝕜 C k ↔ ∃ H : Submodule 𝕜 E,
      IsClosed (H : Set E) ∧ Module.rank 𝕜 (E ⧸ H) = k ∧ (H : Set E) ∩ C ⊆ {0} :=
  Iff.rfl

/-- Every set is `0`-solid, witnessed by the zero subspace. -/
@[simp]
theorem isSolidOfRank_zero (C : Set E) : IsSolidOfRank 𝕜 C 0 :=
  ⟨⊥, by simp, by simp⟩

/-- Solidity is monotone in the set. -/
theorem IsSolidOfRank.mono (h : IsSolidOfRank 𝕜 C k) (hCD : C ⊆ D) : IsSolidOfRank 𝕜 D k :=
  let ⟨W, hW, hWC⟩ := h
  ⟨W, hW, hWC.trans (interior_mono hCD)⟩

/-- Solidity is antitone in the rank: a subspace of a `k`-dimensional subspace has every
dimension `j ≤ k`. -/
theorem IsSolidOfRank.of_le (h : IsSolidOfRank 𝕜 C k) (hjk : j ≤ k) : IsSolidOfRank 𝕜 C j := by
  obtain ⟨W, hW, hWC⟩ := h
  obtain ⟨V, hVW, hV⟩ :=
    Submodule.exists_le_rank_eq (M := W) (k := j) (by rw [hW]; exact_mod_cast hjk)
  exact ⟨V, hV, (sdiff_subset_sdiff_left (SetLike.coe_subset_coe.2 hVW)).trans hWC⟩

/-- Complementedness is antitone in the set. -/
theorem IsComplementedOfRank.mono (h : IsComplementedOfRank 𝕜 D k) (hCD : C ⊆ D) :
    IsComplementedOfRank 𝕜 C k :=
  let ⟨H, hH, hk, hHD⟩ := h
  ⟨H, hH, hk, (inter_subset_inter_right _ hCD).trans hHD⟩

/-- A set is complemented of rank `0` exactly when it lies in `{0}`: a closed subspace of
codimension `0` is the whole space. -/
@[simp]
theorem isComplementedOfRank_zero_iff : IsComplementedOfRank 𝕜 C 0 ↔ C ⊆ {0} := by
  refine ⟨fun ⟨H, _, hH, hHC⟩ ↦ ?_, fun hC ↦ ⟨⊤, isClosed_univ, by simp, by simpa using hC⟩⟩
  have : Subsingleton (E ⧸ H) := rank_zero_iff.1 (by exact_mod_cast hH)
  rwa [Submodule.Quotient.subsingleton_iff.1 this, top_coe, univ_inter] at hHC

/-- A `k`-solid set containing `0` contains a subspace of dimension `k`, so its rank is at
least `k`. -/
theorem IsSolidOfRank.le_subspaceRank (h : IsSolidOfRank 𝕜 C k) (h0 : (0 : E) ∈ C) :
    (k : Cardinal) ≤ subspaceRank 𝕜 C := by
  obtain ⟨W, hW, hWC⟩ := h
  refine hW ▸ rank_le_subspaceRank fun v hv ↦ ?_
  by_cases hv0 : v = 0
  · exact hv0 ▸ h0
  · exact interior_subset (hWC ⟨hv, hv0⟩)

/-- A `k`-solid set with `k ≠ 0` has nonempty interior. -/
theorem IsSolidOfRank.interior_nonempty (h : IsSolidOfRank 𝕜 C k) (hk : k ≠ 0) :
    (interior C).Nonempty := by
  obtain ⟨W, hW, hWC⟩ := h
  have : W ≠ ⊥ := by
    rintro rfl
    simp [eq_comm (a := (0 : Cardinal)), hk] at hW
  obtain ⟨v, hv, hv0⟩ := W.ne_bot_iff.1 this
  exact ⟨v, hWC ⟨hv, hv0⟩⟩

/-- A set complemented of rank `k` has rank at most `k`: a subspace inside it meets the
complementing subspace `H` only at `0`, so it embeds in `E ⧸ H`. -/
theorem IsComplementedOfRank.subspaceRank_le (h : IsComplementedOfRank 𝕜 C k) :
    subspaceRank 𝕜 C ≤ k := by
  obtain ⟨H, -, hk, hHC⟩ := h
  refine subspaceRank_le_iff.2 fun W hWC ↦ hk ▸ ?_
  refine LinearMap.rank_le_of_injective (H.mkQ ∘ₗ W.subtype) fun x y hxy ↦ ?_
  rw [← sub_eq_zero] at hxy ⊢
  rw [← map_sub, LinearMap.comp_apply, mkQ_apply, Quotient.mk_eq_zero] at hxy
  exact Subtype.ext (hHC ⟨hxy, hWC (x - y).property⟩)

omit [TopologicalSpace E] in
/-- If a subspace `W` lies in `C`, a subspace `H` meets `C` only at `0`, and the dimension of
`W` is the finite codimension of `H`, then `W` and `H` are complementary. When `H` is closed,
they are then topological complements
(`Submodule.IsCompl.isTopCompl_of_finiteDimensional_quotient`). -/
theorem isCompl_of_subset_of_forall_mem_eq_zero {W H : Submodule 𝕜 E}
    [FiniteDimensional 𝕜 (E ⧸ H)] (hWH : finrank 𝕜 W = finrank 𝕜 (E ⧸ H))
    (hWC : (W : Set E) ⊆ C) (hHC : (H : Set E) ∩ C ⊆ {0}) : IsCompl W H := by
  have hdisj : Disjoint W H :=
    disjoint_def.2 fun v hvW hvH ↦ hHC ⟨hvH, hWC hvW⟩
  let φ : W →ₗ[𝕜] E ⧸ H := H.mkQ ∘ₗ W.subtype
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, ker_mkQ, ← disjoint_iff_comap_eq_bot]
    exact hdisj
  have : FiniteDimensional 𝕜 W := Module.Finite.of_injective φ hφ
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hWH).1 hφ
  refine ⟨hdisj, codisjoint_iff.2 ?_⟩
  rw [sup_comm, ← map_mkQ_eq_top, ← range_subtype W, ← LinearMap.range_comp,
    LinearMap.range_eq_top]
  exact hsurj

/-- In finite dimension `n`, if `C` is `k`-solid, the closure of its complement has rank at most
`n - k`: a subspace of it meets the `k`-dimensional subspace `W` only at `0`, because the nonzero
vectors of `W` lie in the interior of `C`. -/
theorem IsSolidOfRank.subspaceRank_closure_compl_le [FiniteDimensional 𝕜 E]
    (h : IsSolidOfRank 𝕜 C k) : subspaceRank 𝕜 (closure Cᶜ) ≤ (finrank 𝕜 E - k : ℕ) := by
  obtain ⟨W, hW, hWC⟩ := h
  rw [← finrank_eq_rank, Nat.cast_inj] at hW
  refine subspaceRank_le_iff.2 fun V hV ↦ ?_
  have hdisj : Disjoint V W := disjoint_def.2 fun v hvV hvW ↦ by
    by_contra hv0
    exact (closure_compl (s := C) ▸ hV hvV) (hWC ⟨hvW, hv0⟩)
  have := Submodule.finrank_add_finrank_le_of_disjoint hdisj
  rw [← finrank_eq_rank]
  exact_mod_cast (by omega : finrank 𝕜 V ≤ finrank 𝕜 E - k)

end DivisionRing

section ContinuousLinearEquiv

variable {𝕜 : Type*} {E F : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {C : Set E} {k : ℕ}

/-- The image of a `k`-solid set under a continuous linear equivalence is `k`-solid. -/
theorem IsSolidOfRank.image (h : IsSolidOfRank 𝕜 C k) (e : E ≃L[𝕜] F) :
    IsSolidOfRank 𝕜 (e '' C) k := by
  obtain ⟨W, hW, hWC⟩ := h
  refine ⟨W.map (e : E →ₗ[𝕜] F), ?_, ?_⟩
  · have := (e.toLinearEquiv.submoduleMap W).lift_rank_eq
    rw [hW, Cardinal.lift_natCast] at this
    exact Cardinal.lift_eq_nat_iff.1 this.symm
  · refine Subset.trans ?_ (e.toHomeomorph.isOpenMap.image_interior_subset C)
    rintro _ ⟨⟨v, hv, rfl⟩, hv0⟩
    refine ⟨v, hWC ⟨hv, fun h ↦ hv0 ?_⟩, rfl⟩
    rw [mem_singleton_iff.1 h, map_zero]
    rfl

/-- The image of a set complemented of rank `k` under a continuous linear equivalence is
complemented of rank `k`. -/
theorem IsComplementedOfRank.image (h : IsComplementedOfRank 𝕜 C k) (e : E ≃L[𝕜] F) :
    IsComplementedOfRank 𝕜 (e '' C) k := by
  obtain ⟨H, hH, hk, hHC⟩ := h
  refine ⟨H.map (e : E →ₗ[𝕜] F), ?_, ?_, ?_⟩
  · rw [map_coe]
    exact e.toHomeomorph.isClosedMap _ hH
  · have := (Quotient.equiv H _ e.toLinearEquiv rfl).lift_rank_eq
    rw [hk, Cardinal.lift_natCast] at this
    exact Cardinal.lift_eq_nat_iff.1 this.symm
  · rintro _ ⟨⟨v, hv, rfl⟩, ⟨w, hw, hwv⟩⟩
    obtain rfl := e.injective hwv
    simpa using hHC ⟨hv, hw⟩

/-- Solidity is invariant under continuous linear equivalences. -/
@[simp]
theorem _root_.ContinuousLinearEquiv.isSolidOfRank_image_iff (e : E ≃L[𝕜] F) :
    IsSolidOfRank 𝕜 (e '' C) k ↔ IsSolidOfRank 𝕜 C k :=
  ⟨fun h ↦ by simpa using h.image e.symm, fun h ↦ h.image e⟩

/-- Complementedness is invariant under continuous linear equivalences. -/
@[simp]
theorem _root_.ContinuousLinearEquiv.isComplementedOfRank_image_iff (e : E ≃L[𝕜] F) :
    IsComplementedOfRank 𝕜 (e '' C) k ↔ IsComplementedOfRank 𝕜 C k :=
  ⟨fun h ↦ by simpa using h.image e.symm, fun h ↦ h.image e⟩

end ContinuousLinearEquiv

section NormedField

variable {𝕜 : Type*} {E : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] {C D : Set E} {j k : ℕ}

/-- In finite dimension `n`, a set that is both `k`-solid and complemented of rank `k` leaves
rank exactly `n - k` to the closure of its complement: the complementing subspace, of dimension
`n - k`, lies in it. -/
theorem subspaceRank_closure_compl_eq [FiniteDimensional 𝕜 E] (hs : IsSolidOfRank 𝕜 C k)
    (hc : IsComplementedOfRank 𝕜 C k) :
    subspaceRank 𝕜 (closure Cᶜ) = (finrank 𝕜 E - k : ℕ) := by
  refine hs.subspaceRank_closure_compl_le.antisymm ?_
  obtain ⟨H, -, hk, hHC⟩ := hc
  rw [← finrank_eq_rank, Nat.cast_inj] at hk
  have hH : finrank 𝕜 H = finrank 𝕜 E - k := by
    have := H.finrank_quotient_add_finrank
    omega
  -- Every nonzero vector of `H` lies outside `C`; `0` is a limit of such vectors unless
  -- `H = ⊥`, in which case the bound is trivial.
  rcases subsingleton_or_nontrivial H with hHs | hHn
  · rw [← hH, finrank_zero_of_subsingleton, Nat.cast_zero]
    exact zero_le
  have hHcl : (H : Set E) ⊆ closure Cᶜ := by
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0
      have := Module.punctured_nhds_neBot 𝕜 H 0
      have ht : Tendsto (Subtype.val : H → E) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (continuous_subtypeVal.tendsto (0 : H)).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with w hw hwC
      exact hw (Subtype.ext (hHC ⟨w.property, hwC⟩))
    · exact subset_closure fun hvC ↦ hv0 (hHC ⟨hv, hvC⟩)
  rw [← hH, finrank_eq_rank]
  exact rank_le_subspaceRank hHcl

variable [CompleteSpace 𝕜]

/-- In finite dimension, complementedness is monotone in the rank up to the dimension of the
space: the complementing subspace can be shrunk to any smaller dimension, and every subspace is
closed. -/
theorem IsComplementedOfRank.of_le [T2Space E] [FiniteDimensional 𝕜 E]
    (h : IsComplementedOfRank 𝕜 C j) (hjk : j ≤ k) (hk : k ≤ finrank 𝕜 E) :
    IsComplementedOfRank 𝕜 C k := by
  obtain ⟨H, -, hj, hHC⟩ := h
  rw [← finrank_eq_rank, Nat.cast_inj] at hj
  have hHj := H.finrank_quotient_add_finrank
  obtain ⟨H', hH'H, hH'⟩ := Submodule.exists_le_rank_eq (M := H) (k := finrank 𝕜 E - k)
    (by rw [← finrank_eq_rank]; exact_mod_cast (by omega : finrank 𝕜 E - k ≤ finrank 𝕜 H))
  rw [← finrank_eq_rank, Nat.cast_inj] at hH'
  refine ⟨H', H'.isClosed_of_finiteDimensional, ?_, ?_⟩
  · have := H'.finrank_quotient_add_finrank
    rw [← finrank_eq_rank, Nat.cast_inj]
    omega
  · exact (inter_subset_inter_left _ (SetLike.coe_subset_coe.2 hH'H)).trans hHC

/-- A set is complemented of rank `k` exactly when some continuous linear surjection `Θ` onto a
given `k`-dimensional Hausdorff topological vector space `F` vanishes on `C` only at `0`. The
complementing subspace is the kernel of `Θ`, and `Θ` is the quotient map by it followed by a
linear isomorphism. For a real normed space one may take `F = EuclideanSpace ℝ (Fin k)`. -/
theorem isComplementedOfRank_iff_exists_continuousLinearMap {F : Type*} [AddCommGroup F]
    [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [T2Space F]
    [FiniteDimensional 𝕜 F] (hF : finrank 𝕜 F = k) :
    IsComplementedOfRank 𝕜 C k ↔
      ∃ Θ : E →L[𝕜] F, Function.Surjective Θ ∧ ∀ v ∈ C, Θ v = 0 → v = 0 := by
  constructor
  · rintro ⟨H, hH, hk, hHC⟩
    have : IsClosed (H : Set E) := hH
    have : FiniteDimensional 𝕜 (E ⧸ H) := rank_lt_aleph0_iff.1 (hk ▸ Cardinal.natCast_lt_aleph0)
    let e : (E ⧸ H) ≃L[𝕜] F :=
      ContinuousLinearEquiv.ofFinrankEq (by rw [hF]; exact finrank_eq_of_rank_eq hk)
    refine ⟨e.toContinuousLinearMap ∘L H.mkQL, e.surjective.comp H.mkQ_surjective,
      fun v hvC hv ↦ hHC ⟨?_, hvC⟩⟩
    simpa [← Quotient.mk_eq_zero] using hv
  · rintro ⟨Θ, hΘ, hΘC⟩
    refine ⟨LinearMap.ker (Θ : E →ₗ[𝕜] F), Θ.isClosed_ker, ?_,
      fun v ⟨hv, hvC⟩ ↦ hΘC v hvC hv⟩
    have := (LinearMap.quotKerEquivOfSurjective (Θ : E →ₗ[𝕜] F) hΘ).lift_rank_eq
    have hFk : Module.rank 𝕜 F = k := by rw [← finrank_eq_rank, hF]
    rw [hFk, Cardinal.lift_natCast] at this
    exact Cardinal.lift_eq_nat_iff.1 this

/-- In finite dimension `n` and for `k ≤ n`, the complement of a set `D` is `(n - k)`-solid
exactly when the closure of `D` is complemented of rank `k`: a subspace of dimension `n - k` has
its nonzero vectors in the interior of `Dᶜ` exactly when it meets `closure D` only at `0`. -/
theorem isSolidOfRank_compl_iff [T2Space E] [FiniteDimensional 𝕜 E] (hk : k ≤ finrank 𝕜 E) :
    IsSolidOfRank 𝕜 Dᶜ (finrank 𝕜 E - k) ↔ IsComplementedOfRank 𝕜 (closure D) k := by
  have hset (H : Submodule 𝕜 E) :
      (H : Set E) \ {0} ⊆ interior Dᶜ ↔ (H : Set E) ∩ closure D ⊆ {0} := by
    rw [interior_compl]
    exact ⟨fun h v ⟨hv, hvD⟩ ↦ by_contra fun hv0 ↦ h ⟨hv, hv0⟩ hvD,
      fun h v ⟨hv, hv0⟩ hvD ↦ hv0 (h ⟨hv, hvD⟩)⟩
  have hrank (H : Submodule 𝕜 E) :
      Module.rank 𝕜 H = (finrank 𝕜 E - k : ℕ) ↔ Module.rank 𝕜 (E ⧸ H) = k := by
    have := H.finrank_quotient_add_finrank
    rw [← finrank_eq_rank, ← finrank_eq_rank, Nat.cast_inj, Nat.cast_inj]
    omega
  exact ⟨fun ⟨H, hH, hHD⟩ ↦ ⟨H, H.isClosed_of_finiteDimensional, (hrank H).1 hH, (hset H).1 hHD⟩,
    fun ⟨H, _, hH, hHD⟩ ↦ ⟨H, (hrank H).2 hH, (hset H).2 hHD⟩⟩

/-- In finite dimension `n` and for `k ≤ n`, the complementary cone `closure Cᶜ` is
`(n - k)`-solid exactly when the closure of the interior of `C` is complemented of rank `k`. -/
theorem isSolidOfRank_closure_compl_iff [T2Space E] [FiniteDimensional 𝕜 E]
    (hk : k ≤ finrank 𝕜 E) :
    IsSolidOfRank 𝕜 (closure Cᶜ) (finrank 𝕜 E - k) ↔
      IsComplementedOfRank 𝕜 (closure (interior C)) k := by
  rw [closure_compl, isSolidOfRank_compl_iff hk]

end NormedField

end TauCeti
