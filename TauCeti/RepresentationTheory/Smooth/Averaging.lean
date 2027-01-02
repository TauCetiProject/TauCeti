/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.RepresentationTheory.Coinvariants
public import TauCeti.RepresentationTheory.RelativeNorm
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Group.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
public import TauCeti.RepresentationTheory.Invariants
import TauCeti.Algebra.Module.NatInt
import TauCeti.GroupTheory.Coset.Card
import TauCeti.RepresentationTheory.Coinvariants.Restriction

/-!
# The averaging projector onto the invariants of a compact group

Let `K` be a compact group with separately continuous multiplication, `A` a commutative ring in
which `K` has invertible pro-order (`TauCeti.HasUnitProOrder A K`: every open subgroup has index
invertible in `A`), and `σ` a smooth representation of `K` on an `A`-module `V`. Every vector `v`
has an open stabilizer, hence a finite orbit, and the **averaging projector**
`Representation.smoothAverage σ hK` sends `v` to the barycentre `|K v|⁻¹ • ∑_{w ∈ K v} w` of its
orbit. For every open subgroup `H` fixing `v` it is given by the familiar formula
`[K : H]⁻¹ • ∑_{q ∈ K ⧸ H} σ q v`, so it agrees with the average over any finite quotient through
which `v` sees the action, and with Mathlib's `Representation.averageMap` for a finite discrete
group.

For a locally profinite group `G`, a smooth representation `ρ` and a compact open subgroup `U`
of invertible pro-order, `smoothAverage (ρ.comp U.subtype) hU` is the projector `e_U` of
Bernstein's notes onto `V^U`.

## Main definitions

* `Representation.smoothAverage σ hK`: the averaging projector `e_K : V →ₗ[A] V`.
* `Representation.coinvariantsEquivInvariants σ hK`: the equivalence from the coinvariants `V_K` to
  the invariants `V^K` induced by `e_K`.

## Main results

* `Representation.exists_le_mem_invariants`: every vector of a smooth representation is fixed by an
  arbitrarily small compact open subgroup of invertible pro-order, if these form a basis at `1`.
* `Representation.smoothAverage_apply_of_le`, `Representation.smoothAverage_apply_eq_relNorm`:
  `e_K v = [K : H]⁻¹ • ∑_{q ∈ K ⧸ H} σ q v = [K : H]⁻¹ • relNorm σ H v` for every open subgroup `H`
  fixing `v`.
* `Representation.isProj_smoothAverage`, `Representation.range_smoothAverage`: `e_K` is a
  projection onto the invariants `V^K`, and it is idempotent
  (`Representation.smoothAverage_smoothAverage`, `Representation.smoothAverage_comp_smoothAverage`).
* `Representation.smoothAverage_apply_apply`, `Representation.apply_smoothAverage_apply`:
  `e_K (σ k v) = e_K v` and `σ k (e_K v) = e_K v`, also as identities of linear maps
  (`Representation.smoothAverage_comp`, `Representation.comp_smoothAverage`).
* `Representation.ker_smoothAverage`: the kernel of `e_K` is the span of the vectors `σ k x - x`.
* `Representation.coinvariantsMk_smoothAverage`: averaging over a compact subgroup `U ≤ N` does
  not change the class of a vector in the coinvariants of `N`.
* `Representation.relNorm_apply_eq_zero_of_mem_coinvariantsKer`: so a vector of that span fixed by
  a subgroup `H` of finite index has zero relative norm over `H`;
  `Representation.relNorm_comp_subtype_apply_eq_zero_of_mem_coinvariantsKer` is the case of a
  compact subgroup of a larger group.
* `Representation.exists_isOpen_forall_relNorm_eq_zero`: whether or not the group is compact, a
  vector of that span has zero relative norm over every small enough subgroup of finite index.
* `Representation.IntertwiningMap.map_smoothAverage`: `e_K` commutes with intertwining maps, in
  particular with every linear endomorphism commuting with the action
  (`Representation.commute_smoothAverage`).
* `Representation.map_smoothAverage_congr`: linear maps that agree on the orbit of `v` agree at the
  average of `v`.
* `Representation.map_smoothAverage_of_forall_apply_eq`: a linear map constant on the orbit of `v`
  does not see the average of `v`.
* `Representation.map_smoothAverage_of_surjective`: averages over `K` and `K'` correspond under a
  linear map that is equivariant along a surjection `K → K'`.
* `Representation.map_smoothAverage_eq_smul_of_support`: the value of a linear map `φ` at the
  average of `v`, if the function `k ↦ φ (σ k v)` is equal to `φ v` on a subgroup `M` and vanishes
  outside `M H`, for an open subgroup `H` fixing `v`.
* `Representation.linearMap_ext_of_invariants`: linear maps constant on orbits are determined by
  their values on `V^K`.
* `Representation.map_apply_smoothAverage_of_factor`: for a `C`-invariant linear map `φ`, `e_C`
  drops out of `φ (ρ t (e_C v))` whenever every `c ∈ C` factors as `a * b` with `t a t⁻¹ ∈ C` and
  `ρ b v = v`.
* `Representation.map_smoothAverage_apply_of_exists_eq_mul`: for a compact subgroup
  `C ⊆ N φ(φ⁻¹(C)) L`, a linear map that kills the vectors `ρ n y - y`, `n ∈ N`, takes the same
  value at `v` and at `e_C v` if `L` fixes `v` and `φ⁻¹(C)` does not change its value at `v`.
* `Representation.exists_openSubgroup_forall_apply_eq_self_of_mem_smoothVectors`: a smooth vector is
  fixed by a compact open subgroup of invertible pro-order, as soon as one such subgroup exists.
* `Representation.isSelfAdjoint_smoothAverage`: `e_K` is self-adjoint
  (`LinearMap.IsSelfAdjoint`) for every `σ`-invariant sesquilinear form.
* `Representation.IntertwiningMap.invariantsMap_surjective`: a surjective intertwining map out of
  a smooth representation is surjective on `K`-invariants, so `K`-invariants are exact.
* `Representation.smoothAverage_smoothAverage_comp_hom`,
  `Representation.smoothAverage_comp_hom_smoothAverage`: for a homomorphism `ψ : K' → K` of compact
  groups of invertible pro-order such that `σ.comp ψ` is smooth, for instance a continuous one or
  the inclusion of a subgroup, averaging over `K'` before or after averaging over `K` changes
  nothing. As identities of linear maps they are
  `Representation.smoothAverage_comp_smoothAverage_comp_hom` and
  `Representation.smoothAverage_comp_hom_comp_smoothAverage`; for a subgroup `H` these say
  `e_K e_H = e_H e_K = e_K`. For compact subgroups `C ≤ C'` of any group they are
  `Representation.smoothAverage_smoothAverage_of_ge` and
  `Representation.smoothAverage_smoothAverage_of_le`.
* `Representation.smoothAverage_eq_averageMap`: for a finite group of invertible order (with any
  topology for which `σ` is smooth), `e_K` is Mathlib's `Representation.averageMap`.
* `Representation.smoothAverage_apply_comm_of_mem_normalizer`,
  `Representation.smoothAverage_apply_comm_of_normal`: `e_C` commutes with `ρ g` whenever `g`
  normalizes `C` (in particular when `C` is normal).
* `Convex.smoothAverage_mem`: over a linearly ordered field, the average of a vector lies in every
  convex set containing its orbit. `PointedCone.smoothAverage_mem` is the version for cones over a
  linearly ordered commutative ring.
* `Representation.apply_eq_zero_of_apply_smoothAverage_eq_zero`: over a linearly ordered field, a
  linear form which is nonnegative on the orbit of `v` and vanishes on the average of `v` vanishes
  on `v`.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §2.1, p. 11, and Proposition 6(1), p. 14.

`Representation.map_smoothAverage_of_forall_apply_eq` and
`Representation.isSelfAdjoint_smoothAverage` are adapted from grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
`src/Lib/Adelic/Hecke/ClassSums.lean` (`New.IsUnitary.compactMean_adjoint`).
`Representation.map_apply_smoothAverage_of_factor` is adapted from grh-lean
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), `src/Lib/LocalGL/Iwahori/SortedExponents.lean`
(averaging-invariance step in `New.IsExponent.exists_sorted`).
-/

public section

open Set

namespace Representation

variable {A K V W : Type*} [CommRing A] [Group K] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- A smooth vector is fixed by a compact open subgroup of invertible pro-order, as soon as one
compact open subgroup of invertible pro-order exists. -/
theorem exists_openSubgroup_forall_apply_eq_self_of_mem_smoothVectors {A G V : Type*} [Semiring A]
    [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] [AddCommMonoid V] [Module A V]
    (ρ : Representation A G V) {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
    (hA : TauCeti.HasUnitProOrder A U₀) {v : V} (hv : v ∈ ρ.smoothVectors) :
    ∃ (K : OpenSubgroup G) (_ : IsCompact (K : Set G)), TauCeti.HasUnitProOrder A K ∧
      ∀ k ∈ K, ρ k v = v :=
  have ⟨W, hW⟩ := mem_smoothVectors_iff_exists_openSubgroup.1 hv
  ⟨U₀ ⊓ W, hU₀.inter_right W.isClosed, hA.mono_openSubgroup hU₀ inf_le_left,
    fun _ hk ↦ mem_stabilizer.1 (hW (OpenSubgroup.mem_inf.1 hk).2)⟩

/-- **Every vector of a smooth representation has a level.** If the compact open subgroups of
invertible pro-order form a basis at `1`, then each vector of a smooth representation is fixed by
one of them, and this subgroup can be taken inside a given open subgroup `U`. -/
theorem exists_le_mem_invariants {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module A V] (ρ : Representation A G V) [ρ.IsSmooth]
    (hG : TauCeti.HasCofinalUnitProOrder A G) (U : OpenSubgroup G) (v : V) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ TauCeti.HasUnitProOrder A K ∧ K ≤ U ∧
      v ∈ invariants (ρ.comp (K : Subgroup G).subtype) := by
  obtain ⟨K, hKc, hKu, hK⟩ := hG.exists_le (U ⊓ ⟨ρ.stabilizer v, IsSmooth.isOpen_stabilizer v⟩)
  exact ⟨K, hKc, hKu, hK.trans inf_le_left, fun k ↦ mem_stabilizer.1 (hK k.property).2⟩

/-- A vector in the span of the vectors `σ c w - w` has zero relative norm over every sufficiently
small subgroup of finite index, for a smooth representation `σ`. The group need not be compact, and
the index need not be invertible. -/
theorem exists_isOpen_forall_relNorm_eq_zero {C : Type*} [Group C] [TopologicalSpace C]
    (σ : Representation A C V) [IsSmooth σ] {v : V} (hv : v ∈ Coinvariants.ker σ) :
    ∃ T : Subgroup C, IsOpen (T : Set C) ∧
      ∀ T' ≤ T, ∀ [Fintype (C ⧸ T')], relNorm σ T' v = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨c, w⟩, rfl⟩ := hx
    refine ⟨stabilizer σ (σ c w) ⊓ stabilizer σ w,
      (IsSmooth.isOpen_stabilizer _).inter (IsSmooth.isOpen_stabilizer _), fun T' hT' _ ↦ ?_⟩
    rw [map_sub, sub_eq_zero]
    exact relNorm_self_apply σ (fun t ↦ mem_stabilizer.1 (hT' t.property).2)
      fun t ↦ mem_stabilizer.1 (hT' t.property).1
  | zero => exact ⟨⊤, isOpen_univ, fun _ _ _ ↦ map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨S, hS, hSx⟩ := hx
    obtain ⟨T, hT, hTy⟩ := hy
    refine ⟨S ⊓ T, hS.inter hT, fun T' hT' _ ↦ ?_⟩
    rw [map_add, hSx T' (hT'.trans inf_le_left), hTy T' (hT'.trans inf_le_right), add_zero]
  | smul r x _ hx =>
    obtain ⟨T, hT, hTx⟩ := hx
    exact ⟨T, hT, fun T' hT' _ ↦ by rw [map_smul, hTx T' hT', smul_zero]⟩

section Compact

variable [TopologicalSpace K] [SeparatelyContinuousMul K] [CompactSpace K]
  (σ : Representation A K V) [IsSmooth σ] (hK : TauCeti.HasUnitProOrder A K)

omit [IsSmooth σ] in
include hK in
/-- The barycentre of the orbit of `v` is given by the averaging formula over the cosets of any open
subgroup fixing `v`. -/
private theorem orbitAverage_eq {H : Subgroup K} (hH : IsOpen (H : Set K)) {v : V}
    (hv : H ≤ σ.stabilizer v) :
    Ring.inverse (Nat.card (range fun k : K ↦ σ k v) : A) • ∑ᶠ w ∈ range fun k : K ↦ σ k v, w =
      Ring.inverse (H.index : A) • ∑ᶠ q : K ⧸ H, σ q.out v := by
  have := H.quotient_finite_of_isOpen hH
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (σ.stabilizer v).FiniteIndex := Subgroup.finiteIndex_of_le hv
  rw [natCard_range_eq_index_stabilizer, finsum_mem_range_eq_finsum_out, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, ← relNorm_apply, ← relNorm_apply,
    inverse_index_smul_relNorm_apply_of_le σ hv (hK.isUnit_index hH) fun h ↦
      mem_stabilizer.1 h.property]

/-- **The averaging projector** of a smooth representation of a compact group whose pro-order is
invertible in `A`: it sends `v` to the barycentre `|K v|⁻¹ • ∑_{w ∈ K v} w` of its orbit, which
is finite since the stabilizer of `v` is open. -/
noncomputable def smoothAverage : V →ₗ[A] V where
  toFun v :=
    Ring.inverse (Nat.card (range fun k : K ↦ σ k v) : A) • ∑ᶠ w ∈ range fun k : K ↦ σ k v, w
  map_add' v w := by
    have hH := (IsSmooth.isOpen_stabilizer (ρ := σ) v).inter
      (IsSmooth.isOpen_stabilizer (ρ := σ) w)
    let H := σ.stabilizer v ⊓ σ.stabilizer w
    have := H.quotient_finite_of_isOpen hH
    have hv : H ≤ σ.stabilizer v := inf_le_left
    have hw : H ≤ σ.stabilizer w := inf_le_right
    rw [orbitAverage_eq σ hK hH hv, orbitAverage_eq σ hK hH hw,
      orbitAverage_eq σ hK hH (H := H) (σ.le_stabilizer_add v w),
      ← smul_add, ← finsum_add_distrib (toFinite _) (toFinite _)]
    simp only [map_add]
  map_smul' c v := by
    have hH := IsSmooth.isOpen_stabilizer (ρ := σ) v
    simp only [RingHom.id_apply]
    rw [orbitAverage_eq σ hK hH le_rfl, orbitAverage_eq σ hK hH (σ.le_stabilizer_smul c v),
      smul_comm c]
    simp only [finsum_eq_sum_of_fintype, map_smul, Finset.smul_sum]

/-- The averaging projector sends `v` to the barycentre of its orbit. -/
theorem smoothAverage_apply (v : V) :
    σ.smoothAverage hK v =
      Ring.inverse (Nat.card (range fun k : K ↦ σ k v) : A) • ∑ᶠ w ∈ range fun k : K ↦ σ k v, w :=
  (rfl)

/-- **Independence of the subgroup.** For every open subgroup `H` fixing `v`, the average of `v` is
`[K : H]⁻¹ • ∑_{q ∈ K ⧸ H} σ q v`. -/
theorem smoothAverage_apply_of_le {H : Subgroup K} (hH : IsOpen (H : Set K)) {v : V}
    (hv : H ≤ σ.stabilizer v) :
    σ.smoothAverage hK v = Ring.inverse (H.index : A) • ∑ᶠ q : K ⧸ H, σ q.out v :=
  orbitAverage_eq σ hK hH hv

/-- The averaging projector in terms of the relative norm: for every open subgroup `H` fixing `v`,
`e_K v = [K : H]⁻¹ • relNorm σ H v`. -/
theorem smoothAverage_apply_eq_relNorm {H : Subgroup K} [Fintype (K ⧸ H)]
    (hH : IsOpen (H : Set K)) {v : V} (hv : H ≤ σ.stabilizer v) :
    σ.smoothAverage hK v = Ring.inverse (H.index : A) • relNorm σ H v := by
  rw [σ.smoothAverage_apply_of_le hK hH hv, finsum_eq_sum_of_fintype, relNorm_apply]

/-- The average of a vector is invariant. -/
theorem smoothAverage_apply_mem_invariants (v : V) : σ.smoothAverage hK v ∈ invariants σ := by
  intro k
  rw [σ.smoothAverage_apply_eq_relNorm hK (IsSmooth.isOpen_stabilizer v) le_rfl, map_smul,
    relNorm_apply_eq_self σ (fun h ↦ mem_stabilizer.1 h.property) k]

/-- The group acts trivially on the average of a vector. -/
@[simp]
theorem apply_smoothAverage_apply (k : K) (v : V) :
    σ k (σ.smoothAverage hK v) = σ.smoothAverage hK v :=
  σ.smoothAverage_apply_mem_invariants hK v k

/-- The averaging projector fixes the invariant vectors. -/
theorem smoothAverage_apply_of_mem_invariants {v : V} (hv : v ∈ invariants σ) :
    σ.smoothAverage hK v = v := by
  have hH := IsSmooth.isOpen_stabilizer (ρ := σ) v
  rw [σ.smoothAverage_apply_eq_relNorm hK hH le_rfl, relNorm_apply_of_forall_apply_eq σ hv,
    Ring.inverse_natCast_smul_nsmul (hK.isUnit_index hH)]

/-- The averaging projector is a projection onto the invariants. -/
theorem isProj_smoothAverage : LinearMap.IsProj (invariants σ) (σ.smoothAverage hK) :=
  ⟨σ.smoothAverage_apply_mem_invariants hK, fun _ ↦ σ.smoothAverage_apply_of_mem_invariants hK⟩

/-- The range of the averaging projector is the submodule of invariants. -/
@[simp]
theorem range_smoothAverage : LinearMap.range (σ.smoothAverage hK) = invariants σ :=
  (σ.isProj_smoothAverage hK).range

/-- The averaging projector is idempotent. -/
@[simp]
theorem smoothAverage_smoothAverage (v : V) :
    σ.smoothAverage hK (σ.smoothAverage hK v) = σ.smoothAverage hK v :=
  σ.smoothAverage_apply_of_mem_invariants hK (σ.smoothAverage_apply_mem_invariants hK v)

/-- The averaging projector is idempotent, as an identity of linear maps: `e_K ∘ e_K = e_K`. -/
@[simp]
theorem smoothAverage_comp_smoothAverage :
    σ.smoothAverage hK ∘ₗ σ.smoothAverage hK = σ.smoothAverage hK :=
  LinearMap.ext (σ.smoothAverage_smoothAverage hK)

/-- The averaging projector does not see the action: `v` and `σ k v` have the same orbit. -/
@[simp]
theorem smoothAverage_apply_apply (k : K) (v : V) :
    σ.smoothAverage hK (σ k v) = σ.smoothAverage hK v := by
  have : (range fun g : K ↦ σ g (σ k v)) = range fun g : K ↦ σ g v := by
    conv_rhs => rw [← (Equiv.mulRight k).surjective.range_comp]
    congr 1
    funext g
    simp only [Function.comp_apply, Equiv.coe_mulRight, map_mul, mul_apply_eq_comp]
  rw [smoothAverage_apply, smoothAverage_apply, this]

/-- The difference between the average of a vector and the vector lies in the span of the
vectors `σ k x - x`. -/
theorem smoothAverage_apply_sub_mem_ker (v : V) :
    σ.smoothAverage hK v - v ∈ Coinvariants.ker σ := by
  have hH := IsSmooth.isOpen_stabilizer (ρ := σ) v
  have h := Submodule.smul_mem _ (Ring.inverse ((σ.stabilizer v).index : A))
    (relNorm_sub_index_nsmul_mem (ρ := σ) (H := σ.stabilizer v) v)
  rwa [smul_sub, Ring.inverse_natCast_smul_nsmul (hK.isUnit_index hH),
    ← σ.smoothAverage_apply_eq_relNorm hK hH le_rfl] at h

/-- The kernel of the averaging projector is the span of the vectors `σ k x - x`. -/
@[simp]
theorem ker_smoothAverage : LinearMap.ker (σ.smoothAverage hK) = Coinvariants.ker σ := by
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.2 ?_)
  · simpa [LinearMap.mem_ker.1 hv] using
      Submodule.neg_mem _ (σ.smoothAverage_apply_sub_mem_ker hK v)
  · rintro _ ⟨⟨k, x⟩, rfl⟩
    simp

/-- **Averaging identifies coinvariants with invariants**: the averaging projector induces a linear
equivalence from the coinvariants `V_K` onto the invariants `V^K`. -/
noncomputable def coinvariantsEquivInvariants : Coinvariants σ ≃ₗ[A] invariants σ :=
  Submodule.quotientEquivOfIsCompl (Coinvariants.ker σ) (invariants σ) <| by
    simpa only [ker_smoothAverage] using (σ.isProj_smoothAverage hK).isCompl.symm

/-- The inverse equivalence sends an invariant vector to its class in the coinvariants. -/
@[simp]
theorem coinvariantsEquivInvariants_symm_apply (v : invariants σ) :
    (σ.coinvariantsEquivInvariants hK).symm v = Coinvariants.mk σ v :=
  -- `Coinvariants.mk σ` is by definition the quotient map by `Coinvariants.ker σ`.
  Submodule.quotientEquivOfIsCompl_symm_apply _ _ _ v

/-- The equivalence from coinvariants to invariants sends the class of `v` to its average. -/
@[simp]
theorem coe_coinvariantsEquivInvariants_mk (v : V) :
    (σ.coinvariantsEquivInvariants hK (Coinvariants.mk σ v) : V) = σ.smoothAverage hK v := by
  have h : Coinvariants.mk σ v = (σ.coinvariantsEquivInvariants hK).symm
      ⟨σ.smoothAverage hK v, σ.smoothAverage_apply_mem_invariants hK v⟩ := by
    rw [coinvariantsEquivInvariants_symm_apply, eq_comm, Coinvariants.mk_eq_iff]
    exact σ.smoothAverage_apply_sub_mem_ker hK v
  rw [h, LinearEquiv.apply_symm_apply]

include hK in
/-- A vector fixed by a subgroup `H` of finite index and lying in the span of the vectors
`σ k x - x` has zero relative norm over `H`: the relative norm is `[K : H]` times the average, which
vanishes. -/
theorem relNorm_apply_eq_zero_of_mem_coinvariantsKer {H : Subgroup K} [Fintype (K ⧸ H)] {v : V}
    (hvH : H ≤ σ.stabilizer v) (hv : v ∈ Coinvariants.ker σ) : relNorm σ H v = 0 := by
  have hS := IsSmooth.isOpen_stabilizer (ρ := σ) v
  have := Subgroup.quotient_finite_of_isOpen _ hS
  let := Fintype.ofFinite (K ⧸ σ.stabilizer v)
  rw [← ker_smoothAverage σ hK, LinearMap.mem_ker,
    σ.smoothAverage_apply_eq_relNorm hK hS le_rfl] at hv
  rw [relNorm_apply_eq_relIndex_nsmul_relNorm_apply σ hvH fun h ↦ mem_stabilizer.1 h.property,
    (hK.isUnit_index hS).ringInverse.smul_eq_zero.1 hv, smul_zero]

variable {σ} in
/-- **The averaging projector along a surjection.** A linear map `T` which is equivariant along a
surjection `e : K → K'` of compact groups, that is `T (σ k v) = ρ (e k) (T v)`, carries the average
over `K` to the average over `K'`. For `e` the identity this is
`Representation.IntertwiningMap.map_smoothAverage`; for `e` a conjugation it compares the averages
over conjugate subgroups. -/
theorem map_smoothAverage_of_surjective {K' : Type*} [Group K'] [TopologicalSpace K']
    [SeparatelyContinuousMul K'] [CompactSpace K'] {ρ : Representation A K' W}
    [IsSmooth ρ] (hK' : TauCeti.HasUnitProOrder A K') {e : K → K'} (he : Function.Surjective e)
    (T : V →ₗ[A] W) (hT : ∀ k v, T (σ k v) = ρ (e k) (T v)) (v : V) :
    T (σ.smoothAverage hK v) = ρ.smoothAverage hK' (T v) := by
  have hinv : T (σ.smoothAverage hK v) ∈ invariants ρ := fun k' ↦ by
    obtain ⟨k, rfl⟩ := he k'
    rw [← hT, apply_smoothAverage_apply]
  have hker : T (σ.smoothAverage hK v - v) ∈ Coinvariants.ker ρ :=
    σ.coinvariantsKer_map_le e T hT ⟨_, σ.smoothAverage_apply_sub_mem_ker hK v, rfl⟩
  rw [← ρ.ker_smoothAverage hK', LinearMap.mem_ker, map_sub, map_sub,
    ρ.smoothAverage_apply_of_mem_invariants hK' hinv, sub_eq_zero] at hker
  exact hker

/-- The averaging projector commutes with intertwining maps between smooth representations. -/
theorem IntertwiningMap.map_smoothAverage {ρ : Representation A K W} [IsSmooth ρ]
    (f : σ.IntertwiningMap ρ) (v : V) :
    f (σ.smoothAverage hK v) = ρ.smoothAverage hK (f v) :=
  map_smoothAverage_of_surjective hK hK Function.surjective_id f.toLinearMap f.isIntertwining v

/-- The averaging projector absorbs the action on the right, as an identity of linear maps:
`e_K ∘ σ k = e_K`. -/
@[simp]
theorem smoothAverage_comp (k : K) : σ.smoothAverage hK ∘ₗ σ k = σ.smoothAverage hK :=
  LinearMap.ext (σ.smoothAverage_apply_apply hK k)

/-- The averaging projector absorbs the action on the left, as an identity of linear maps:
`σ k ∘ e_K = e_K`. -/
@[simp]
theorem comp_smoothAverage (k : K) : σ k ∘ₗ σ.smoothAverage hK = σ.smoothAverage hK :=
  LinearMap.ext (σ.apply_smoothAverage_apply hK k)

/-- The averaging projector commutes with every linear endomorphism commuting with the action. -/
theorem commute_smoothAverage {f : Module.End A V} (hf : ∀ k, Commute f (σ k)) :
    Commute f (σ.smoothAverage hK) :=
  LinearMap.ext (IntertwiningMap.map_smoothAverage σ hK ⟨f, fun k ↦ (hf k).eq⟩)

variable {σ} in
include hK in
/-- **Invariants of invertible pro-order are exact on the right**: a surjective intertwining map
out of a smooth representation maps `V^K` onto `W^K`, since it commutes with the averaging
projector `e_K`. -/
theorem IntertwiningMap.invariantsMap_surjective {ρ : Representation A K W}
    (f : σ.IntertwiningMap ρ) (hf : Function.Surjective f) :
    Function.Surjective f.invariantsMap := by
  have := IsSmooth.of_surjective f hf
  rintro ⟨w, hw⟩
  obtain ⟨v, rfl⟩ := hf w
  refine ⟨⟨σ.smoothAverage hK v, σ.smoothAverage_apply_mem_invariants hK v⟩, Subtype.ext ?_⟩
  rw [coe_invariantsMap_apply, Subtype.coe_mk, Subtype.coe_mk, map_smoothAverage σ hK,
    ρ.smoothAverage_apply_of_mem_invariants hK hw]

/-- **Nested averages along a homomorphism** `ψ : K' → K` of compact groups of invertible pro-order.
If the pullback of `σ` along `ψ` is smooth, for instance if `ψ` is continuous, then averaging over
`K'` and then over `K` is averaging over `K`. -/
@[simp]
theorem smoothAverage_smoothAverage_comp_hom {K' : Type*} [Group K'] [TopologicalSpace K']
    [SeparatelyContinuousMul K'] [CompactSpace K'] (ψ : K' →* K) [IsSmooth (σ.comp ψ)]
    (hK' : TauCeti.HasUnitProOrder A K') (v : V) :
    σ.smoothAverage hK (smoothAverage (σ.comp ψ) hK' v) = σ.smoothAverage hK v := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, ker_smoothAverage]
  exact σ.coinvariantsKer_comp_le ψ (smoothAverage_apply_sub_mem_ker (σ.comp ψ) hK' v)

/-- **Nested averages along a homomorphism** `ψ : K' → K` of compact groups of invertible pro-order.
If the pullback of `σ` along `ψ` is smooth, for instance if `ψ` is continuous, then averaging over
`K` and then over `K'` is averaging over `K`. -/
@[simp]
theorem smoothAverage_comp_hom_smoothAverage {K' : Type*} [Group K'] [TopologicalSpace K']
    [SeparatelyContinuousMul K'] [CompactSpace K'] (ψ : K' →* K) [IsSmooth (σ.comp ψ)]
    (hK' : TauCeti.HasUnitProOrder A K') (v : V) :
    smoothAverage (σ.comp ψ) hK' (σ.smoothAverage hK v) = σ.smoothAverage hK v :=
  smoothAverage_apply_of_mem_invariants (σ.comp ψ) hK'
    fun k ↦ σ.smoothAverage_apply_mem_invariants hK v (ψ k)

/-- **Nested averages along a homomorphism** `ψ : K' → K`, as an identity of linear maps: averaging
over `K'` and then over `K` is averaging over `K`. -/
@[simp]
theorem smoothAverage_comp_smoothAverage_comp_hom {K' : Type*} [Group K'] [TopologicalSpace K']
    [SeparatelyContinuousMul K'] [CompactSpace K'] (ψ : K' →* K) [IsSmooth (σ.comp ψ)]
    (hK' : TauCeti.HasUnitProOrder A K') :
    σ.smoothAverage hK ∘ₗ smoothAverage (σ.comp ψ) hK' = σ.smoothAverage hK :=
  LinearMap.ext (σ.smoothAverage_smoothAverage_comp_hom hK ψ hK')

/-- **Nested averages along a homomorphism** `ψ : K' → K`, as an identity of linear maps: averaging
over `K` and then over `K'` is averaging over `K`. -/
@[simp]
theorem smoothAverage_comp_hom_comp_smoothAverage {K' : Type*} [Group K'] [TopologicalSpace K']
    [SeparatelyContinuousMul K'] [CompactSpace K'] (ψ : K' →* K) [IsSmooth (σ.comp ψ)]
    (hK' : TauCeti.HasUnitProOrder A K') :
    smoothAverage (σ.comp ψ) hK' ∘ₗ σ.smoothAverage hK = σ.smoothAverage hK :=
  LinearMap.ext (σ.smoothAverage_comp_hom_smoothAverage hK ψ hK')

/-- **The average when `k ↦ φ (σ k v)` is supported on `M H`.** Let `H` be an open subgroup fixing
`v`, and let `φ` be a linear map such that the function `k ↦ φ (σ k v)` has the constant value `φ v`
on a subgroup `M` and vanishes outside `M H`. Then `φ (e_K v)` is `φ v` times the
proportion `[M : M ∩ H] / [K : H]` of the cosets of `H` that meet `M`. -/
theorem map_smoothAverage_eq_smul_of_support {W' : Type*} [AddCommMonoid W'] [Module A W']
    (φ : V →ₗ[A] W') {v : V} {H M : Subgroup K} (hH : IsOpen (H : Set K))
    (hv : H ≤ σ.stabilizer v) (hM : ∀ m ∈ M, φ (σ m v) = φ v)
    (h0 : ∀ k, φ (σ k v) ≠ 0 → ∃ m ∈ M, m⁻¹ * k ∈ H) :
    φ (σ.smoothAverage hK v) = (Ring.inverse (H.index : A) * H.relIndex M) • φ v := by
  classical
  have := H.quotient_finite_of_isOpen hH
  have := Fintype.ofFinite (K ⧸ H)
  have hsum : ∑ q : K ⧸ H, φ (σ q.out v) = H.relIndex M • φ v := by
    rw [← Subgroup.ncard_image_mk_eq_relIndex H M, Set.ncard_eq_toFinset_card _,
      ← Finset.sum_const, eq_comm]
    refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun q hq ↦ ?_) fun q hq ↦ ?_
    · -- a coset with a nonzero contribution meets `M`
      by_contra h
      obtain ⟨m, hm, hmq⟩ := h0 _ h
      exact (Finset.mem_sdiff.1 hq).2 <| (Set.Finite.mem_toFinset _).2
        ⟨m, hm, (QuotientGroup.eq.2 hmq).trans (QuotientGroup.out_eq' q)⟩
    · obtain ⟨m, hm, rfl⟩ := (Set.Finite.mem_toFinset _).1 hq
      exact ((congrArg φ (σ.apply_out_mk_of_le_stabilizer hv m)).trans (hM m hm)).symm
  rw [σ.smoothAverage_apply_of_le hK hH hv, map_smul, finsum_eq_sum_of_fintype, map_sum, hsum,
    mul_smul, Nat.cast_smul_eq_nsmul]

/-- Two linear maps that agree on the orbit of `v` agree at the average of `v`. -/
theorem map_smoothAverage_congr {W' : Type*} [AddCommMonoid W'] [Module A W'] {φ ψ : V →ₗ[A] W'}
    {v : V} (h : ∀ k, φ (σ k v) = ψ (σ k v)) :
    φ (σ.smoothAverage hK v) = ψ (σ.smoothAverage hK v) := by
  rw [smoothAverage_apply, ← LinearMap.mem_eqLocus]
  refine Submodule.smul_mem _ _ <| finsum_mem_induction (· ∈ LinearMap.eqLocus φ ψ) (zero_mem _)
    (fun _ _ ↦ add_mem) ?_
  rintro _ ⟨k, rfl⟩
  exact h k

/-- A linear map that is constant on the orbit of `v` takes the same value at `v` and at its
average. -/
theorem map_smoothAverage_of_forall_apply_eq {W' : Type*} [AddCommMonoid W'] [Module A W']
    (φ : V →ₗ[A] W') {v : V} (hφ : ∀ k, φ (σ k v) = φ v) :
    φ (σ.smoothAverage hK v) = φ v := by
  have hH := IsSmooth.isOpen_stabilizer (ρ := σ) v
  rw [σ.map_smoothAverage_eq_smul_of_support hK φ hH le_rfl (M := ⊤) (fun k _ ↦ hφ k) fun k _ ↦
      ⟨k, Subgroup.mem_top k, by rw [inv_mul_cancel]; exact one_mem _⟩,
    Subgroup.relIndex_top_right, Ring.inverse_mul_cancel _ (hK.isUnit_index hH), one_smul]

include hK in
/-- Two linear maps that are constant on the orbits of a compact group of invertible pro-order are
equal if they agree on the invariant vectors. -/
theorem linearMap_ext_of_invariants {W' : Type*} [AddCommMonoid W'] [Module A W']
    {f f' : V →ₗ[A] W'} (hf : ∀ k v, f (σ k v) = f v) (hf' : ∀ k v, f' (σ k v) = f' v)
    (h : ∀ v ∈ invariants σ, f v = f' v) : f = f' :=
  LinearMap.ext fun v ↦ by
    rw [← σ.map_smoothAverage_of_forall_apply_eq hK f fun k ↦ hf k v,
      ← σ.map_smoothAverage_of_forall_apply_eq hK f' fun k ↦ hf' k v,
      h _ (σ.smoothAverage_apply_mem_invariants hK v)]

/-- **The average is self-adjoint** for every `σ`-invariant sesquilinear form `B`:
`B (e_K x) y = B x (e_K y)` for all `x y`, stated with `LinearMap.IsSelfAdjoint` for `B.flip`,
which is linear in its first argument. No positivity of `B` is needed. -/
theorem isSelfAdjoint_smoothAverage [StarRing A] (B : V →ₗ⋆[A] V →ₗ[A] A)
    (hB : ∀ k x y, B (σ k x) (σ k y) = B x y) : B.flip.IsSelfAdjoint (σ.smoothAverage hK) := by
  intro y x
  rw [LinearMap.flip_apply, LinearMap.flip_apply]
  symm
  -- Both sides are `B (e_K x) (e_K y)`: in each variable `B` against an invariant vector is
  -- constant on orbits. In the first variable pass to the linear map `x ↦ star (B x (e_K y))`.
  have h_right : B (σ.smoothAverage hK x) (σ.smoothAverage hK y) = B (σ.smoothAverage hK x) y :=
    σ.map_smoothAverage_of_forall_apply_eq hK (B (σ.smoothAverage hK x)) fun k ↦ by
      conv_lhs => rw [← σ.apply_smoothAverage_apply hK k x]
      exact hB k _ y
  let ψ : V →ₗ[A] A := (starLinearEquiv A).toLinearMap ∘ₛₗ B.flip (σ.smoothAverage hK y)
  have hψ (z : V) : ψ z = star (B z (σ.smoothAverage hK y)) := by simp [ψ]
  have h_left := σ.map_smoothAverage_of_forall_apply_eq hK ψ (v := x) fun k ↦ by
    rw [hψ, hψ]
    conv_lhs => rw [← σ.apply_smoothAverage_apply hK k y]
    rw [hB k x]
  rw [hψ, hψ, star_inj] at h_left
  rw [← h_right, h_left]

/-- Averaging a vector in a subrepresentation `W` over `K` remains in `W`.
Adapted from grh-lean (`src/Lib/LocalGL/Iwahori/ParahoricStructure.lean`,
`New.compactMean_mem_cyclicSpan`, Apache 2.0, Copyright 2026 Anthropic PBC). -/
theorem smoothAverage_apply_mem (W : Subrepresentation σ) {v : V} (hv : v ∈ W) :
    σ.smoothAverage hK v ∈ W := by
  have h0 : W.toSubmodule.mkQ (σ.smoothAverage hK v) = 0 := by
    rw [σ.map_smoothAverage_of_forall_apply_eq hK W.toSubmodule.mkQ fun k ↦ by
      simp only [Submodule.mkQ_apply, Submodule.Quotient.eq]
      exact W.toSubmodule.sub_mem (W.apply_mem_toSubmodule k hv) hv]
    exact (Submodule.Quotient.mk_eq_zero W.toSubmodule).mpr hv
  exact (Submodule.Quotient.mk_eq_zero W.toSubmodule).mp h0

end Compact

section OfLE

variable {G : Type*} [Group G] [TopologicalSpace G] (σ : Representation A G V) {C C' : Subgroup G}
  [SeparatelyContinuousMul C] [SeparatelyContinuousMul C'] [CompactSpace C] [CompactSpace C']
  [IsSmooth (σ.comp C.subtype)] [IsSmooth (σ.comp C'.subtype)] (h : C ≤ C')
  (hC : TauCeti.HasUnitProOrder A C) (hC' : TauCeti.HasUnitProOrder A C') (v : V)

include h

/-- **Nested averages** over compact subgroups `C ≤ C'` of any group: `e_{C'} ∘ e_C = e_{C'}`. -/
@[simp]
theorem smoothAverage_smoothAverage_of_ge :
    smoothAverage (σ.comp C'.subtype) hC' (smoothAverage (σ.comp C.subtype) hC v) =
      smoothAverage (σ.comp C'.subtype) hC' v :=
  have : IsSmooth ((σ.comp C'.subtype).comp (Subgroup.inclusion h)) :=
    IsSmooth.comp (continuous_inclusion h)
  -- The restriction of `σ` to `C` is by definition its restriction to `C'` and then to `C`. It
  -- cannot be rewritten, because the smoothness instance depends on it.
  smoothAverage_smoothAverage_comp_hom (σ.comp C'.subtype) hC' (Subgroup.inclusion h) hC v

/-- **Nested averages** over compact subgroups `C ≤ C'` of any group: `e_C ∘ e_{C'} = e_{C'}`. -/
@[simp]
theorem smoothAverage_smoothAverage_of_le :
    smoothAverage (σ.comp C.subtype) hC (smoothAverage (σ.comp C'.subtype) hC' v) =
      smoothAverage (σ.comp C'.subtype) hC' v :=
  have : IsSmooth ((σ.comp C'.subtype).comp (Subgroup.inclusion h)) :=
    IsSmooth.comp (continuous_inclusion h)
  -- by definition the restriction to `C`, as in `smoothAverage_smoothAverage_of_ge`
  smoothAverage_comp_hom_smoothAverage (σ.comp C'.subtype) hC' (Subgroup.inclusion h) hC v

end OfLE

/-- Let `C` be a compact subgroup of invertible pro-order of a topological group, and `σ` a smooth
representation of the group. A vector fixed by a subgroup `U` and lying in the span of the vectors
`σ c x - x` with `c ∈ C` has zero relative norm over `C ∩ U`. -/
theorem relNorm_comp_subtype_apply_eq_zero_of_mem_coinvariantsKer {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] (σ : Representation A G V) [IsSmooth σ]
    {C U : Subgroup G} [Fintype (C ⧸ U.subgroupOf C)] (hC : IsCompact (C : Set G))
    (hCA : TauCeti.HasUnitProOrder A C) {v : V} (hvU : U ≤ σ.stabilizer v)
    (hv : v ∈ Coinvariants.ker (σ.comp C.subtype)) :
    relNorm (σ.comp C.subtype) (U.subgroupOf C) v = 0 := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have : IsSmooth (σ.comp C.subtype) := IsSmooth.comp continuous_subtypeVal
  exact relNorm_apply_eq_zero_of_mem_coinvariantsKer _ hCA
    (fun _ hc ↦ mem_stabilizer.2 (mem_stabilizer.1 (hvU (Subgroup.mem_subgroupOf.1 hc)))) hv

/-- If `φ : V →ₗ[A] W'` is `C`-invariant, `t : G`, and every `c ∈ C` factors as `c = a * b` with
`t * a * t⁻¹ ∈ C` and `ρ b v = v`, then the averaging projector `e_C` drops out of
`φ (ρ t (e_C v))`. -/
theorem map_apply_smoothAverage_of_factor {G W' : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [AddCommMonoid W'] [Module A W']
    (ρ : Representation A G V) [IsSmooth ρ] (C : Subgroup G) [CompactSpace C]
    (hC : TauCeti.HasUnitProOrder A C) (φ : V →ₗ[A] W')
    (hφ : ∀ c ∈ C, ∀ w : V, φ (ρ c w) = φ w) {t : G} {v : V}
    (ht : ∀ c ∈ C, ∃ a b : G, c = a * b ∧ t * a * t⁻¹ ∈ C ∧ ρ b v = v) :
    φ (ρ t (smoothAverage (ρ.comp C.subtype) hC v)) = φ (ρ t v) := by
  refine map_smoothAverage_of_forall_apply_eq (ρ.comp C.subtype) hC (φ ∘ₗ ρ t) fun c ↦ ?_
  obtain ⟨a, b, hcab, ha, hb⟩ := ht c.val c.property
  have hmul : t * c.val = (t * a * t⁻¹) * t * b := by
    rw [hcab]; group
  calc
    (φ ∘ₗ ρ t) ((ρ.comp C.subtype) c v)
        = φ (ρ (t * c.val) v) := by simp [map_mul]
    _ = φ (ρ (t * a * t⁻¹) (ρ t v)) := by simp [hmul, map_mul, hb]
    _ = (φ ∘ₗ ρ t) v := hφ _ ha (ρ t v)

/-- Averaging over a compact subgroup `U` of `N` does not change the class of a vector in the
coinvariants of `N`. -/
theorem coinvariantsMk_smoothAverage {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (ρ : Representation A G V) [IsSmooth ρ] {U N : Subgroup G}
    [CompactSpace U] (hU : TauCeti.HasUnitProOrder A U) (hUN : U ≤ N) (v : V) :
    Coinvariants.mk (ρ.comp N.subtype) (smoothAverage (ρ.comp U.subtype) hU v) =
      Coinvariants.mk (ρ.comp N.subtype) v :=
  (Coinvariants.mk_eq_iff _).2 <| coinvariantsKer_comp_le (ρ.comp N.subtype)
    (Subgroup.inclusion hUN) (smoothAverage_apply_sub_mem_ker (ρ.comp U.subtype) hU v)

/-- Let `ρ` be smooth on the compact subgroup `C`, let `C ⊆ N φ(φ⁻¹(C)) L`, and let `f` be a
linear map that kills the vectors `ρ n y - y` with `n ∈ N`. If `f (ρ (φ m) v) = f v` for
`m ∈ φ⁻¹(C)` and `L` fixes `v`, then averaging `v` over `C` does not change the value of `f`. -/
theorem map_smoothAverage_apply_of_exists_eq_mul {G M W' : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [Group M] [AddCommMonoid W'] [Module A W']
    (ρ : Representation A G V) {C N : Subgroup G} [CompactSpace C] [IsSmooth (ρ.comp C.subtype)]
    {φ : M →* G} {L : Set G} (hC : TauCeti.HasUnitProOrder A C)
    (hdec : ∀ c ∈ C, ∃ n ∈ N, ∃ m ∈ C.comap φ, ∃ l ∈ L, c = n * φ m * l) (f : V →ₗ[A] W')
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker f) {v : V}
    (hM : ∀ m ∈ C.comap φ, f (ρ (φ m) v) = f v) (hL : ∀ l ∈ L, ρ l v = v) :
    f (smoothAverage (ρ.comp C.subtype) hC v) = f v := by
  refine map_smoothAverage_of_forall_apply_eq (ρ.comp C.subtype) hC f fun c ↦ ?_
  obtain ⟨n, hn, m, hm, l, hl, hc⟩ := hdec c c.property
  have hker : f (ρ n (ρ (φ m) v)) = f (ρ (φ m) v) :=
    ρ.map_apply_eq_of_coinvariantsKer_comp_le hN ⟨n, hn⟩ _
  calc f ((ρ.comp C.subtype) c v) = f (ρ n (ρ (φ m) (ρ l v))) := by
        simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, hc, map_mul, mul_apply_eq_comp]
    _ = f v := by rw [hL l hl, hker, hM m hm]

/-- If `g` normalizes `C`, then the averaging projector `e_C` commutes with `ρ g`. -/
theorem smoothAverage_apply_comm_of_mem_normalizer {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (ρ : Representation A G V) [IsSmooth ρ] (C : Subgroup G)
    [CompactSpace C] (hC : TauCeti.HasUnitProOrder A C) {g : G}
    (hg : g ∈ Subgroup.normalizer (C : Set G)) (v : V) :
    smoothAverage (ρ.comp C.subtype) hC (ρ g v) = ρ g (smoothAverage (ρ.comp C.subtype) hC v) := by
  have h1 := map_apply_smoothAverage_of_factor ρ C hC (smoothAverage (ρ.comp C.subtype) hC)
    (fun c hc w ↦ smoothAverage_apply_apply (ρ.comp C.subtype) hC ⟨c, hc⟩ w)
    (t := g) (v := v)
    (fun c hc ↦ ⟨c, 1, (mul_one c).symm, (Subgroup.mem_normalizer_iff.mp hg c).mp hc, by simp⟩)
  rw [← h1, smoothAverage_apply_of_mem_invariants (ρ.comp C.subtype) hC
    (apply_mem_invariants_of_mem_normalizer hg
      (smoothAverage_apply_mem_invariants (ρ.comp C.subtype) hC v))]

/-- If `C` is normal in `G`, then the averaging projector `e_C` commutes with `ρ g` for every
`g : G`. -/
theorem smoothAverage_apply_comm_of_normal {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (ρ : Representation A G V) [IsSmooth ρ] (C : Subgroup G)
    [hC_norm : C.Normal] [CompactSpace C] (hC : TauCeti.HasUnitProOrder A C) (g : G) (v : V) :
    smoothAverage (ρ.comp C.subtype) hC (ρ g v) = ρ g (smoothAverage (ρ.comp C.subtype) hC v) :=
  smoothAverage_apply_comm_of_mem_normalizer ρ C hC
    (by rw [Subgroup.normalizer_eq_top_iff.mpr hC_norm]; exact Subgroup.mem_top g) v

/-- For a finite group of order invertible in `A`, the averaging projector of a smooth
representation is Mathlib's `Representation.averageMap`. The topology on the group need not be
discrete. -/
theorem smoothAverage_eq_averageMap [Fintype K] [TopologicalSpace K] [SeparatelyContinuousMul K]
    [Invertible (Fintype.card K : A)] (σ : Representation A K V) [IsSmooth σ]
    (hK : TauCeti.HasUnitProOrder A K) : σ.smoothAverage hK = σ.averageMap := by
  ext v
  have hu : IsUnit ((⊥ : Subgroup K).index : A) := by
    rw [Subgroup.index_bot, Nat.card_eq_fintype_card]
    exact isUnit_of_invertible _
  have hbot : ∀ h : (⊥ : Subgroup K), σ h v = v := fun h ↦ by
    rw [Subgroup.mem_bot.1 h.property, map_one, one_apply_eq_self]
  rw [σ.smoothAverage_apply_eq_relNorm hK (IsSmooth.isOpen_stabilizer v) le_rfl,
    ← inverse_index_smul_relNorm_apply_of_le σ bot_le hu fun h ↦ mem_stabilizer.1 h.property,
    averageMap_apply, Subgroup.index_bot, Nat.card_eq_fintype_card, Ring.inverse_invertible,
    relNorm_apply]
  congr 1
  -- The cosets of `⊥` are the elements of `K`: reindex along `QuotientGroup.quotientBot.symm`,
  -- which sends `g` to its coset.
  refine (Fintype.sum_bijective _ QuotientGroup.quotientBot.symm.bijective _ _ fun g ↦ ?_).symm
  rw [QuotientGroup.quotientBot_symm_apply]
  exact σ.apply_eq_apply_of_quotientGroup_mk_eq hbot (QuotientGroup.out_eq' _).symm

end Representation

/-- **The average lies in every cone containing the orbit.** If a smooth representation of a compact
group over a linearly ordered commutative ring carries `v` into a cone `C`, then `C` contains the
average of `v`. -/
theorem PointedCone.smoothAverage_mem {R K V : Type*} [CommRing R] [LinearOrder R]
    [IsOrderedRing R] [Group K] [TopologicalSpace K] [SeparatelyContinuousMul K] [CompactSpace K]
    [AddCommGroup V] [Module R V] {σ : Representation R K V}
    [Representation.IsSmooth σ] (hK : TauCeti.HasUnitProOrder R K) {C : PointedCone R V} {v : V}
    (hv : ∀ k, σ k v ∈ C) : σ.smoothAverage hK v ∈ C := by
  have hH := Representation.IsSmooth.isOpen_stabilizer (ρ := σ) v
  have := (σ.stabilizer v).quotient_finite_of_isOpen hH
  have := Fintype.ofFinite (K ⧸ σ.stabilizer v)
  have hinv : 0 ≤ Ring.inverse ((σ.stabilizer v).index : R) := by
    by_contra! h
    have h₁ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (σ.stabilizer v).index) h.le
    rw [Ring.mul_inverse_cancel _ (hK.isUnit_index hH)] at h₁
    exact h.ne (eq_zero_of_zero_eq_one (h₁.antisymm zero_le_one).symm _)
  rw [σ.smoothAverage_apply_of_le hK hH le_rfl, finsum_eq_sum_of_fintype]
  exact C.smul_mem hinv (sum_mem fun q _ ↦ hv q.out)

/-- **The average lies in the convex hull of the orbit.** If a smooth representation of a compact
group over a linearly ordered field carries `v` into a convex set `s`, then `s` contains the average
of `v`. For a finite group and an invariant set this is `Convex.averageMap_mem`. -/
theorem Convex.smoothAverage_mem {𝕜 K V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Group K] [TopologicalSpace K] [SeparatelyContinuousMul K] [CompactSpace K] [AddCommGroup V]
    [Module 𝕜 V] {σ : Representation 𝕜 K V} [Representation.IsSmooth σ]
    (hK : TauCeti.HasUnitProOrder 𝕜 K) {s : Set V} (hs : Convex 𝕜 s) {v : V}
    (hv : ∀ k, σ k v ∈ s) : σ.smoothAverage hK v ∈ s := by
  have hH := Representation.IsSmooth.isOpen_stabilizer (ρ := σ) v
  have := (σ.stabilizer v).quotient_finite_of_isOpen hH
  have := Fintype.ofFinite (K ⧸ σ.stabilizer v)
  rw [σ.smoothAverage_apply_of_le hK hH le_rfl, finsum_eq_sum_of_fintype, Finset.smul_sum,
    Ring.inverse_eq_inv']
  refine hs.sum_mem (fun _ _ ↦ inv_nonneg.2 (Nat.cast_nonneg _)) ?_ fun q _ ↦ hv q.out
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    ← Subgroup.index_eq_card]
  exact mul_inv_cancel₀ (hK.isUnit_index hH).ne_zero

/-- **A linear form detects vectors through their average.** For a smooth representation of a
compact group over a linearly ordered field, a linear form which is nonnegative on the orbit of `v`
and vanishes on the average of `v` vanishes on `v`. -/
theorem Representation.apply_eq_zero_of_apply_smoothAverage_eq_zero {𝕜 K V : Type*} [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Group K] [TopologicalSpace K]
    [SeparatelyContinuousMul K] [CompactSpace K] [AddCommGroup V] [Module 𝕜 V]
    {σ : Representation 𝕜 K V} [IsSmooth σ] (hK : TauCeti.HasUnitProOrder 𝕜 K) {f : V →ₗ[𝕜] 𝕜}
    {v : V} (hf : ∀ k, 0 ≤ f (σ k v)) (h : f (σ.smoothAverage hK v) = 0) : f v = 0 := by
  have hH := IsSmooth.isOpen_stabilizer (ρ := σ) v
  have := (σ.stabilizer v).quotient_finite_of_isOpen hH
  have := Fintype.ofFinite (K ⧸ σ.stabilizer v)
  rw [σ.smoothAverage_apply_of_le hK hH le_rfl, finsum_eq_sum_of_fintype, Ring.inverse_eq_inv',
    map_smul, map_sum, smul_eq_zero_iff_right (inv_ne_zero (hK.isUnit_index hH).ne_zero),
    Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hf q.out] at h
  -- The representative of the trivial coset fixes `v`.
  have hout : ((1 : K) : K ⧸ σ.stabilizer v).out ∈ σ.stabilizer v := by simp
  simpa [mem_stabilizer.mp hout] using h (1 : K) (Finset.mem_univ _)
