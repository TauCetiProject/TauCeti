/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Contraction
public import TauCeti.Topology.Algebra.Group.ContractingLevel
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Algebra.Group.Subgroup.Normalizer
import TauCeti.LinearAlgebra.Dual.Exp
import TauCeti.LinearAlgebra.Span.Eventual
import TauCeti.RepresentationTheory.Intertwining.Restriction
import TauCeti.RepresentationTheory.Smooth.Admissible.Stable
import TauCeti.RepresentationTheory.Smooth.Dual.Invariants
import TauCeti.RepresentationTheory.Smooth.UOperator.Positive

/-!
# Canonical lifting and Casselman's map on smooth linear forms

Let `ρ` be an admissible representation of `G` on `V` over a commutative Artinian ring `A`, let
`φ : M → G` be a closed embedding, and let `N`, `N'` be subgroups of `G`. In the main example `M` is
a Levi factor of a parabolic subgroup `P = M N` and `N'` is the unipotent radical of the opposite
parabolic. Let `pr : V → W` be a surjective intertwining map of representations of `M` with kernel
`V(N)`, a model of the Jacquet module `V_N`. Assume that `N` and `N'` have cofinally many
contracting levels for a central element `a` of `M` (`TauCeti.HasCofinalContractingLevels`): every
neighbourhood of the identity contains a compact open subgroup `K` whose pro-order is invertible in
`A` and which is a contracting level (`Subgroup.IsContractingLevel`).

A smooth linear form `l` on `V` need not vanish on `V(N)`, so it does not descend to `W`. But there
is exactly one smooth linear form `μ` on `W` with `μ (a ^ k (pr v)) = l (φ(a) ^ k v)` for every `v`
and all large `k` (depending on `v`). To construct it, take such a contracting level `K` that fixes
`l`. The projection maps the stable range of `U = e_K ∘ ρ(φ a)` on `V^K` bijectively onto the
vectors of `W` fixed by `φ⁻¹(K)`; the inverse is Casselman's canonical lifting. Then `μ` is the
projection of `W` onto these vectors, followed by the lifting and by `l`.

The map `l ↦ μ` is a surjection from `V^∨` to `W^∨` that commutes with `M`. Let `pr' : V^∨ → W'` be
an intertwining map of representations of `M` with kernel `V^∨(N')`, for instance the projection
onto the Jacquet module of `V^∨` along `N'`. If the powers of `φ(a)⁻¹` contract every element of
`N'` to the identity, then `l ↦ μ` has the same kernel as `pr'`. So it identifies the Jacquet module
of `V^∨` along `N'` with the smooth dual of `V_N`.

## Main definitions

* `Representation.IntertwiningMap.casselmanMap`: the map `l ↦ μ`.

## Main results

* `Representation.IntertwiningMap.exists_smoothDual_of_isStrictlyPositive`: the construction of `μ`
  at a level `K` where `U` is stable, for `ρ` smooth and `φ` continuous.
* `Representation.IntertwiningMap.dual_ext_of_forall_exists_openSubgroup`: a linear form on `W` is
  determined by its values at `a ^ k (pr v)` for large `k`. This holds over noetherian rings, and in
  place of contracting levels it needs only arbitrarily small compact open subgroups
  `K ⊆ N φ(φ⁻¹(K)) L` of invertible pro-order such that `a⁻¹` conjugates `φ⁻¹(K)` into itself and
  `φ(a)⁻¹` conjugates `L` into `K`.
* `Representation.IntertwiningMap.dual_ext_of_eventually_apply_eq`: the case of a central element
  `a` with cofinally many contracting levels.
* `Representation.IntertwiningMap.exists_forall_casselmanMap_apply_eq`: for a compact open
  contracting level `K` of invertible pro-order, and vectors and smooth linear forms fixed by `K`,
  the formula for `μ` holds at `a ^ c * b`, with `c` depending only on `K`, for every `b` such that
  `b⁻¹` conjugates `φ⁻¹(K)` into itself and `φ(b)⁻¹` conjugates `K ∩ N'` into `K`.
* `Representation.IntertwiningMap.casselmanMap_eq_casselmanMap`: two central elements that each have
  cofinally many contracting levels define the same map.
* `Representation.IntertwiningMap.casselmanMap_naturality`: the map is natural in `V`.
* `Representation.IntertwiningMap.casselmanMap_surjective`,
  `Representation.IntertwiningMap.ker_casselmanMap`: surjectivity, and the kernel, for which the
  powers of `φ(a)⁻¹` have to contract `N'`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §4.2.
-/

public section

open Filter Topology Module

open TauCeti

namespace Representation.IntertwiningMap

variable {A G M V W W' : Type*} [CommRing A] [Group G] [Group M] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] [AddCommGroup W'] [Module A W'] {ρ : Representation A G V}
  {φ : M →* G} {J : Representation A M W} [TopologicalSpace G] {N N' : Subgroup G} {a : M}

/-- Let `K` factor as `(K ∩ N) φ(φ⁻¹(K)) (K ∩ N')`, and let the powers of `φ(a)⁻¹` contract
`K ∩ N'` uniformly to the identity. Let the linear form `f` on `W` be invariant under `φ⁻¹(K)`. For
each `v` and all large `k` (depending on `v`), averaging `ρ (φ(a) ^ k) v` over `K` does not change
the value of `f ∘ pr`. -/
private theorem eventually_apply_uOperator_pow_apply_eq [SeparatelyContinuousMul G] [IsSmooth ρ]
    (pr : IntertwiningMap (ρ.comp φ) J)
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    {K : Subgroup G} [CompactSpace K] (hK : HasUnitProOrder A K)
    (hdec : ∀ c ∈ K, ∃ n ∈ K ⊓ N, ∃ m ∈ K.comap φ, ∃ n' ∈ K ⊓ N', c = n * φ m * n')
    (hcon : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ k : ℕ in atTop, ∀ n' ∈ K ⊓ N', (φ a ^ k)⁻¹ * n' * φ a ^ k ∈ U)
    {f : Dual A W}
    (hf : ∀ m ∈ K.comap φ, ∀ w, f (J m w) = f w) (v : V) :
    ∀ᶠ k : ℕ in atTop, f (pr (ρ.uOperator K hK (φ a ^ k) v)) = f (J (a ^ k) (pr v)) := by
  simp only [← map_pow φ]
  exact pr.eventually_apply_uOperator_apply_eq (L := (K ⊓ N' : Subgroup G)) hN hK
    (Subgroup.exists_mem_eq_mul hdec)
    (fun U hU ↦ by simpa only [map_pow, SetLike.mem_coe] using hcon U hU) hf v

section StableRange

variable [SeparatelyContinuousMul G] [TopologicalSpace M] [SeparatelyContinuousMul M] [IsSmooth ρ]

/-- Let `K` factor as `(K ∩ N) φ(φ⁻¹(K)) (K ∩ N')`, and let `a` be strictly positive, such that
`U = e_K ∘ ρ(φ a)` is stable on `V^K`. For every linear form `l` on `V` there is a smooth linear
form on `W` that is invariant under `φ⁻¹(K)` and agrees with `l` on the stable range of `U`: project
`W` onto the invariants of `φ⁻¹(K)`, lift to the stable range, and apply `l`. -/
private theorem exists_smoothDual_of_isStable (pr : IntertwiningMap (ρ.comp φ) J)
    (hsurj : Function.Surjective pr)
    (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
    (hφ : Continuous φ) (K : OpenSubgroup G) [CompactSpace K.toSubgroup]
    (hK : HasUnitProOrder A K.toSubgroup) [CompactSpace (K.comap φ hφ)]
    (hKM : HasUnitProOrder A (K.comap φ hφ))
    (haK : ∀ m ∈ K.toSubgroup.comap φ, a⁻¹ * m * a ∈ K.toSubgroup.comap φ)
    (hdec : ∀ c ∈ K.toSubgroup, ∃ n ∈ K.toSubgroup ⊓ N, ∃ m ∈ K.toSubgroup.comap φ,
      ∃ n' ∈ K.toSubgroup ⊓ N', c = n * φ m * n')
    (ha : K.toSubgroup.IsStrictlyPositive N N' φ a)
    (hT : (ρ.invariantsUOperator K.toSubgroup hK (φ a)).IsStable) (l : Dual A V) :
    ∃ μ : J.dual.smoothVectors.toSubmodule,
      (∀ m ∈ K.toSubgroup.comap φ, ∀ w, (μ : Dual A W) (J m w) = (μ : Dual A W) w) ∧
      ∀ x : invariants (ρ.comp K.toSubgroup.subtype),
        x ∈ ⨅ n : ℕ, LinearMap.range (ρ.invariantsUOperator K.toSubgroup hK (φ a) ^ n) →
          (μ : Dual A W) (pr x) = l x := by
  have haN := Subgroup.mem_positiveSubmonoid_iff.1 ha.mem_positiveSubmonoid
  have hbij := pr.invariantsComap_domRestrict_bijective_of_isStable (K := K.toSubgroup)
    (L := (K.toSubgroup ⊓ N' : Subgroup G)) (a := a) hsurj hker hK hdec
    (fun _ h ↦ (Subgroup.mem_inf.1 h).1) haK haN.1 haN.2 ha.exists_pow_mul_mul_inv_mem
    ha.exists_inv_pow_mul_mul_mem (one_smul _ _).symm isUnit_one hT
  let e := LinearEquiv.ofBijective _ hbij
  have : IsSmooth (ρ.comp φ) := IsSmooth.comp hφ
  have : IsSmooth J := IsSmooth.of_surjective pr hsurj
  -- Extend the form `l ∘ e⁻¹` on the invariants of `φ⁻¹(K)` to a smooth form on `W`.
  let d := J.smoothDualInvariantsEquiv (K.comap φ hφ) hKM
  let f : Dual A (invariants (J.comp (K.toSubgroup.comap φ).subtype)) :=
    l ∘ₗ Submodule.subtype _ ∘ₗ Submodule.subtype _ ∘ₗ e.symm.toLinearMap
  refine ⟨(d.symm f).val, fun m hm ↦ mem_stabilizer_smoothDual_iff.1
    (mem_invariants_comp_subtype_iff.1 (d.symm f).property hm), fun x hx ↦ ?_⟩
  have he : e ⟨x, hx⟩ = pr.invariantsComap K.toSubgroup x := by
    rw [LinearEquiv.ofBijective_apply, LinearMap.domRestrict_apply]
  calc ((d.symm f).val : Dual A W) (pr x)
      = ((d.symm f).val : Dual A W) (pr.invariantsComap K.toSubgroup x) := by
        rw [coe_invariantsComap_apply]
    _ = d (d.symm f) (pr.invariantsComap K.toSubgroup x) :=
        (J.smoothDualInvariantsEquiv_apply _ _ _ _).symm
    _ = f (e ⟨x, hx⟩) := by rw [he]; exact LinearMap.congr_fun (d.apply_symm_apply f) _
    _ = l x := by
        simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply, Submodule.subtype_apply]

/-- **The asymptotic form of a linear form at a stable level.** Let `ρ` be a smooth representation,
not necessarily admissible, and let `φ` be continuous. Let `K` be a compact open subgroup of `G`
that factors as `(K ∩ N) φ(φ⁻¹(K)) (K ∩ N')`, such that `φ⁻¹(K)` is compact and the pro-orders of
`K` and `φ⁻¹(K)` are invertible. Let `a` be a strictly positive element that normalizes `φ⁻¹(K)`,
and let `U = e_K ∘ ρ(φ a)` be stable on `V^K`. For a linear form `l` fixed by `K` there is a smooth
linear form on `W` whose value at `a ^ k (pr v)` is `l (φ(a) ^ k v)` for every `v` and all large `k`
(depending on `v`), and whose value at `pr y` is `l y` for every `y` in the stable range of `U`, the
intersection of the ranges of its powers. -/
theorem exists_smoothDual_of_isStrictlyPositive (pr : IntertwiningMap (ρ.comp φ) J)
    (hsurj : Function.Surjective pr)
    (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
    (hφ : Continuous φ) (l : Dual A V) (K : OpenSubgroup G)
    [CompactSpace K.toSubgroup] (hK : HasUnitProOrder A K.toSubgroup)
    [CompactSpace (K.comap φ hφ)] (hKM : HasUnitProOrder A (K.comap φ hφ))
    (haK : a ∈ Subgroup.normalizer (K.toSubgroup.comap φ : Set M))
    (hdec : ∀ c ∈ K.toSubgroup, ∃ n ∈ K.toSubgroup ⊓ N, ∃ m ∈ K.toSubgroup.comap φ,
      ∃ n' ∈ K.toSubgroup ⊓ N', c = n * φ m * n')
    (ha : K.toSubgroup.IsStrictlyPositive N N' φ a)
    (hU : (ρ.invariantsUOperator K.toSubgroup hK (φ a)).IsStable)
    (hlK : ∀ c ∈ K.toSubgroup, ∀ v, l (ρ c v) = l v) :
    ∃ μ : J.dual.smoothVectors.toSubmodule,
      (∀ v, ∀ᶠ k : ℕ in atTop, (μ : Dual A W) (J (a ^ k) (pr v)) = l (ρ (φ (a ^ k)) v)) ∧
      ∀ x : invariants (ρ.comp K.toSubgroup.subtype),
        x ∈ ⨅ n : ℕ, LinearMap.range (ρ.invariantsUOperator K.toSubgroup hK (φ a) ^ n) →
          (μ : Dual A W) (pr x) = l x := by
  obtain ⟨μ, hμK, hμ⟩ := exists_smoothDual_of_isStable pr hsurj hker hφ K hK hKM
    (fun m hm ↦ (Subgroup.mem_normalizer_iff''.1 haK m).1 hm) hdec ha hU l
  obtain ⟨c, hc⟩ := hU.eventually_iInf_range_pow_eq.exists
  refine ⟨μ, fun v ↦ ?_, hμ⟩
  have hcon := fun U hU ↦ ha.eventually_forall_inv_pow_mul_mul_mem (U := U) hU
  filter_upwards [pr.eventually_apply_uOperator_pow_apply_eq hker.ge hK hdec hcon hμK v,
    ρ.eventually_exists_invariantsUOperator_pow_apply_eq_of_mem_positiveSubmonoid hK hdec
      ha.mem_positiveSubmonoid (fun m hm ↦ (Subgroup.mem_normalizer_iff.1 haK m).1 hm)
      hcon c v] with k hk ⟨y, hy⟩
  rw [← hk, ← hy, hμ _ (hc.ge ⟨y, rfl⟩), hy, uOperator_apply, map_pow φ]
  exact map_smoothAverage_of_forall_apply_eq (ρ.comp K.toSubgroup.subtype) hK l
    (v := ρ (φ a ^ k) v) fun c ↦ hlK c c.property _

end StableRange

section Pairing

variable [SeparatelyContinuousMul G] [TopologicalSpace M] [SeparatelyContinuousMul M]

omit [TopologicalSpace M] [SeparatelyContinuousMul M] in
/-- **Linear forms on the Jacquet module are determined by their asymptotic values.** Let `ρ` be an
admissible representation over a noetherian ring. Suppose that there are arbitrarily small compact
open subgroups `K` of invertible pro-order with `K ⊆ N φ(φ⁻¹(K)) L` for some set `L`, such that
`a⁻¹` conjugates `φ⁻¹(K)` into itself and `φ(a)⁻¹` conjugates `L` into `K`. Two linear forms on `W`
that agree at `a ^ k (pr v)`, for every `v` and all large `k` (depending on `v`), are equal. -/
theorem dual_ext_of_forall_exists_openSubgroup [IsNoetherianRing A] [IsAdmissible ρ]
    (pr : IntertwiningMap (ρ.comp φ) J) (hsurj : Function.Surjective pr)
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hl : ∀ U ∈ 𝓝 (1 : G), ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ HasUnitProOrder A K ∧
      (K : Set G) ⊆ U ∧ (∀ m ∈ K.toSubgroup.comap φ, a⁻¹ * m * a ∈ K.toSubgroup.comap φ) ∧
      ∃ L : Set G, (∀ c ∈ K, ∃ n ∈ N, ∃ m ∈ K.toSubgroup.comap φ, ∃ l ∈ L, c = n * φ m * l) ∧
        ∀ l ∈ L, (φ a)⁻¹ * l * φ a ∈ K) {μ μ' : Dual A W}
    (h : ∀ v, ∀ᶠ k : ℕ in atTop, μ (J (a ^ k) (pr v)) = μ' (J (a ^ k) (pr v))) : μ = μ' := by
  refine LinearMap.ext fun w ↦ ?_
  obtain ⟨v, rfl⟩ := hsurj w
  obtain ⟨K, hKc, hK, hKv, haK, L, hdec, hL⟩ :=
    hl _ ((IsSmooth.isOpen_stabilizer (ρ := ρ) v).mem_nhds (one_mem _))
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hKc
  have := IsAdmissible.finite_invariants (ρ := ρ) K hKc
  let U := ρ.invariantsUOperator K.toSubgroup hK (φ a)
  -- `F g` is the difference of the two forms at `g (pr x)`, for `x` in `V^K`.
  let F (g : M) : Dual A (invariants (ρ.comp K.toSubgroup.subtype)) :=
    (μ - μ') ∘ₗ J g ∘ₗ pr.toLinearMap ∘ₗ Submodule.subtype _
  have hF (g : M) (k : ℕ) : (U.dualMap ^ k) (F g) = F (g * a ^ k) := by
    rw [← LinearMap.dualMap_pow]
    refine LinearMap.ext fun x ↦ ?_
    simp only [F, LinearMap.dualMap_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      toLinearMap_apply]
    rw [pr.map_invariantsUOperator_pow_apply hN hK hdec haK hL k x, map_mul, mul_apply_eq_comp]
  have hF0 : ∀ᶠ n : ℕ in atTop, F (a ^ n) = 0 :=
    Module.Finite.eventually_linearMap_eq (F' := fun _ ↦ 0) fun x ↦ by
      filter_upwards [h x] with k hk
      simp only [F, LinearMap.comp_apply, Submodule.subtype_apply, toLinearMap_apply,
        LinearMap.sub_apply, LinearMap.zero_apply, hk, sub_self]
  -- For large `n`, the form `F 1` is in the kernel and in the range of `U.dualMap ^ n`.
  obtain ⟨n, hn, hdisj⟩ :=
    (hF0.and (Module.End.eventually_disjoint_ker_pow_range_pow U.dualMap)).exists
  have h0 : F 1 = 0 := Submodule.disjoint_def.1 hdisj _
    (LinearMap.mem_ker.2 (by rw [hF, one_mul, hn])) ⟨F (a ^ n)⁻¹, by rw [hF, inv_mul_cancel]⟩
  have hv : v ∈ invariants (ρ.comp K.toSubgroup.subtype) :=
    mem_invariants_comp_subtype_iff.2 hKv
  have := LinearMap.congr_fun h0 ⟨v, hv⟩
  exact sub_eq_zero.1 (by simpa [F] using this)

omit [TopologicalSpace M] [SeparatelyContinuousMul M] in
/-- The case of a central element `a` with cofinally many contracting levels in
`Representation.IntertwiningMap.dual_ext_of_forall_exists_openSubgroup`. -/
theorem dual_ext_of_eventually_apply_eq [IsNoetherianRing A] [IsAdmissible ρ]
    (pr : IntertwiningMap (ρ.comp φ) J) (hsurj : Function.Surjective pr)
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (ha : a ∈ Subgroup.center M) (hl : HasCofinalContractingLevels A N N' φ a) {μ μ' : Dual A W}
    (h : ∀ v, ∀ᶠ k : ℕ in atTop, μ (J (a ^ k) (pr v)) = μ' (J (a ^ k) (pr v))) : μ = μ' :=
  pr.dual_ext_of_forall_exists_openSubgroup hsurj hN (fun U hU ↦
    let ⟨K, hKc, hK, hKU, hKl⟩ := hasCofinalContractingLevels_iff.1 hl U hU
    ⟨K, hKc, hK, hKU, Subgroup.inv_mul_mul_mem_of_mem_center ha, (K.toSubgroup ⊓ N' : Subgroup G),
      Subgroup.exists_mem_eq_mul hKl.exists_eq_mul, fun n' hn' ↦ (Subgroup.mem_inf.1
        ((Subgroup.mem_positiveSubmonoid_iff.1 hKl.mem_positiveSubmonoid).2 n' hn')).1⟩) h

variable [IsArtinianRing A] [IsAdmissible ρ]

variable (pr : IntertwiningMap (ρ.comp φ) J) (hsurj : Function.Surjective pr)
  (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
  (hφ : IsClosedEmbedding φ) (ha : a ∈ Subgroup.center M)
  (hl : HasCofinalContractingLevels A N N' φ a)

include hsurj hker hφ ha hl in
/-- For an admissible representation, `exists_smoothDual_of_isStrictlyPositive` applies to every
compact open contracting level `K` of invertible pro-order, with one exponent `c` for all linear
forms fixed by `K`. -/
private theorem exists_forall_exists_smoothDual (K : OpenSubgroup G) [CompactSpace K.toSubgroup]
    (hK : HasUnitProOrder A K.toSubgroup) (hKl : K.toSubgroup.IsContractingLevel N N' φ a) :
    ∃ c : ℕ, ∀ l : Dual A V, (∀ u ∈ K.toSubgroup, ∀ v, l (ρ u v) = l v) →
      ∃ μ : J.dual.smoothVectors.toSubmodule,
        (∀ v, ∀ᶠ k : ℕ in atTop, (μ : Dual A W) (J (a ^ k) (pr v)) = l (ρ (φ (a ^ k)) v)) ∧
        ∀ x, (μ : Dual A W) (pr ((ρ.invariantsUOperator K.toSubgroup hK (φ a) ^ c) x : V)) =
          l ((ρ.invariantsUOperator K.toSubgroup hK (φ a) ^ c) x : V) := by
  have := hl.hasCofinalUnitProOrder.isTopologicalGroup
  have := hl.hasCofinalUnitProOrder.nonarchimedeanGroup
  have hU := IsAdmissible.isStable_invariants K.isOpen (ρ.invariantsUOperator K.toSubgroup hK (φ a))
  obtain ⟨c, hc⟩ := hU.eventually_iInf_range_pow_eq.exists
  have hKc : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 ‹_›
  have : CompactSpace (K.comap φ hφ.continuous) :=
    isCompact_iff_compactSpace.1 (hφ.isCompact_preimage hKc)
  exact ⟨c, fun l hlK ↦ (pr.exists_smoothDual_of_isStrictlyPositive hsurj hker hφ.continuous l K hK
    (hK.comap hKc hφ.isEmbedding) (Subgroup.center_le_normalizer _ ha) hKl.exists_eq_mul
    hKl.toIsStrictlyPositive hU hlK).imp fun _ ↦ And.imp_right fun h x ↦ h _ (hc.ge ⟨x, rfl⟩)⟩

include hsurj hker hφ ha hl in
/-- For every smooth linear form `l` on `V` there is a smooth linear form on `W` whose value at
`a ^ k (pr v)` is `l (φ(a) ^ k v)` for every `v` and all large `k` (depending on `v`). -/
private theorem exists_smoothDual_forall_eventually_apply_eq
    (l : ρ.dual.smoothVectors.toSubmodule) :
    ∃ μ : J.dual.smoothVectors.toSubmodule, ∀ v, ∀ᶠ k : ℕ in atTop,
      (μ : Dual A W) (J (a ^ k) (pr v)) = (l : Dual A V) (ρ (φ (a ^ k)) v) := by
  obtain ⟨K, hKc, hK, hKv, hKl⟩ :=
    hasCofinalContractingLevels_iff.1 hl _
      ((IsSmooth.isOpen_stabilizer (ρ := ρ.smoothDual) l).mem_nhds (one_mem _))
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hKc
  obtain ⟨c, hc⟩ := pr.exists_forall_exists_smoothDual hsurj hker hφ ha hl K hK hKl
  exact (hc l fun u hu ↦ mem_stabilizer_smoothDual_iff.1 (hKv hu)).imp fun _ ↦ And.left

/-- The form chosen in the definition of `casselmanMap` is the only one with its asymptotic
values. -/
private theorem choose_eq_of_forall_eventually {l : ρ.dual.smoothVectors.toSubmodule}
    {μ : J.dual.smoothVectors.toSubmodule}
    (h : ∀ v, ∀ᶠ k : ℕ in atTop,
      (μ : Dual A W) (J (a ^ k) (pr v)) = (l : Dual A V) (ρ (φ (a ^ k)) v)) :
    (pr.exists_smoothDual_forall_eventually_apply_eq hsurj hker hφ ha hl l).choose = μ :=
  Subtype.ext (pr.dual_ext_of_eventually_apply_eq hsurj hker.ge ha hl fun v ↦ by
    filter_upwards [(pr.exists_smoothDual_forall_eventually_apply_eq hsurj hker hφ ha hl
      l).choose_spec v, h v] with k h₁ h₂
    rw [h₁, h₂])

/-- **Casselman's map** `V^∨ → W^∨`. It sends a smooth linear form `l` to the unique smooth linear
form on `W` whose value at `a ^ k (pr v)` is `l (φ(a) ^ k v)` for every `v` and all large `k`
(depending on `v`). -/
noncomputable def casselmanMap : IntertwiningMap (ρ.smoothDual.comp φ) J.smoothDual where
  toFun l := (pr.exists_smoothDual_forall_eventually_apply_eq hsurj hker hφ ha hl l).choose
  map_add' l l' := by
    have h := fun l ↦
      (pr.exists_smoothDual_forall_eventually_apply_eq hsurj hker hφ ha hl l).choose_spec
    refine pr.choose_eq_of_forall_eventually hsurj hker hφ ha hl fun v ↦ ?_
    filter_upwards [h l v, h l' v] with k h₁ h₂
    simp only [Submodule.coe_add, LinearMap.add_apply, h₁, h₂]
  map_smul' c l := by
    have h := (pr.exists_smoothDual_forall_eventually_apply_eq hsurj hker hφ ha hl l).choose_spec
    refine pr.choose_eq_of_forall_eventually hsurj hker hφ ha hl fun v ↦ ?_
    filter_upwards [h v] with k h₁
    simp only [SetLike.val_smul, LinearMap.smul_apply, h₁, RingHom.id_apply]
  isIntertwining' m := by
    refine LinearMap.ext fun l ↦ pr.choose_eq_of_forall_eventually hsurj hker hφ ha hl fun v ↦ ?_
    have h := (pr.exists_smoothDual_forall_eventually_apply_eq hsurj hker hφ ha hl l).choose_spec
    filter_upwards [h (ρ (φ m⁻¹) v)] with k h₁
    have hm : Commute m⁻¹ (a ^ k) :=
      (commute_iff_eq _ _).2 (Subgroup.mem_center_iff.1 (pow_mem ha k) m⁻¹)
    have hJ : J m⁻¹ (J (a ^ k) (pr v)) = J (a ^ k) (pr (ρ (φ m⁻¹) v)) := by
      rw [pr.apply_map_apply, Commute.apply_apply (hm.map J)]
    have hρ : ρ (φ m⁻¹) (ρ (φ (a ^ k)) v) = ρ (φ (a ^ k)) (ρ (φ m⁻¹) v) :=
      Commute.apply_apply ((hm.map φ).map ρ) v
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, MonoidHom.comp_apply,
      smoothDual_apply_coe, ← map_inv φ, hJ, hρ, h₁]

/-- The defining property of `casselmanMap`: the value of the linear form `casselmanMap l` at
`a ^ k (pr v)` is `l (φ(a) ^ k v)` for all large `k` (depending on `v` and `l`). -/
theorem eventually_casselmanMap_apply_eq (l : ρ.dual.smoothVectors.toSubmodule) (v : V) :
    ∀ᶠ k : ℕ in atTop, (pr.casselmanMap hsurj hker hφ ha hl l : Dual A W) (J (a ^ k) (pr v)) =
      (l : Dual A V) (ρ (φ (a ^ k)) v) :=
  (pr.exists_smoothDual_forall_eventually_apply_eq hsurj hker hφ ha hl l).choose_spec v

/-- A smooth linear form on `W` whose value at `a ^ k (pr v)` is `l (φ(a) ^ k v)`, for every `v` and
all large `k` (depending on `v`), is the value of `casselmanMap` at `l`. -/
theorem casselmanMap_apply_eq_of_forall_eventually {l : ρ.dual.smoothVectors.toSubmodule}
    {μ : J.dual.smoothVectors.toSubmodule}
    (h : ∀ v, ∀ᶠ k : ℕ in atTop,
      (μ : Dual A W) (J (a ^ k) (pr v)) = (l : Dual A V) (ρ (φ (a ^ k)) v)) :
    pr.casselmanMap hsurj hker hφ ha hl l = μ :=
  pr.choose_eq_of_forall_eventually hsurj hker hφ ha hl h

/-- **Casselman's map is natural in the representation.** Let `f : V → V₂` be an intertwining map of
admissible representations, and let `g : W → W₂` be the map that it induces on models of the Jacquet
modules. Then `casselmanMap` carries the transpose of `f` to the transpose of `g`. -/
theorem casselmanMap_naturality {V₂ W₂ : Type*} [AddCommGroup V₂] [Module A V₂] [AddCommGroup W₂]
    [Module A W₂] {ρ₂ : Representation A G V₂} [IsAdmissible ρ₂] {J₂ : Representation A M W₂}
    (pr₂ : IntertwiningMap (ρ₂.comp φ) J₂) (hsurj₂ : Function.Surjective pr₂)
    (hker₂ : LinearMap.ker pr₂.toLinearMap = Coinvariants.ker (ρ₂.comp N.subtype))
    (f : IntertwiningMap ρ ρ₂) (g : IntertwiningMap J J₂) (hfg : ∀ v, g (pr v) = pr₂ (f v))
    (l : ρ₂.dual.smoothVectors.toSubmodule) :
    pr.casselmanMap hsurj hker hφ ha hl (f.smoothDualMap l) =
      g.smoothDualMap (pr₂.casselmanMap hsurj₂ hker₂ hφ ha hl l) := by
  refine pr.casselmanMap_apply_eq_of_forall_eventually hsurj hker hφ ha hl fun v ↦ ?_
  filter_upwards [pr₂.eventually_casselmanMap_apply_eq hsurj₂ hker₂ hφ ha hl l (f v)] with k hk
  simp only [coe_smoothDualMap_apply, LinearMap.dualMap_apply, toLinearMap_apply]
  rw [g.isIntertwining, hfg, hk, f.isIntertwining]

/-- **Casselman's map is surjective**: every smooth linear form on `W` is the image of a smooth
linear form on `V`. -/
theorem casselmanMap_surjective : Function.Surjective (pr.casselmanMap hsurj hker hφ ha hl) := by
  intro μ
  have : IsSmooth (ρ.comp φ) := IsSmooth.comp hφ.continuous
  have : IsSmooth J := IsSmooth.of_surjective pr hsurj
  have hμ := (IsSmooth.isOpen_stabilizer (ρ := J.smoothDual) μ).mem_nhds (one_mem _)
  rw [hφ.isInducing.nhds_eq_comap, map_one, mem_comap] at hμ
  obtain ⟨U, hU, hUμ⟩ := hμ
  obtain ⟨K, hKc, hK, hKU, hKl⟩ := hasCofinalContractingLevels_iff.1 hl U hU
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hKc
  refine ⟨⟨((μ : Dual A W) ∘ₗ pr.toLinearMap) ∘ₗ smoothAverage (ρ.comp K.toSubgroup.subtype) hK,
    ρ.comp_smoothAverage_mem_smoothVectors_dual K hK _⟩,
    pr.casselmanMap_apply_eq_of_forall_eventually hsurj hker hφ ha hl fun v ↦ ?_⟩
  filter_upwards [pr.eventually_apply_uOperator_pow_apply_eq hker.ge hK hKl.exists_eq_mul
    (fun _ ↦ hKl.eventually_forall_inv_pow_mul_mul_mem) (f := (μ : Dual A W))
    (fun m hm ↦ mem_stabilizer_smoothDual_iff.1 (hUμ (hKU hm))) v] with k hk
  rw [← hk, uOperator_apply, map_pow φ]
  simp only [LinearMap.comp_apply, toLinearMap_apply]

/-- **The range of validity of Casselman's formula.** Let `K` be a compact open contracting level of
pro-order invertible in `A`. There is one exponent `c` such that the value of the linear form
`casselmanMap l` at `(a ^ c * b) (pr v)` is `l (φ(a ^ c * b) v)`, for all vectors `v` and smooth
linear forms `l` fixed by `K` and all `b` in `M` such that `b⁻¹` conjugates `φ⁻¹(K)` into itself and
`φ(b)⁻¹` conjugates `K ∩ N'` into `K`. -/
theorem exists_forall_casselmanMap_apply_eq (K : OpenSubgroup G) (hKc : IsCompact (K : Set G))
    (hK : HasUnitProOrder A K) (hKl : K.toSubgroup.IsContractingLevel N N' φ a) :
    ∃ c : ℕ, ∀ b : M, (∀ m ∈ K.toSubgroup.comap φ, b⁻¹ * m * b ∈ K.toSubgroup.comap φ) →
      (∀ n' ∈ K.toSubgroup ⊓ N', (φ b)⁻¹ * n' * φ b ∈ K) →
      ∀ l : ρ.dual.smoothVectors.toSubmodule, K.toSubgroup ≤ ρ.smoothDual.stabilizer l →
      ∀ v : V, K.toSubgroup ≤ ρ.stabilizer v →
        (pr.casselmanMap hsurj hker hφ ha hl l : Dual A W) (J (a ^ c * b) (pr v)) =
          (l : Dual A V) (ρ (φ (a ^ c * b)) v) := by
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hKc
  obtain ⟨c, hc⟩ := pr.exists_forall_exists_smoothDual hsurj hker hφ ha hl K hK hKl
  refine ⟨c, fun b hb hbN' l hl' v hv ↦ ?_⟩
  have hlK (u : G) (hu : u ∈ K.toSubgroup) (x : V) : (l : Dual A V) (ρ u x) = (l : Dual A V) x :=
    mem_stabilizer_smoothDual_iff.1 (hl' hu) x
  have hvK : v ∈ invariants (ρ.comp K.toSubgroup.subtype) :=
    mem_invariants_comp_subtype_iff.2 hv
  obtain ⟨μ, hμ, hμc⟩ := hc l hlK
  rw [pr.casselmanMap_apply_eq_of_forall_eventually hsurj hker hφ ha hl hμ]
  let x : invariants (ρ.comp K.toSubgroup.subtype) :=
    ⟨_, ρ.uOperator_apply_mem_invariants K.toSubgroup hK (φ b) v⟩
  -- `pr` carries `U_b v` to `b (pr v)`, and `U_a ^ c (U_b v) = U_{a ^ c b} v`.
  have hx : pr (x : V) = J b (pr v) :=
    pr.map_uOperator_apply (L := (K.toSubgroup ⊓ N' : Subgroup G)) hker.ge hK
      (Subgroup.exists_mem_eq_mul hKl.exists_eq_mul) hb hbN' hvK
  have hUx : ((ρ.invariantsUOperator K.toSubgroup hK (φ a) ^ c) x : V) =
      ρ.uOperator K.toSubgroup hK (φ (a ^ c * b)) v := by
    rw [ρ.invariantsUOperator_pow_of_forall_mul_mul_inv_mem hK hKl.exists_eq_mul
      hKl.mem_positiveSubmonoid (Subgroup.mul_mul_inv_mem_of_mem_center ha),
      coe_invariantsUOperator_apply, map_mul, map_pow]
    refine ρ.uOperator_uOperator_apply K.toSubgroup hK (fun u hu ↦ ?_) hvK
    obtain ⟨n, hn, m, hm, n', hn', h⟩ := hKl.exists_eq_mul u hu
    exact ⟨n * φ m, n', h, Subgroup.pow_mul_mul_map_mul_inv_mem_of_mem_positiveSubmonoid
      hKl.mem_positiveSubmonoid (Subgroup.mul_mul_inv_mem_of_mem_center ha) c hn hm, hbN' n' hn'⟩
  have h := hμc x
  rw [pr.map_invariantsUOperator_pow_apply (L := (K.toSubgroup ⊓ N' : Subgroup G)) hker.ge hK
    (Subgroup.exists_mem_eq_mul hKl.exists_eq_mul)
    (Subgroup.inv_mul_mul_mem_of_mem_center ha)
    (fun n' hn' ↦ (Subgroup.mem_inf.1
      ((Subgroup.mem_positiveSubmonoid_iff.1 hKl.mem_positiveSubmonoid).2 n' hn')).1),
    hx, hUx, uOperator_apply] at h
  rw [map_mul, mul_apply_eq_comp, h]
  exact map_smoothAverage_of_forall_apply_eq (ρ.comp K.toSubgroup.subtype) hK (l : Dual A V)
    (v := ρ (φ (a ^ c * b)) v) fun u ↦ hlK u u.property _

/-- **Casselman's map does not depend on the contracting element.** If `N` and `N'` have cofinally
many contracting levels for `a` and cofinally many for `a'`, the two elements define the same
map. -/
theorem casselmanMap_eq_casselmanMap {a' : M} (ha' : a' ∈ Subgroup.center M)
    (hl' : HasCofinalContractingLevels A N N' φ a') :
    pr.casselmanMap hsurj hker hφ ha hl = pr.casselmanMap hsurj hker hφ ha' hl' := by
  refine IntertwiningMap.ext (LinearMap.ext fun l ↦
    (pr.casselmanMap_apply_eq_of_forall_eventually hsurj hker hφ ha' hl' fun v ↦ ?_).symm)
  obtain ⟨K, hKc, hK, hKU, hKa⟩ := hasCofinalContractingLevels_iff.1 hl _
    (inter_mem ((IsSmooth.isOpen_stabilizer (ρ := ρ) v).mem_nhds (one_mem _))
      ((IsSmooth.isOpen_stabilizer (ρ := ρ.smoothDual) l).mem_nhds (one_mem _)))
  obtain ⟨c, hc⟩ := pr.exists_forall_casselmanMap_apply_eq hsurj hker hφ ha hl K hKc hK hKa
  -- Some power of `a⁻¹` carries `K ∩ N'` into a level `K'` for `a'`.
  obtain ⟨K', -, -, -, hKa'⟩ := hasCofinalContractingLevels_iff.1 hl' _ univ_mem
  obtain ⟨j, hj⟩ := hKa.exists_inv_pow_mul_mul_mem _ K'.mem_nhds_one
  have hU : {g : G | φ a ^ (c + j) * g * (φ a ^ (c + j))⁻¹ ∈ K} ∈ 𝓝 1 :=
    (K.isOpen.preimage (by fun_prop)).mem_nhds (by simp)
  filter_upwards [hKa'.eventually_forall_inv_pow_mul_mul_mem hU] with k hk
  -- Powers of `a'⁻¹` contract `K' ∩ N'`, so for large `k` the element `b = a' ^ k * (a ^ c)⁻¹` is
  -- in the range of the formula for `a`.
  have hb : a' ^ k * (a ^ c)⁻¹ ∈ Subgroup.center M :=
    mul_mem (pow_mem ha' k) (inv_mem (pow_mem ha c))
  have hab : a ^ c * (a' ^ k * (a ^ c)⁻¹) = a' ^ k := by
    rw [Subgroup.mem_center_iff.1 hb (a ^ c), inv_mul_cancel_right]
  have hcomm : Commute (φ a ^ j) (φ a' ^ k) :=
    (Commute.map (Subgroup.mem_center_iff.1 ha' a) φ).pow_pow j k
  have h := hc (a' ^ k * (a ^ c)⁻¹) (Subgroup.inv_mul_mul_mem_of_mem_center hb)
    (fun n' hn' ↦ by
      have h := hk _ (Subgroup.mem_inf.2 ⟨hj n' hn', (Subgroup.mem_inf.1
        (Subgroup.inv_pow_mul_mul_mem_of_mem_positiveSubmonoid hKa.mem_positiveSubmonoid j
          hn')).2⟩)
      have hconj : (φ (a' ^ k * (a ^ c)⁻¹))⁻¹ * n' * φ (a' ^ k * (a ^ c)⁻¹) =
          φ a ^ (c + j) * ((φ a' ^ k)⁻¹ * ((φ a ^ j)⁻¹ * n' * φ a ^ j) * φ a' ^ k) *
            (φ a ^ (c + j))⁻¹ :=
        calc (φ (a' ^ k * (a ^ c)⁻¹))⁻¹ * n' * φ (a' ^ k * (a ^ c)⁻¹)
            = φ a ^ c * ((φ a' ^ k)⁻¹ * n' * φ a' ^ k) * (φ a ^ c)⁻¹ := by simp [mul_assoc]
          _ = φ a ^ c * ((φ a ^ j * (φ a' ^ k)⁻¹ * (φ a ^ j)⁻¹) * n' *
                (φ a ^ j * φ a' ^ k * (φ a ^ j)⁻¹)) * (φ a ^ c)⁻¹ := by
              rw [hcomm.inv_right.mul_inv_cancel, hcomm.mul_inv_cancel]
          _ = _ := by simp only [pow_add, mul_inv_rev, mul_assoc]
      rw [hconj]
      exact h)
    l (fun u hu ↦ (hKU hu).2) v fun u hu ↦ (hKU hu).1
  rwa [hab] at h

variable (hN' : ∀ n' ∈ N', Tendsto (fun k : ℕ ↦ (φ a ^ k)⁻¹ * n' * φ a ^ k) atTop (𝓝 1))
  {J' : Representation A M W'} (pr' : IntertwiningMap (ρ.smoothDual.comp φ) J')
  (hker' : LinearMap.ker pr'.toLinearMap =
    Coinvariants.ker (V := ρ.dual.smoothVectors.toSubmodule) (ρ.smoothDual.comp N'.subtype))

include hN' hker' in
/-- **The kernel of Casselman's map** is the kernel `V^∨(N')` of the projection of `V^∨` onto its
Jacquet module along `N'`, if the powers of `φ(a)⁻¹` contract every element of `N'` to the
identity. -/
theorem ker_casselmanMap : LinearMap.ker (pr.casselmanMap hsurj hker hφ ha hl).toLinearMap =
    LinearMap.ker pr'.toLinearMap := by
  refine le_antisymm (fun l hl0 ↦ ?_) ?_
  · rw [LinearMap.mem_ker, toLinearMap_apply] at hl0
    obtain ⟨K, hKc, hK, hKl, hKL⟩ :=
      hasCofinalContractingLevels_iff.1 hl _
        ((IsSmooth.isOpen_stabilizer (ρ := ρ.smoothDual) l).mem_nhds (one_mem _))
    have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hKc
    have hlK : l ∈ invariants (V := ρ.dual.smoothVectors.toSubmodule)
        (ρ.smoothDual.comp K.toSubgroup.subtype) :=
      mem_invariants_comp_subtype_iff.2 hKl
    -- By the cone formula at `b = 1`, the form `l ∘ ρ(φ a ^ k)` vanishes on `V^K` for some `k`.
    obtain ⟨k, hk⟩ := pr.exists_forall_casselmanMap_apply_eq hsurj hker hφ ha hl K hKc hK hKL
    have hk0 : ∀ x ∈ invariants (ρ.comp K.toSubgroup.subtype),
        (l : Dual A V) (ρ (φ a ^ k) x) = 0 := fun x hx ↦ by
      have h := hk 1 (by simp) (by simpa using fun n' hn' _ ↦ hn') l hKl x
        (mem_invariants_comp_subtype_iff.1 hx)
      rwa [hl0, ZeroMemClass.coe_zero, LinearMap.zero_apply, mul_one, eq_comm, map_pow φ] at h
    have hU := ρ.invariantsUOperator_smoothDual_pow_apply_eq_zero_of_mem_positiveSubmonoid hK
      hKL.exists_eq_mul hKL.mem_positiveSubmonoid (Subgroup.mul_mul_inv_mem_of_mem_center ha)
      hlK hk0
    rw [← map_inv φ] at hU
    -- `pr'` carries the power of the operator of `a⁻¹` that kills `l` to the action of `a⁻ᵏ`.
    have hpr' := pr'.map_invariantsUOperator_pow_apply (L := (K.toSubgroup ⊓ N : Subgroup G))
      (a := a⁻¹) hker'.ge hK
      (Subgroup.exists_mem_eq_mul (Subgroup.exists_eq_mul_symm hKL.exists_eq_mul))
      (Subgroup.inv_mul_mul_mem_of_mem_center (inv_mem ha))
      (by simpa using fun n hn hn' ↦ (Subgroup.mem_inf.1
        ((Subgroup.mem_positiveSubmonoid_iff.1 hKL.mem_positiveSubmonoid).1 n ⟨hn, hn'⟩)).1)
      k ⟨l, hlK⟩
    rw [hU, ZeroMemClass.coe_zero, map_zero] at hpr'
    exact (J'.apply_bijective (a⁻¹ ^ k)).1 (hpr'.symm.trans (map_zero _).symm)
  · rw [hker', Coinvariants.ker, Submodule.span_le]
    rintro _ ⟨⟨n', l⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, toLinearMap_apply, map_sub, sub_eq_zero]
    refine pr.casselmanMap_apply_eq_of_forall_eventually hsurj hker hφ ha hl fun v ↦ ?_
    filter_upwards [pr.eventually_casselmanMap_apply_eq hsurj hker hφ ha hl l v,
      eventually_forall_apply_apply_eq (IsSmooth.isOpen_stabilizer (ρ := ρ) v) (t := (φ a ^ ·))
        (L := {(n' : G)⁻¹}) fun U hU ↦ by
          simpa using (hN' _ (inv_mem n'.property)).eventually hU]
      with k hk hn'
    have hfix : ρ (n' : G)⁻¹ (ρ (φ (a ^ k)) v) = ρ (φ (a ^ k)) v := by
      rw [map_pow φ]
      exact hn' _ rfl
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, smoothDual_apply_coe, hfix, hk]

end Pairing

end Representation.IntertwiningMap
