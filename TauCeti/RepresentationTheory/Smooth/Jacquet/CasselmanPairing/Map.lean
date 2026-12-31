/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Contraction
public import TauCeti.RepresentationTheory.Subrepresentation.Quotient
public import TauCeti.Topology.Algebra.Group.ContractingLevel
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Group.Semiconj
import TauCeti.LinearAlgebra.Span.Eventual
import TauCeti.RepresentationTheory.Smooth.Dual.Invariants

/-!
# Canonical lifting and Casselman's map on smooth linear forms

Let `ρ` be an admissible representation of `G` on `V` over a commutative Artinian ring `A`, let
`φ : M → G` be a closed embedding, and let `N`, `N'` be subgroups of `G`. In the main example `M` is
a Levi factor of a parabolic subgroup `P = M N` and `N'` is the unipotent radical of the opposite
parabolic. Let `pr : V → W` be a surjection with kernel `V(N)`, a model of the Jacquet module `V_N`.
Assume that `N` and `N'` have cofinally many contracting levels for a central element `a` of `M`
(`TauCeti.HasContractingLevels`).

A smooth linear form `l` on `V` need not vanish on `V(N)`, so it does not descend to `W`. But there
is exactly one smooth linear form `μ` on `W` with `μ (a ^ k (pr v)) = l (φ(a) ^ k v)` for every
`v` and all large `k`. To construct it, take a contracting level `K` that fixes `l`. The projection
maps the stable range of `U = e_K ∘ ρ(φ a)` on `V^K` bijectively onto the vectors of `W` fixed by
`φ⁻¹(K)`; the inverse is Casselman's canonical lifting. Then `μ` is the projection of `W` onto these
vectors, followed by the lifting and by `l`.

The map `l ↦ μ` is a surjection from `V^∨` to `W^∨` that commutes with `M`, and its kernel is
`V^∨(N')`. So it identifies the Jacquet module of `V^∨` along `N'` with the smooth dual of `V_N`.

## Main definitions

* `Representation.IntertwiningMap.casselmanMap`: the map `l ↦ μ`.

## Main results

* `Representation.IntertwiningMap.eq_of_forall_eventually_apply_eq`: a linear form on `W` is
  determined by its values at `a ^ k (pr v)` for large `k`.
* `Representation.IntertwiningMap.exists_forall_casselmanMap_apply_eq`: the formula for `μ` holds at
  `a ^ c * b`, with `c` depending only on the level, for every central `b` for which `φ(b)⁻¹`
  conjugates `K ∩ N'` into `K`.
* `Representation.IntertwiningMap.casselmanMap_surjective`,
  `Representation.IntertwiningMap.ker_casselmanMap`: surjectivity, and the kernel.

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
  {φ : M →* G} {J : Representation A M W} [TopologicalSpace G] {N N' K : Subgroup G} {a : M}

section Level

variable [SeparatelyContinuousMul G] [IsSmooth ρ] [CompactSpace K]

omit [SeparatelyContinuousMul G] [CompactSpace K] in
/-- For large `k`, the conjugates of `K ∩ N'` by `φ(a)⁻ᵏ` fix a given vector. -/
private theorem eventually_forall_apply_eq (hl : K.IsContractingLevel N N' φ a) (v : V) :
    ∀ᶠ k : ℕ in atTop, ∀ n' ∈ K ⊓ N', ρ n' (ρ (φ a ^ k) v) = ρ (φ a ^ k) v := by
  obtain ⟨j, hj⟩ := hl.exists_forall_inv_pow_conj_mem _
    ((IsSmooth.isOpen_stabilizer (ρ := ρ) v).mem_nhds (one_mem _))
  filter_upwards [eventually_ge_atTop j] with k hk n' hn'
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h : ρ ((φ a ^ (i + j))⁻¹ * n' * φ a ^ (i + j)) v = v := by
    have := mem_stabilizer.1 (hj _ (Set.inv_pow_mul_mul_mem_of_forall
      (s := ((K ⊓ N' : Subgroup G) : Set G)) hl.inv_conj_mem i n' hn'))
    simpa only [pow_add, mul_inv_rev, mul_assoc] using this
  rw [add_comm, ← mul_apply_eq_comp, ← map_mul]
  conv_rhs => rw [← h]
  rw [← mul_apply_eq_comp, ← map_mul]
  simp only [mul_assoc, mul_inv_cancel_left]

/-- Let `μ` be a linear form on `W` that is invariant under `φ⁻¹(K)`. For large `k`, averaging
`ρ(φ(a) ^ k) v` over `K` does not change the value of `μ ∘ pr`. -/
private theorem eventually_apply_uOperator_eq (pr : IntertwiningMap (ρ.comp φ) J)
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hK : HasUnitProOrder A K) (hl : K.IsContractingLevel N N' φ a) {μ : Dual A W}
    (hμ : ∀ m ∈ K.comap φ, ∀ w, μ (J m w) = μ w) (v : V) :
    ∀ᶠ k : ℕ in atTop, μ (pr (ρ.uOperator K hK (φ a ^ k) v)) = μ (J (a ^ k) (pr v)) := by
  filter_upwards [eventually_forall_apply_eq (ρ := ρ) hl v] with k hk
  have hpr (m : M) (x : V) : pr (ρ (φ m) x) = J m (pr x) := pr.isIntertwining _ _ m x
  rw [uOperator_apply, ← hpr, map_pow φ]
  refine map_smoothAverage_of_forall_apply_eq (ρ.comp K.subtype) hK (μ ∘ₗ pr.toLinearMap)
    fun c ↦ ?_
  obtain ⟨n, hn, m, hm, n', hn', hc⟩ := hl.exists_eq_mul c c.property
  have hker (x : V) : pr (ρ n x) = pr x := by
    rw [← sub_eq_zero, ← map_sub]
    exact hN (Coinvariants.sub_mem_ker (ρ := ρ.comp N.subtype) ⟨n, (Subgroup.mem_inf.1 hn).2⟩ _)
  change μ (pr (ρ c (ρ (φ a ^ k) v))) = μ (pr (ρ (φ a ^ k) v))
  rw [hc, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hk n' hn', hker, hpr, hμ m hm]

omit [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace K] in
/-- The powers of `φ(a)` conjugate `(K ∩ N) φ(φ⁻¹(K))` into `K`. -/
private theorem conj_mul_mem [TopologicalSpace G] (ha : a ∈ Subgroup.center M)
    (hl : K.IsContractingLevel N N' φ a) {n : G} (hn : n ∈ K ⊓ N) {m : M} (hm : m ∈ K.comap φ)
    (k : ℕ) : φ a ^ k * (n * φ m) * (φ a ^ k)⁻¹ ∈ K := by
  have hcomm : Commute (φ a ^ k) (φ m) :=
    ((show Commute a m from (Subgroup.mem_center_iff.1 ha m).symm).map φ).pow_left k
  have h : φ a ^ k * (n * φ m) * (φ a ^ k)⁻¹ = φ a ^ k * n * (φ a ^ k)⁻¹ * φ m := by
    simp only [mul_assoc, hcomm.symm.inv_right.eq]
  rw [h]
  exact K.mul_mem (Subgroup.mem_inf.1 (Set.pow_mul_mul_inv_mem_of_forall
    (s := ((K ⊓ N : Subgroup G) : Set G)) hl.conj_mem k n hn)).1 hm

/-- The powers of `U = e_K ∘ ρ(φ a)` on `V^K` are the operators of the powers of `a`. -/
private theorem invariantsUOperator_pow_eq (ha : a ∈ Subgroup.center M)
    (hK : HasUnitProOrder A K) (hl : K.IsContractingLevel N N' φ a) (k : ℕ) :
    ρ.invariantsUOperator K hK (φ a) ^ k = ρ.invariantsUOperator K hK (φ a ^ k) := by
  refine ρ.invariantsUOperator_pow K hK (fun c hc ↦ ?_) k
  obtain ⟨n, hn, m, hm, n', hn', rfl⟩ := hl.exists_eq_mul c hc
  exact ⟨n * φ m, n', rfl, by simpa using conj_mul_mem ha hl hn hm 1, fun k ↦
    (Subgroup.mem_inf.1 (Set.inv_pow_mul_mul_mem_of_forall
      (s := ((K ⊓ N' : Subgroup G) : Set G)) hl.inv_conj_mem k n' hn')).1⟩

/-- For large `k`, the average of `ρ(φ(a) ^ k) v` over `K` lies in the range of any given power of
`U = e_K ∘ ρ(φ a)` on `V^K`. -/
private theorem eventually_uOperator_mem_range (ha : a ∈ Subgroup.center M)
    (hK : HasUnitProOrder A K) (hl : K.IsContractingLevel N N' φ a) (j : ℕ) (v : V) :
    ∀ᶠ k : ℕ in atTop, ∃ y : invariants (ρ.comp K.subtype),
      ((ρ.invariantsUOperator K hK (φ a) ^ j) y : V) = ρ.uOperator K hK (φ a ^ k) v := by
  obtain ⟨i, hi⟩ := eventually_atTop.1 (eventually_forall_apply_eq (ρ := ρ) hl v)
  filter_upwards [eventually_ge_atTop (j + i)] with k hk
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨⟨_, ρ.uOperator_apply_mem_invariants K hK (φ a ^ (i + r)) v⟩, ?_⟩
  rw [invariantsUOperator_pow_eq ha hK hl, coe_invariantsUOperator_apply, Subtype.coe_mk,
    uOperator_apply, uOperator_apply _ _ _ (φ a ^ (i + r)),
    map_apply_smoothAverage_of_factor ρ K hK (smoothAverage (ρ.comp K.subtype) hK)
      (fun c hc w ↦ smoothAverage_apply_apply (ρ.comp K.subtype) hK ⟨c, hc⟩ w)
      (fun c hc ↦ ?_), uOperator_apply, add_assoc, pow_add (φ a) j, map_mul, mul_apply_eq_comp]
  obtain ⟨n, hn, m, hm, n', hn', rfl⟩ := hl.exists_eq_mul c hc
  exact ⟨n * φ m, n', rfl, conj_mul_mem ha hl hn hm j, hi _ (Nat.le_add_right i r) n' hn'⟩

/-- On `V^K` the projection carries the powers of `U = e_K ∘ ρ(φ a)` to the powers of `a`. -/
private theorem apply_invariantsUOperator_pow
    (pr : IntertwiningMap (ρ.comp φ) J)
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (ha : a ∈ Subgroup.center M) (hK : HasUnitProOrder A K)
    (hl : K.IsContractingLevel N N' φ a) (k : ℕ) (x : invariants (ρ.comp K.subtype)) :
    pr ((ρ.invariantsUOperator K hK (φ a) ^ k) x : V) = J (a ^ k) (pr x) := by
  rw [invariantsUOperator_pow_eq ha hK hl, coe_invariantsUOperator_apply, ← map_pow φ]
  refine pr.map_uOperator_apply (L := (K ⊓ N' : Subgroup G)) hN hK (fun c hc ↦ ?_) (fun m hm ↦ ?_)
    (fun n' hn' ↦ ?_) x.property
  · obtain ⟨n, hn, h⟩ := hl.exists_eq_mul c hc
    exact ⟨n, (Subgroup.mem_inf.1 hn).2, h⟩
  · rwa [← (Subgroup.mem_center_iff.1 (inv_mem (pow_mem ha k)) m), inv_mul_cancel_right]
  · rw [map_pow]
    exact (Subgroup.mem_inf.1 (Set.inv_pow_mul_mul_mem_of_forall
      (s := ((K ⊓ N' : Subgroup G) : Set G)) hl.inv_conj_mem k n' hn')).1

end Level

section Pairing

variable [IsTopologicalGroup G] [TopologicalSpace M] [SeparatelyContinuousMul M]

/-- Let `K` be a contracting level such that `U = e_K ∘ ρ(φ a)` is stable on `V^K`. For every linear
form `l` on `V` there is a linear form on `W` that is invariant under `φ⁻¹(K)` and agrees with `l`
on the stable range of `U`: project `W` onto the invariants of `φ⁻¹(K)`, lift to the stable range,
and apply `l`. -/
private theorem exists_dual_of_isContractingLevel [IsSmooth ρ]
    (hG : HasCofinalUnitProOrder A G) (pr : IntertwiningMap (ρ.comp φ) J)
    (hsurj : Function.Surjective pr)
    (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
    (hφ : IsClosedEmbedding φ) (ha : a ∈ Subgroup.center M)
    (K : OpenSubgroup G) [CompactSpace K.toSubgroup] (hK : HasUnitProOrder A K.toSubgroup)
    (hl : K.toSubgroup.IsContractingLevel N N' φ a)
    (hT : (ρ.invariantsUOperator K.toSubgroup hK (φ a)).IsStable) (l : Dual A V) :
    ∃ μ : Dual A W, (∀ m ∈ K.toSubgroup.comap φ, ∀ w, μ (J m w) = μ w) ∧
      ∀ x : invariants (ρ.comp K.toSubgroup.subtype),
        x ∈ ⨅ n : ℕ, LinearMap.range (ρ.invariantsUOperator K.toSubgroup hK (φ a) ^ n) →
          μ (pr x) = l x := by
  have hbij := pr.invariantsComap_domRestrict_bijective_of_isStable (K := K.toSubgroup)
    (L := (K.toSubgroup ⊓ N' : Subgroup G)) (a := a) hsurj hker hK hl.exists_eq_mul
    (fun _ h ↦ (Subgroup.mem_inf.1 h).1)
    (Subgroup.center_le_normalizer _ ha) hl.conj_mem hl.inv_conj_mem hl.exists_pow_conj_mem
    hl.exists_forall_inv_pow_conj_mem 1 (one_smul _ _).symm hT
  let e := LinearEquiv.ofBijective _ hbij
  have : IsSmooth (ρ.comp φ) := IsSmooth.comp hφ.continuous
  have : IsSmooth J := IsSmooth.of_surjective pr hsurj
  have : IsSmooth (J.comp (K.toSubgroup.comap φ).subtype) := IsSmooth.comp continuous_subtypeVal
  have hKc : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 ‹_›
  have : CompactSpace (K.toSubgroup.comap φ) :=
    isCompact_iff_compactSpace.1 (hφ.isCompact_preimage hKc)
  have hKM : HasUnitProOrder A (K.toSubgroup.comap φ) :=
    hG.hasUnitProOrder_comap hK hKc hφ.isEmbedding
  let p := isProj_smoothAverage (J.comp (K.toSubgroup.comap φ).subtype) hKM
  refine ⟨l ∘ₗ Submodule.subtype _ ∘ₗ Submodule.subtype _ ∘ₗ e.symm.toLinearMap ∘ₗ p.codRestrict,
    fun m hm w ↦ ?_, fun x hx ↦ ?_⟩
  · have h : p.codRestrict (J m w) = p.codRestrict w :=
      Subtype.ext (smoothAverage_apply_apply (J.comp (K.toSubgroup.comap φ).subtype) hKM ⟨m, hm⟩ w)
    simp only [LinearMap.comp_apply, h]
  · have h : p.codRestrict (pr x) = e ⟨x, hx⟩ := by
      rw [← coe_invariantsComap_apply, p.codRestrict_apply_cod]
      rfl
    simp only [LinearMap.comp_apply, h, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      Submodule.subtype_apply]

omit [TopologicalSpace M] [SeparatelyContinuousMul M] in
/-- Let `l` be a smooth linear form that is invariant under a contracting level `K`. If
`l ∘ ρ(φ(a) ^ k)` vanishes on `V^K`, then the `k`-th power of `e_K ∘ ρ^∨(φ a⁻¹)` kills `l`. -/
private theorem invariantsUOperator_smoothDual_pow_apply_eq_zero [IsSmooth ρ]
    (ha : a ∈ Subgroup.center M) {K : OpenSubgroup G}
    [CompactSpace K.toSubgroup] (hK : HasUnitProOrder A K.toSubgroup)
    (hl : K.toSubgroup.IsContractingLevel N N' φ a) {l : ρ.dual.smoothVectors.toSubmodule}
    (hlK : l ∈ invariants (V := ρ.dual.smoothVectors.toSubmodule)
      (ρ.smoothDual.comp K.toSubgroup.subtype)) {k : ℕ}
    (hk : ∀ x ∈ invariants (ρ.comp K.toSubgroup.subtype),
      (l : Dual A V) (ρ (φ (a ^ k)) x) = 0) :
    (ρ.smoothDual.invariantsUOperator K.toSubgroup hK (φ a⁻¹) ^ k) ⟨l, hlK⟩ = 0 := by
  refine (LinearMap.congr_fun (invariantsUOperator_pow (V := ρ.dual.smoothVectors.toSubmodule)
    ρ.smoothDual K.toSubgroup hK (fun c hc ↦ ?_) k) ⟨l, hlK⟩).trans ?_
  rotate_left
  · refine Subtype.ext ?_
    rw [coe_invariantsUOperator_apply, ZeroMemClass.coe_zero]
    have hmem := ρ.smoothDual.uOperator_apply_mem_invariants K.toSubgroup hK (φ a⁻¹ ^ k) l
    refine ρ.smoothDual_ext_of_invariants K hK
      (fun u hu ↦ mem_stabilizer_smoothDual_iff.1 (mem_stabilizer.2
        (mem_invariants_comp_subtype_iff.1 hmem hu))) (fun _ _ _ ↦ rfl) fun v hv ↦ ?_
    rw [uOperator_apply]
    refine (map_smoothAverage_of_forall_apply_eq (ρ.smoothDual.comp K.toSubgroup.subtype) hK
      (Dual.eval A V v ∘ₗ ρ.dual.smoothVectors.toSubmodule.subtype)
      (v := ρ.smoothDual (φ a⁻¹ ^ k) l) fun c ↦ ?_).trans ?_
    · exact congrArg ((ρ.smoothDual (φ a⁻¹ ^ k) l : _) : Dual A V) (hv _ (inv_mem c.property))
    · refine Eq.trans ?_ (hk v fun c ↦ hv c c.property)
      rw [map_pow φ, map_inv, inv_pow]
      refine (smoothDual_apply_coe _ _ _).trans ?_
      rw [inv_inv, map_pow]
  · obtain ⟨n, hn, m, hm, n', hn', h⟩ := hl.exists_eq_mul _ (inv_mem hc)
    refine ⟨n'⁻¹, φ m⁻¹ * n⁻¹, by rw [← inv_inv c, h]; simp [mul_assoc],
      by simpa using (Subgroup.mem_inf.1 (hl.inv_conj_mem _ (inv_mem hn'))).1, fun k ↦ ?_⟩
    simpa [mul_assoc] using inv_mem (conj_mul_mem ha hl hn hm k)

omit [TopologicalSpace M] [SeparatelyContinuousMul M] in
/-- **Linear forms on the Jacquet module are determined by their asymptotic values.** Let `ρ` be an
admissible representation over a noetherian ring. Two linear forms on `W` that agree at
`a ^ k (pr v)`, for every `v` and all large `k`, are equal. -/
theorem eq_of_forall_eventually_apply_eq [IsNoetherianRing A] [IsAdmissible ρ]
    (pr : IntertwiningMap (ρ.comp φ) J) (hsurj : Function.Surjective pr)
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (ha : a ∈ Subgroup.center M) (hl : HasContractingLevels A N N' φ a) {μ μ' : Dual A W}
    (h : ∀ v, ∀ᶠ k : ℕ in atTop, μ (J (a ^ k) (pr v)) = μ' (J (a ^ k) (pr v))) : μ = μ' := by
  refine LinearMap.ext fun w ↦ ?_
  obtain ⟨v, rfl⟩ := hsurj w
  obtain ⟨K, hKc, hK, hKv, hKl⟩ :=
    hasContractingLevels_iff.1 hl _ ((IsSmooth.isOpen_stabilizer (ρ := ρ) v).mem_nhds (one_mem _))
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hKc
  have := IsAdmissible.finite_invariants (ρ := ρ) K hKc
  let U := ρ.invariantsUOperator K.toSubgroup hK (φ a)
  -- `F g` is the difference of the two forms at `g (pr x)`, for `x` in `V^K`.
  let F (g : M) : Dual A (invariants (ρ.comp K.toSubgroup.subtype)) :=
    (μ - μ') ∘ₗ J g ∘ₗ pr.toLinearMap ∘ₗ Submodule.subtype _
  have hF (g : M) (k : ℕ) : (U.dualMap ^ k) (F g) = F (g * a ^ k) := by
    have hpow : U.dualMap ^ k = (U ^ k).dualMap := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ, ih, pow_succ']; rfl
    rw [hpow]
    refine LinearMap.ext fun x ↦ congrArg (μ - μ') ?_
    exact (congrArg (J g) (pr.apply_invariantsUOperator_pow hN ha hK hKl k x)).trans
      (by rw [← mul_apply_eq_comp, ← map_mul]; rfl)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, F (a ^ n) = 0 :=
    (Module.Finite.eventually_linearMap_eq (l := atTop) (F := fun n : ℕ ↦ F (a ^ n))
      (F' := fun _ ↦ 0) fun x ↦ by filter_upwards [h x] with k hk using sub_eq_zero.2 hk).exists
  -- The kernels of the powers of the transpose of `U` are constant from some `m` on.
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance U.dualMap.iterateKer
  have hmem : F (a ^ m)⁻¹ ∈ LinearMap.ker (U.dualMap ^ (m + n)) := by
    rw [LinearMap.mem_ker, hF, pow_add, inv_mul_cancel_left, hn]
  have h0 : F 1 = 0 := by
    rw [← inv_mul_cancel (a ^ m), ← hF]
    exact (hm (m + n) (Nat.le_add_right m n)).ge hmem
  have hv : v ∈ invariants (ρ.comp K.toSubgroup.subtype) :=
    fun c ↦ mem_stabilizer.1 (hKv c.property)
  have := LinearMap.congr_fun h0 ⟨v, hv⟩
  exact sub_eq_zero.1 (by simpa [F] using this)

variable [IsArtinianRing A] [IsAdmissible ρ]

omit [IsTopologicalGroup G] [TopologicalSpace M] [SeparatelyContinuousMul M] in
/-- For an admissible representation, `V^K` is finitely generated, so each of its endomorphisms is
stable. -/
private theorem finite_and_isStable (K : OpenSubgroup G)
    (hKc : IsCompact (K : Set G)) (T : End A (invariants (ρ.comp K.toSubgroup.subtype))) :
    Module.Finite A (invariants (ρ.comp K.toSubgroup.subtype)) ∧ T.IsStable :=
  have := IsAdmissible.finite_invariants (ρ := ρ) K hKc
  ⟨this, End.isStable_of_isArtinian_of_isNoetherian T⟩

variable (pr : IntertwiningMap (ρ.comp φ) J) (hsurj : Function.Surjective pr)
  (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
  (hφ : IsClosedEmbedding φ) (ha : a ∈ Subgroup.center M) (hl : HasContractingLevels A N N' φ a)

include hsurj hker hφ ha hl in
/-- For a linear form `l` fixed by a contracting level `K`, there is a smooth linear form on `W`
that agrees with `l` at `a ^ k (pr v)` for all large `k`, and on the range of the `c`-th power of
`U = e_K ∘ ρ(φ a)` as soon as the ranges of the powers of `U` are constant from `c` on. -/
private theorem exists_smoothDual_of_isContractingLevel (l : Dual A V) (K : OpenSubgroup G)
    [CompactSpace K.toSubgroup] (hK : HasUnitProOrder A K.toSubgroup)
    (hKl : K.toSubgroup.IsContractingLevel N N' φ a)
    (hlK : ∀ c ∈ K.toSubgroup, ∀ v, l (ρ c v) = l v) {c : ℕ}
    (hc : ⨅ n : ℕ, LinearMap.range (ρ.invariantsUOperator K.toSubgroup hK (φ a) ^ n) =
      LinearMap.range (ρ.invariantsUOperator K.toSubgroup hK (φ a) ^ c)) :
    ∃ μ : J.dual.smoothVectors.toSubmodule,
      (∀ v, ∀ᶠ k : ℕ in atTop, (μ : Dual A W) (J (a ^ k) (pr v)) = l (ρ (φ (a ^ k)) v)) ∧
      ∀ x, (μ : Dual A W) (pr ((ρ.invariantsUOperator K.toSubgroup hK (φ a) ^ c) x : V)) =
        l ((ρ.invariantsUOperator K.toSubgroup hK (φ a) ^ c) x : V) := by
  obtain ⟨_, hU⟩ := finite_and_isStable (ρ := ρ) K (isCompact_iff_compactSpace.2 ‹_›)
    (ρ.invariantsUOperator K.toSubgroup hK (φ a))
  obtain ⟨μ, hμK, hμ⟩ := exists_dual_of_isContractingLevel hl.hasCofinalUnitProOrder pr hsurj hker
    hφ ha K hK hKl hU l
  have hμc (x) : μ (pr ((ρ.invariantsUOperator K.toSubgroup hK (φ a) ^ c) x : V)) =
      l ((ρ.invariantsUOperator K.toSubgroup hK (φ a) ^ c) x : V) := hμ _ (hc.ge ⟨x, rfl⟩)
  refine ⟨⟨μ, mem_smoothVectors_iff_exists_openSubgroup.2
    ⟨K.comap φ hφ.continuous, fun m hm ↦ mem_stabilizer.2 (LinearMap.ext fun w ↦ ?_)⟩⟩,
    fun v ↦ ?_, hμc⟩
  · exact hμK m⁻¹ (inv_mem hm) w
  · filter_upwards [pr.eventually_apply_uOperator_eq hker.ge hK hKl hμK v,
      eventually_uOperator_mem_range (ρ := ρ) ha hK hKl c v] with k hk ⟨y, hy⟩
    rw [← hk, ← hy, hμc, hy, uOperator_apply, map_pow φ, map_pow ρ]
    exact map_smoothAverage_of_forall_apply_eq (ρ.comp K.toSubgroup.subtype) hK l
      (v := (ρ (φ a) ^ k) v) fun c ↦ hlK c c.property _

include hsurj hker hφ ha hl in
/-- For every smooth linear form `l` on `V` there is a smooth linear form on `W` whose value at
`a ^ k (pr v)` is `l (φ(a) ^ k v)` for every `v` and all large `k`. -/
theorem exists_smoothDual_forall_eventually_apply_eq (l : ρ.dual.smoothVectors.toSubmodule) :
    ∃ μ : J.dual.smoothVectors.toSubmodule, ∀ v, ∀ᶠ k : ℕ in atTop,
      (μ : Dual A W) (J (a ^ k) (pr v)) = (l : Dual A V) (ρ (φ (a ^ k)) v) := by
  obtain ⟨K, hKc, hK, hKv, hKl⟩ :=
    hasContractingLevels_iff.1 hl _
      ((IsSmooth.isOpen_stabilizer (ρ := ρ.smoothDual) l).mem_nhds (one_mem _))
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hKc
  have hU := (finite_and_isStable (ρ := ρ) K hKc (ρ.invariantsUOperator K.toSubgroup hK (φ a))).2
  obtain ⟨c, hc⟩ := hU.eventually_iInf_range_pow_eq.exists
  obtain ⟨μ, hμ, _⟩ := pr.exists_smoothDual_of_isContractingLevel hsurj hker hφ ha hl l K hK hKl
    (fun c hc ↦ mem_stabilizer_smoothDual_iff.1 (hKv hc)) hc
  exact ⟨μ, hμ⟩

/-- **Casselman's map** `V^∨ → W^∨`. It sends a smooth linear form `l` to the unique smooth linear
form on `W` whose value at `a ^ k (pr v)` is `l (φ(a) ^ k v)` for every `v` and all large `k`. -/
noncomputable def casselmanMap : IntertwiningMap (ρ.smoothDual.comp φ) J.smoothDual where
  toFun l := (pr.exists_smoothDual_forall_eventually_apply_eq hsurj hker hφ ha hl l).choose
  map_add' l l' := by
    have h := fun l ↦
      (pr.exists_smoothDual_forall_eventually_apply_eq hsurj hker hφ ha hl l).choose_spec
    refine Subtype.ext (pr.eq_of_forall_eventually_apply_eq hsurj hker.ge ha hl fun v ↦ ?_)
    filter_upwards [h (l + l') v, h l v, h l' v] with k h₁ h₂ h₃
    simp only [h₁, Submodule.coe_add, LinearMap.add_apply, h₂, h₃]
  map_smul' c l := by
    have h := fun l ↦
      (pr.exists_smoothDual_forall_eventually_apply_eq hsurj hker hφ ha hl l).choose_spec
    refine Subtype.ext (pr.eq_of_forall_eventually_apply_eq hsurj hker.ge ha hl fun v ↦ ?_)
    filter_upwards [h (c • l) v, h l v] with k h₁ h₂
    simp only [h₁, SetLike.val_smul, LinearMap.smul_apply, h₂, RingHom.id_apply]
  isIntertwining' m := by
    have h := fun l ↦
      (pr.exists_smoothDual_forall_eventually_apply_eq hsurj hker hφ ha hl l).choose_spec
    refine LinearMap.ext fun l ↦ Subtype.ext
      (pr.eq_of_forall_eventually_apply_eq hsurj hker.ge ha hl fun v ↦ ?_)
    filter_upwards [h (ρ.smoothDual (φ m) l) v, h l (ρ (φ m⁻¹) v)] with k h₁ h₂
    have hm : m⁻¹ * a ^ k = a ^ k * m⁻¹ := Subgroup.mem_center_iff.1 (pow_mem ha k) m⁻¹
    have hJ : J m⁻¹ (J (a ^ k) (pr v)) = J (a ^ k) (pr (ρ (φ m⁻¹) v)) := by
      rw [← mul_apply_eq_comp, ← map_mul, hm, map_mul, mul_apply_eq_comp]
      exact congrArg _ (pr.isIntertwining _ _ m⁻¹ v).symm
    refine h₁.trans (Eq.trans ?_ ((congrArg _ hJ).trans h₂).symm)
    rw [smoothDual_apply_coe, ← map_inv, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul,
      ← map_mul, ← map_mul, ← map_mul, hm]

/-- The defining property of `casselmanMap`: its value at `l` agrees with `l` at `a ^ k (pr v)` for
all large `k`. -/
theorem eventually_casselmanMap_apply_eq (l : ρ.dual.smoothVectors.toSubmodule) (v : V) :
    ∀ᶠ k : ℕ in atTop, (pr.casselmanMap hsurj hker hφ ha hl l : Dual A W) (J (a ^ k) (pr v)) =
      (l : Dual A V) (ρ (φ (a ^ k)) v) :=
  (pr.exists_smoothDual_forall_eventually_apply_eq hsurj hker hφ ha hl l).choose_spec v

/-- A smooth linear form on `W` that agrees with `l` at `a ^ k (pr v)`, for every `v` and all large
`k`, is the value of `casselmanMap` at `l`. -/
theorem casselmanMap_apply_eq_of_forall_eventually {l : ρ.dual.smoothVectors.toSubmodule}
    {μ : J.dual.smoothVectors.toSubmodule}
    (h : ∀ v, ∀ᶠ k : ℕ in atTop,
      (μ : Dual A W) (J (a ^ k) (pr v)) = (l : Dual A V) (ρ (φ (a ^ k)) v)) :
    pr.casselmanMap hsurj hker hφ ha hl l = μ :=
  Subtype.ext (pr.eq_of_forall_eventually_apply_eq hsurj hker.ge ha hl fun v ↦ by
    filter_upwards [pr.eventually_casselmanMap_apply_eq hsurj hker hφ ha hl l v, h v] with k h₁ h₂
    rw [h₁, h₂])

/-- **Casselman's map is surjective.** A smooth linear form `μ` on `W` that is fixed by `φ⁻¹(K)` for
a contracting level `K` is the image of `μ ∘ pr ∘ e_K`. -/
theorem casselmanMap_surjective : Function.Surjective (pr.casselmanMap hsurj hker hφ ha hl) := by
  intro μ
  have : IsSmooth (ρ.comp φ) := IsSmooth.comp hφ.continuous
  have : IsSmooth J := IsSmooth.of_surjective pr hsurj
  have hμ := (IsSmooth.isOpen_stabilizer (ρ := J.smoothDual) μ).mem_nhds (one_mem _)
  rw [hφ.isInducing.nhds_eq_comap, map_one, mem_comap] at hμ
  obtain ⟨U, hU, hUμ⟩ := hμ
  obtain ⟨K, hKc, hK, hKU, hKl⟩ := hasContractingLevels_iff.1 hl U hU
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hKc
  refine ⟨⟨((μ : Dual A W) ∘ₗ pr.toLinearMap) ∘ₗ smoothAverage (ρ.comp K.toSubgroup.subtype) hK,
    ρ.comp_smoothAverage_mem_smoothVectors_dual K hK _⟩,
    pr.casselmanMap_apply_eq_of_forall_eventually hsurj hker hφ ha hl fun v ↦ ?_⟩
  filter_upwards [pr.eventually_apply_uOperator_eq hker.ge hK hKl (μ := μ)
    (fun m hm ↦ mem_stabilizer_smoothDual_iff.1 (hUμ (hKU hm))) v] with k hk
  rw [← hk, uOperator_apply, map_pow φ]
  rfl

/-- **The range of validity of Casselman's formula.** For a contracting level `K` there is one
exponent `c` such that the value of `casselmanMap` at `l` agrees with `l` at `a ^ c * b`, for all
vectors and smooth linear forms fixed by `K` and all central `b` for which `φ(b)⁻¹` conjugates
`K ∩ N'` into `K`. -/
theorem exists_forall_casselmanMap_apply_eq (K : OpenSubgroup G) (hKc : IsCompact (K : Set G))
    (hK : HasUnitProOrder A K) (hKl : K.toSubgroup.IsContractingLevel N N' φ a) :
    ∃ c : ℕ, ∀ b ∈ Subgroup.center M,
      (∀ n' ∈ K.toSubgroup ⊓ N', (φ b)⁻¹ * n' * φ b ∈ K) →
      ∀ l : ρ.dual.smoothVectors.toSubmodule, K.toSubgroup ≤ ρ.smoothDual.stabilizer l →
      ∀ v : V, K.toSubgroup ≤ ρ.stabilizer v →
        (pr.casselmanMap hsurj hker hφ ha hl l : Dual A W) (J (a ^ c * b) (pr v)) =
          (l : Dual A V) (ρ (φ (a ^ c * b)) v) := by
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hKc
  have hU := (finite_and_isStable (ρ := ρ) K hKc (ρ.invariantsUOperator K.toSubgroup hK (φ a))).2
  obtain ⟨c, hc⟩ := hU.eventually_iInf_range_pow_eq.exists
  refine ⟨c, fun b hb hbN' l hl' v hv ↦ ?_⟩
  have hlK (u : G) (hu : u ∈ K.toSubgroup) (x : V) : (l : Dual A V) (ρ u x) = (l : Dual A V) x :=
    mem_stabilizer_smoothDual_iff.1 (hl' hu) x
  have hvK : v ∈ invariants (ρ.comp K.toSubgroup.subtype) :=
    fun u ↦ mem_stabilizer.1 (hv u.property)
  obtain ⟨μ, hμ, hμc⟩ := pr.exists_smoothDual_of_isContractingLevel hsurj hker hφ ha hl l K hK hKl
    hlK hc
  rw [pr.casselmanMap_apply_eq_of_forall_eventually hsurj hker hφ ha hl hμ]
  let x : invariants (ρ.comp K.toSubgroup.subtype) :=
    ⟨_, ρ.uOperator_apply_mem_invariants K.toSubgroup hK (φ b) v⟩
  -- `pr` carries `U_b v` to `b (pr v)`, and `U_a ^ c (U_b v) = U_{a ^ c b} v`.
  have hx : pr (x : V) = J b (pr v) := by
    refine pr.map_uOperator_apply (L := (K.toSubgroup ⊓ N' : Subgroup G)) hker.ge hK
      (fun u hu ↦ ?_) (fun m hm ↦ ?_) hbN' hvK
    · obtain ⟨n, hn, h⟩ := hKl.exists_eq_mul u hu
      exact ⟨n, (Subgroup.mem_inf.1 hn).2, h⟩
    · rwa [← Subgroup.mem_center_iff.1 (inv_mem hb) m, inv_mul_cancel_right]
  have hUx : ((ρ.invariantsUOperator K.toSubgroup hK (φ a) ^ c) x : V) =
      ρ.uOperator K.toSubgroup hK (φ (a ^ c * b)) v := by
    rw [invariantsUOperator_pow_eq ha hK hKl, coe_invariantsUOperator_apply, map_mul, map_pow]
    refine ρ.uOperator_uOperator_apply K.toSubgroup hK (fun u hu ↦ ?_) hvK
    obtain ⟨n, hn, m, hm, n', hn', h⟩ := hKl.exists_eq_mul u hu
    exact ⟨n * φ m, n', h, conj_mul_mem ha hKl hn hm c, hbN' n' hn'⟩
  have h := hμc x
  rw [pr.apply_invariantsUOperator_pow hker.ge ha hK hKl, hx, hUx, uOperator_apply] at h
  rw [map_mul, mul_apply_eq_comp, h]
  exact map_smoothAverage_of_forall_apply_eq (ρ.comp K.toSubgroup.subtype) hK (l : Dual A V)
    (v := ρ (φ (a ^ c * b)) v) fun u ↦ hlK u u.property _

variable {J' : Representation A M W'} (pr' : IntertwiningMap (ρ.smoothDual.comp φ) J')
  (hker' : LinearMap.ker pr'.toLinearMap =
    Coinvariants.ker (V := ρ.dual.smoothVectors.toSubmodule) (ρ.smoothDual.comp N'.subtype))

include hker' in
/-- **The kernel of Casselman's map** is the kernel `V^∨(N')` of the projection of `V^∨` onto its
Jacquet module along `N'`. -/
theorem ker_casselmanMap : LinearMap.ker (pr.casselmanMap hsurj hker hφ ha hl).toLinearMap =
    LinearMap.ker pr'.toLinearMap := by
  refine le_antisymm (fun l hl0 ↦ ?_) ?_
  · replace hl0 : pr.casselmanMap hsurj hker hφ ha hl l = 0 := hl0
    obtain ⟨K, hKc, hK, hKl, hKL⟩ :=
      hasContractingLevels_iff.1 hl _
        ((IsSmooth.isOpen_stabilizer (ρ := ρ.smoothDual) l).mem_nhds (one_mem _))
    have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hKc
    have := (finite_and_isStable (ρ := ρ) K hKc 0).1
    have hlK : l ∈ invariants (V := ρ.dual.smoothVectors.toSubmodule)
        (ρ.smoothDual.comp K.toSubgroup.subtype) :=
      mem_invariants_comp_subtype_iff.2 fun c hc ↦ mem_stabilizer.1 (hKl hc)
    -- `l ∘ ρ(φ a ^ k)` vanishes on `V^K` for some `k`
    obtain ⟨k, hk⟩ := (Module.Finite.eventually_linearMap_eq (l := atTop) (F' := fun _ ↦ 0)
      (F := fun k : ℕ ↦ (l : Dual A V) ∘ₗ ρ (φ (a ^ k)) ∘ₗ
        (invariants (ρ.comp K.toSubgroup.subtype)).subtype) fun x ↦ by
        filter_upwards [pr.eventually_casselmanMap_apply_eq hsurj hker hφ ha hl l x] with k hk
        rw [hl0] at hk
        exact hk.symm).exists
    refine (pr'.apply_eq_zero_iff_exists_invariantsUOperator_pow_apply_eq_zero
      (L := (K.toSubgroup ⊓ N : Subgroup G)) (a := a⁻¹) hker' hK (fun c hc ↦ ?_)
      (fun _ h ↦ (Subgroup.mem_inf.1 h).1) (fun m hm ↦ ?_) (fun n hn ↦ ?_) (fun n hn ↦ ?_)
      (fun n hn ↦ ?_) ⟨l, hlK⟩).2
      ⟨k, invariantsUOperator_smoothDual_pow_apply_eq_zero ha hK hKL hlK
        fun x hx ↦ LinearMap.congr_fun hk ⟨x, hx⟩⟩
    · obtain ⟨n, hn, m, hm, n', hn', h⟩ := hKL.exists_eq_mul _ (inv_mem hc)
      exact ⟨_, inv_mem hn', _, inv_mem hm, _, inv_mem hn, by
        rw [← inv_inv c, h]; simp [mul_assoc]⟩
    · rwa [← Subgroup.mem_center_iff.1 (inv_mem (inv_mem ha)) m, inv_mul_cancel_right]
    · simpa using hKL.inv_conj_mem n hn
    · simpa using hKL.conj_mem n hn
    · simpa using hKL.exists_inv_pow_conj_mem n hn
  · rw [hker', Coinvariants.ker, Submodule.span_le]
    rintro _ ⟨⟨n', l⟩, rfl⟩
    refine (map_sub (pr.casselmanMap hsurj hker hφ ha hl) _ _).trans (sub_eq_zero.2 ?_)
    refine pr.casselmanMap_apply_eq_of_forall_eventually hsurj hker hφ ha hl fun v ↦ ?_
    filter_upwards [pr.eventually_casselmanMap_apply_eq hsurj hker hφ ha hl l v,
      (hl.tendsto_inv_pow_conj (inv_mem n'.property)).eventually
        ((IsSmooth.isOpen_stabilizer (ρ := ρ) v).mem_nhds (one_mem _))] with k hk hn'
    refine hk.trans (congrArg (l : Dual A V) ?_ : _ = (l : Dual A V) (ρ (n' : G)⁻¹ _))
    conv_lhs => rw [← mem_stabilizer.1 hn']
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, map_pow φ]
    simp only [mul_assoc, mul_inv_cancel_left]

end Pairing

end Representation.IntertwiningMap
