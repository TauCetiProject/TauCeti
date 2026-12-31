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
import TauCeti.LinearAlgebra.Dual.Exp
import TauCeti.LinearAlgebra.Span.Eventual
import TauCeti.RepresentationTheory.Smooth.Dual.Invariants

/-!
# Canonical lifting and Casselman's map on smooth linear forms

Let `ρ` be an admissible representation of `G` on `V` over a commutative Artinian ring `A`, let
`φ : M → G` be a closed embedding, and let `N`, `N'` be subgroups of `G`. In the main example `M` is
a Levi factor of a parabolic subgroup `P = M N` and `N'` is the unipotent radical of the opposite
parabolic. Let `pr : V → W` be a surjective intertwining map of representations of `M` with kernel
`V(N)`, a model of the Jacquet module `V_N`. Assume that `N` and `N'` have cofinally many
contracting levels for a central element `a` of `M` (`TauCeti.HasCofinalContractingLevels`): every
neighbourhood of the identity contains a compact open subgroup `K` whose pro-order is invertible in
`A` and which is a contracting level (`Subgroup.IsContractingLevel`). Only such `K` are used below.

A smooth linear form `l` on `V` need not vanish on `V(N)`, so it does not descend to `W`. But there
is exactly one smooth linear form `μ` on `W` with `μ (a ^ k (pr v)) = l (φ(a) ^ k v)` for every
`v` and all large `k`. To construct it, take such a `K` that fixes `l`. The projection
maps the stable range of `U = e_K ∘ ρ(φ a)` on `V^K` bijectively onto the vectors of `W` fixed by
`φ⁻¹(K)`; the inverse is Casselman's canonical lifting. Then `μ` is the projection of `W` onto these
vectors, followed by the lifting and by `l`.

The map `l ↦ μ` is a surjection from `V^∨` to `W^∨` that commutes with `M`. Let `pr' : V^∨ → W'` be
an intertwining map of representations of `M` with kernel `V^∨(N')`, for instance the projection
onto the Jacquet module of `V^∨` along `N'`. Then `l ↦ μ` has the same kernel as `pr'`. So it
identifies the Jacquet module of `V^∨` along `N'` with the smooth dual of `V_N`.

## Main definitions

* `Representation.IntertwiningMap.casselmanMap`: the map `l ↦ μ`.

## Main results

* `Representation.IntertwiningMap.eq_of_forall_eventually_apply_eq`: a linear form on `W` is
  determined by its values at `a ^ k (pr v)` for large `k`.
* `Representation.IntertwiningMap.exists_forall_casselmanMap_apply_eq`: for vectors and smooth
  linear forms fixed by `K`, the formula for `μ` holds at `a ^ c * b`, with `c` depending only on
  `K`, for every `b` such that `b⁻¹` conjugates `φ⁻¹(K)` into itself and `φ(b)⁻¹` conjugates `K ∩
  N'` into `K`.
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

/-- Let `μ` be a linear form on `W` that is invariant under `φ⁻¹(K)`. For large `k`, averaging
`ρ(φ(a) ^ k) v` over `K` does not change the value of `μ ∘ pr`. -/
private theorem eventually_apply_uOperator_eq [SeparatelyContinuousMul G] [IsSmooth ρ]
    [CompactSpace K] (pr : IntertwiningMap (ρ.comp φ) J)
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hK : HasUnitProOrder A K) (hl : K.IsContractingLevel N N' φ a) {μ : Dual A W}
    (hμ : ∀ m ∈ K.comap φ, ∀ w, μ (J m w) = μ w) (v : V) :
    ∀ᶠ k : ℕ in atTop, μ (pr (ρ.uOperator K hK (φ a ^ k) v)) = μ (J (a ^ k) (pr v)) := by
  filter_upwards [ρ.eventually_forall_apply_pow_apply_eq_of_isContractingLevel hl v] with k hk
  have hpr (m : M) (x : V) : pr (ρ (φ m) x) = J m (pr x) := pr.isIntertwining _ _ m x
  have h := ρ.map_smoothAverage_apply_of_exists_eq_mul (L := (K ⊓ N' : Subgroup G)) hK
    (fun c hc ↦ (hl.exists_eq_mul c hc).imp fun _ h ↦ h.imp_left fun hn ↦ (Subgroup.mem_inf.1 hn).2)
    (μ ∘ₗ pr.toLinearMap) (hN.trans (LinearMap.ker_le_ker_comp _ _))
    (fun m hm ↦ by simp only [LinearMap.comp_apply, toLinearMap_apply, hpr, hμ m hm]) hk
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, toLinearMap_apply, toLinearMap_apply,
    ← uOperator_apply, ← map_pow φ, hpr, map_pow φ] at h

section Pairing

variable [SeparatelyContinuousMul G] [TopologicalSpace M] [SeparatelyContinuousMul M]

/-- Let `K` be a contracting level such that `U = e_K ∘ ρ(φ a)` is stable on `V^K`. For every linear
form `l` on `V` there is a smooth linear form on `W` that is invariant under `φ⁻¹(K)` and agrees
with `l` on the stable range of `U`: project `W` onto the invariants of `φ⁻¹(K)`, lift to the stable
range, and apply `l`. -/
private theorem exists_smoothDual_of_isStable [IsSmooth ρ]
    (hG : HasCofinalUnitProOrder A G) (pr : IntertwiningMap (ρ.comp φ) J)
    (hsurj : Function.Surjective pr)
    (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
    (hφ : IsClosedEmbedding φ) (ha : a ∈ Subgroup.center M)
    (K : OpenSubgroup G) [CompactSpace K.toSubgroup] (hK : HasUnitProOrder A K.toSubgroup)
    (hl : K.toSubgroup.IsContractingLevel N N' φ a)
    (hT : (ρ.invariantsUOperator K.toSubgroup hK (φ a)).IsStable) (l : Dual A V) :
    ∃ μ : J.dual.smoothVectors.toSubmodule,
      (∀ m ∈ K.toSubgroup.comap φ, ∀ w, (μ : Dual A W) (J m w) = (μ : Dual A W) w) ∧
      ∀ x : invariants (ρ.comp K.toSubgroup.subtype),
        x ∈ ⨅ n : ℕ, LinearMap.range (ρ.invariantsUOperator K.toSubgroup hK (φ a) ^ n) →
          (μ : Dual A W) (pr x) = l x := by
  have hbij := pr.invariantsComap_domRestrict_bijective_of_isStable (K := K.toSubgroup)
    (L := (K.toSubgroup ⊓ N' : Subgroup G)) (a := a) hsurj hker hK hl.exists_eq_mul
    (fun _ h ↦ (Subgroup.mem_inf.1 h).1)
    (Subgroup.center_le_normalizer _ ha) hl.conj_mem hl.inv_conj_mem hl.exists_pow_conj_mem
    hl.exists_forall_inv_pow_conj_mem 1 (one_smul _ _).symm hT
  let e := LinearEquiv.ofBijective _ hbij
  have : IsSmooth (ρ.comp φ) := IsSmooth.comp hφ.continuous
  have : IsSmooth J := IsSmooth.of_surjective pr hsurj
  have := hG.isTopologicalGroup
  have := hG.nonarchimedeanGroup
  have hKc : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 ‹_›
  have : CompactSpace (K.comap φ hφ.continuous) :=
    isCompact_iff_compactSpace.1 (hφ.isCompact_preimage hKc)
  -- Extend the form `l ∘ e⁻¹` on the invariants of `φ⁻¹(K)` to a smooth form on `W`.
  let d := J.smoothDualInvariantsEquiv (K.comap φ hφ.continuous)
    (hK.comap hKc hφ.isEmbedding)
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
  -- The `k`-th power of the operator of `φ a⁻¹` is the operator of `φ a⁻¹ ^ k`.
  rw [invariantsUOperator_pow (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual K.toSubgroup hK
    (Subgroup.exists_eq_mul_forall_inv_pow_conj_mem (N := N')
      (L := (K.toSubgroup ⊓ N : Subgroup G)) (fun _ ↦ hl.exists_eq_mul_symm)
      (fun _ h ↦ (Subgroup.mem_inf.1 h).1)
      (fun m ↦ (Subgroup.mem_normalizer_iff''.1 (Subgroup.center_le_normalizer _ (inv_mem ha)) m).1)
      hl.map_inv_conj_mem hl.inv_map_inv_conj_mem) k]
  refine Subtype.ext ?_
  rw [coe_invariantsUOperator_apply, ZeroMemClass.coe_zero]
  have hmem := ρ.smoothDual.uOperator_apply_mem_invariants K.toSubgroup hK (φ a⁻¹ ^ k) l
  -- A form fixed by `K` is zero if it vanishes on `V^K`, where averaging does not change it.
  refine ρ.smoothDual_ext_of_invariants K hK
    (fun u hu ↦ mem_stabilizer_smoothDual_iff.1 (mem_invariants_comp_subtype_iff.1 hmem hu))
    (fun _ _ _ ↦ by simp only [ZeroMemClass.coe_zero, LinearMap.zero_apply]) fun v hv ↦ ?_
  have havg := map_smoothAverage_of_forall_apply_eq (ρ.smoothDual.comp K.toSubgroup.subtype) hK
    (Dual.eval A V v ∘ₗ ρ.dual.smoothVectors.toSubmodule.subtype)
    (v := ρ.smoothDual (φ a⁻¹ ^ k) l) fun c ↦ by
      simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
        Submodule.subtype_apply, Dual.eval_apply]
      rw [smoothDual_apply_coe, hv _ (inv_mem c.property)]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, Dual.eval_apply] at havg
  rw [uOperator_apply, havg, ZeroMemClass.coe_zero, LinearMap.zero_apply]
  rw [smoothDual_apply_coe, map_inv φ, inv_pow, inv_inv, ← map_pow φ]
  exact hk v (mem_invariants_comp_subtype_iff.2 fun u hu ↦ mem_stabilizer.2 (hv u hu))

omit [TopologicalSpace M] [SeparatelyContinuousMul M] in
/-- **Linear forms on the Jacquet module are determined by their asymptotic values.** Let `ρ` be an
admissible representation over a noetherian ring. Two linear forms on `W` that agree at
`a ^ k (pr v)`, for every `v` and all large `k`, are equal. -/
theorem eq_of_forall_eventually_apply_eq [IsNoetherianRing A] [IsAdmissible ρ]
    (pr : IntertwiningMap (ρ.comp φ) J) (hsurj : Function.Surjective pr)
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (ha : a ∈ Subgroup.center M) (hl : HasCofinalContractingLevels A N N' φ a) {μ μ' : Dual A W}
    (h : ∀ v, ∀ᶠ k : ℕ in atTop, μ (J (a ^ k) (pr v)) = μ' (J (a ^ k) (pr v))) : μ = μ' := by
  refine LinearMap.ext fun w ↦ ?_
  obtain ⟨v, rfl⟩ := hsurj w
  obtain ⟨K, hKc, hK, hKv, hKl⟩ :=
    hasCofinalContractingLevels_iff.1 hl _
      ((IsSmooth.isOpen_stabilizer (ρ := ρ) v).mem_nhds (one_mem _))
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
    rw [pr.map_invariantsUOperator_pow_apply_of_isContractingLevel hN hK hKl
      (fun m ↦ (Subgroup.mem_normalizer_iff''.1 (Subgroup.center_le_normalizer _ ha) m).1) k x,
      map_mul, mul_apply_eq_comp]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, F (a ^ n) = 0 :=
    (Module.Finite.eventually_linearMap_eq (l := atTop) (F := fun n : ℕ ↦ F (a ^ n))
      (F' := fun _ ↦ 0) fun x ↦ by
        filter_upwards [h x] with k hk
        simp only [F, LinearMap.comp_apply, Submodule.subtype_apply, toLinearMap_apply,
          LinearMap.sub_apply, LinearMap.zero_apply, hk, sub_self]).exists
  -- The kernels of the powers of the transpose of `U` are constant from some `m` on.
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance U.dualMap.iterateKer
  have hm := hm (m + n) (Nat.le_add_right m n)
  simp only [LinearMap.iterateKer_coe] at hm
  have hmem : F (a ^ m)⁻¹ ∈ LinearMap.ker (U.dualMap ^ (m + n)) := by
    rw [LinearMap.mem_ker, hF, pow_add, inv_mul_cancel_left, hn]
  have h0 : F 1 = 0 := by
    rw [← inv_mul_cancel (a ^ m), ← hF]
    exact LinearMap.mem_ker.1 (hm.ge hmem)
  have hv : v ∈ invariants (ρ.comp K.toSubgroup.subtype) :=
    mem_invariants_comp_subtype_iff.2 hKv
  have := LinearMap.congr_fun h0 ⟨v, hv⟩
  exact sub_eq_zero.1 (by simpa [F] using this)

variable [IsArtinianRing A] [IsAdmissible ρ]

variable (pr : IntertwiningMap (ρ.comp φ) J) (hsurj : Function.Surjective pr)
  (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
  (hφ : IsClosedEmbedding φ) (ha : a ∈ Subgroup.center M)
  (hl : HasCofinalContractingLevels A N N' φ a)

omit [IsArtinianRing A] in
include hsurj hker hφ ha hl in
/-- Let `K` be a compact open contracting level of invertible pro-order such that `U = e_K ∘ ρ(φ a)`
is stable on `V^K`, and let the ranges of the powers of `U` be constant from the exponent `c` on.
For a linear form `l` fixed by `K` there is a smooth linear form on `W` whose value at
`a ^ k (pr v)` is `l (φ(a) ^ k v)` for every `v` and all large `k`, and whose value at `pr y` is
`l y` for every `y` in the range of `U ^ c`. -/
private theorem exists_smoothDual_of_isContractingLevel (l : Dual A V) (K : OpenSubgroup G)
    [CompactSpace K.toSubgroup] (hK : HasUnitProOrder A K.toSubgroup)
    (hKl : K.toSubgroup.IsContractingLevel N N' φ a)
    (hU : (ρ.invariantsUOperator K.toSubgroup hK (φ a)).IsStable)
    (hlK : ∀ c ∈ K.toSubgroup, ∀ v, l (ρ c v) = l v) {c : ℕ}
    (hc : ⨅ n : ℕ, LinearMap.range (ρ.invariantsUOperator K.toSubgroup hK (φ a) ^ n) =
      LinearMap.range (ρ.invariantsUOperator K.toSubgroup hK (φ a) ^ c)) :
    ∃ μ : J.dual.smoothVectors.toSubmodule,
      (∀ v, ∀ᶠ k : ℕ in atTop, (μ : Dual A W) (J (a ^ k) (pr v)) = l (ρ (φ (a ^ k)) v)) ∧
      ∀ x, (μ : Dual A W) (pr ((ρ.invariantsUOperator K.toSubgroup hK (φ a) ^ c) x : V)) =
        l ((ρ.invariantsUOperator K.toSubgroup hK (φ a) ^ c) x : V) := by
  obtain ⟨μ, hμK, hμ⟩ := exists_smoothDual_of_isStable hl.hasCofinalUnitProOrder pr hsurj hker
    hφ ha K hK hKl hU l
  have hμc (x) : (μ : Dual A W) (pr ((ρ.invariantsUOperator K.toSubgroup hK (φ a) ^ c) x : V)) =
      l ((ρ.invariantsUOperator K.toSubgroup hK (φ a) ^ c) x : V) := hμ _ (hc.ge ⟨x, rfl⟩)
  refine ⟨μ, fun v ↦ ?_, hμc⟩
  filter_upwards [pr.eventually_apply_uOperator_eq hker.ge hK hKl hμK v,
    ρ.eventually_exists_invariantsUOperator_pow_apply_eq_of_isContractingLevel hK hKl
      (Subgroup.center_le_normalizer _ ha) c v] with k hk ⟨y, hy⟩
  rw [← hk, ← hy, hμc, hy, uOperator_apply, map_pow φ]
  exact map_smoothAverage_of_forall_apply_eq (ρ.comp K.toSubgroup.subtype) hK l
    (v := ρ (φ a ^ k) v) fun c ↦ hlK c c.property _

include hsurj hker hφ ha hl in
/-- For every smooth linear form `l` on `V` there is a smooth linear form on `W` whose value at
`a ^ k (pr v)` is `l (φ(a) ^ k v)` for every `v` and all large `k`. -/
private theorem exists_smoothDual_forall_eventually_apply_eq
    (l : ρ.dual.smoothVectors.toSubmodule) :
    ∃ μ : J.dual.smoothVectors.toSubmodule, ∀ v, ∀ᶠ k : ℕ in atTop,
      (μ : Dual A W) (J (a ^ k) (pr v)) = (l : Dual A V) (ρ (φ (a ^ k)) v) := by
  obtain ⟨K, hKc, hK, hKv, hKl⟩ :=
    hasCofinalContractingLevels_iff.1 hl _
      ((IsSmooth.isOpen_stabilizer (ρ := ρ.smoothDual) l).mem_nhds (one_mem _))
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hKc
  have := IsAdmissible.finite_invariants (ρ := ρ) K hKc
  have hU := End.isStable_of_isArtinian_of_isNoetherian
    (ρ.invariantsUOperator K.toSubgroup hK (φ a))
  obtain ⟨c, hc⟩ := hU.eventually_iInf_range_pow_eq.exists
  obtain ⟨μ, hμ, _⟩ := pr.exists_smoothDual_of_isContractingLevel hsurj hker hφ ha hl l K hK hKl hU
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
    filter_upwards [h ((ρ.smoothDual.comp φ) m l) v, h l (ρ (φ m⁻¹) v)] with k h₁ h₂
    have hm : Commute m⁻¹ (a ^ k) :=
      (commute_iff_eq _ _).2 (Subgroup.mem_center_iff.1 (pow_mem ha k) m⁻¹)
    have hpr : pr (ρ (φ m⁻¹) v) = J m⁻¹ (pr v) := pr.isIntertwining _ _ m⁻¹ v
    have hJ : J m⁻¹ (J (a ^ k) (pr v)) = J (a ^ k) (pr (ρ (φ m⁻¹) v)) := by
      rw [hpr, Commute.apply_apply (hm.map J)]
    have hρ : ρ (φ m⁻¹) (ρ (φ (a ^ k)) v) = ρ (φ (a ^ k)) (ρ (φ m⁻¹) v) :=
      Commute.apply_apply ((hm.map φ).map ρ) v
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [h₁, MonoidHom.comp_apply, smoothDual_apply_coe, smoothDual_apply_coe, hJ, h₂, ← hρ,
      map_inv φ]

/-- The defining property of `casselmanMap`: the value of the linear form `casselmanMap l` at
`a ^ k (pr v)` is `l (φ(a) ^ k v)` for all large `k`. -/
theorem eventually_casselmanMap_apply_eq (l : ρ.dual.smoothVectors.toSubmodule) (v : V) :
    ∀ᶠ k : ℕ in atTop, (pr.casselmanMap hsurj hker hφ ha hl l : Dual A W) (J (a ^ k) (pr v)) =
      (l : Dual A V) (ρ (φ (a ^ k)) v) :=
  (pr.exists_smoothDual_forall_eventually_apply_eq hsurj hker hφ ha hl l).choose_spec v

/-- A smooth linear form on `W` whose value at `a ^ k (pr v)` is `l (φ(a) ^ k v)`, for every `v` and
all large `k`, is the value of `casselmanMap` at `l`. -/
theorem casselmanMap_apply_eq_of_forall_eventually {l : ρ.dual.smoothVectors.toSubmodule}
    {μ : J.dual.smoothVectors.toSubmodule}
    (h : ∀ v, ∀ᶠ k : ℕ in atTop,
      (μ : Dual A W) (J (a ^ k) (pr v)) = (l : Dual A V) (ρ (φ (a ^ k)) v)) :
    pr.casselmanMap hsurj hker hφ ha hl l = μ :=
  Subtype.ext (pr.eq_of_forall_eventually_apply_eq hsurj hker.ge ha hl fun v ↦ by
    filter_upwards [pr.eventually_casselmanMap_apply_eq hsurj hker hφ ha hl l v, h v] with k h₁ h₂
    rw [h₁, h₂])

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
  filter_upwards [pr.eventually_apply_uOperator_eq hker.ge hK hKl (μ := μ)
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
  have := IsAdmissible.finite_invariants (ρ := ρ) K hKc
  have hU := End.isStable_of_isArtinian_of_isNoetherian
    (ρ.invariantsUOperator K.toSubgroup hK (φ a))
  obtain ⟨c, hc⟩ := hU.eventually_iInf_range_pow_eq.exists
  refine ⟨c, fun b hb hbN' l hl' v hv ↦ ?_⟩
  have hlK (u : G) (hu : u ∈ K.toSubgroup) (x : V) : (l : Dual A V) (ρ u x) = (l : Dual A V) x :=
    mem_stabilizer_smoothDual_iff.1 (hl' hu) x
  have hvK : v ∈ invariants (ρ.comp K.toSubgroup.subtype) :=
    mem_invariants_comp_subtype_iff.2 hv
  obtain ⟨μ, hμ, hμc⟩ := pr.exists_smoothDual_of_isContractingLevel hsurj hker hφ ha hl l K hK hKl
    hU hlK hc
  rw [pr.casselmanMap_apply_eq_of_forall_eventually hsurj hker hφ ha hl hμ]
  let x : invariants (ρ.comp K.toSubgroup.subtype) :=
    ⟨_, ρ.uOperator_apply_mem_invariants K.toSubgroup hK (φ b) v⟩
  -- `pr` carries `U_b v` to `b (pr v)`, and `U_a ^ c (U_b v) = U_{a ^ c b} v`.
  have hx : pr (x : V) = J b (pr v) := by
    refine pr.map_uOperator_apply (L := (K.toSubgroup ⊓ N' : Subgroup G)) hker.ge hK
      (fun u hu ↦ ?_) hb hbN' hvK
    obtain ⟨n, hn, h⟩ := hKl.exists_eq_mul u hu
    exact ⟨n, (Subgroup.mem_inf.1 hn).2, h⟩
  have hUx : ((ρ.invariantsUOperator K.toSubgroup hK (φ a) ^ c) x : V) =
      ρ.uOperator K.toSubgroup hK (φ (a ^ c * b)) v := by
    rw [ρ.invariantsUOperator_pow_of_isContractingLevel hK hKl
      (fun m ↦ (Subgroup.mem_normalizer_iff''.1 (Subgroup.center_le_normalizer _ ha) m).1),
      coe_invariantsUOperator_apply, map_mul, map_pow]
    refine ρ.uOperator_uOperator_apply K.toSubgroup hK (fun u hu ↦ ?_) hvK
    obtain ⟨n, hn, m, hm, n', hn', h⟩ := hKl.exists_eq_mul u hu
    exact ⟨n * φ m, n', h, hKl.pow_conj_mul_mem
      (fun m ↦ (Subgroup.mem_normalizer_iff.1 (Subgroup.center_le_normalizer _ ha) m).1) c hn hm,
      hbN' n' hn'⟩
  have h := hμc x
  rw [pr.map_invariantsUOperator_pow_apply_of_isContractingLevel hker.ge hK hKl
    (fun m ↦ (Subgroup.mem_normalizer_iff''.1 (Subgroup.center_le_normalizer _ ha) m).1),
    hx, hUx, uOperator_apply] at h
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
  · rw [LinearMap.mem_ker, toLinearMap_apply] at hl0
    obtain ⟨K, hKc, hK, hKl, hKL⟩ :=
      hasCofinalContractingLevels_iff.1 hl _
        ((IsSmooth.isOpen_stabilizer (ρ := ρ.smoothDual) l).mem_nhds (one_mem _))
    have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.1 hKc
    have := IsAdmissible.finite_invariants (ρ := ρ) K hKc
    have hlK : l ∈ invariants (V := ρ.dual.smoothVectors.toSubmodule)
        (ρ.smoothDual.comp K.toSubgroup.subtype) :=
      mem_invariants_comp_subtype_iff.2 hKl
    -- `l ∘ ρ(φ a ^ k)` vanishes on `V^K` for some `k`
    obtain ⟨k, hk⟩ := (Module.Finite.eventually_linearMap_eq (l := atTop) (F' := fun _ ↦ 0)
      (F := fun k : ℕ ↦ (l : Dual A V) ∘ₗ ρ (φ (a ^ k)) ∘ₗ
        (invariants (ρ.comp K.toSubgroup.subtype)).subtype) fun x ↦ by
        filter_upwards [pr.eventually_casselmanMap_apply_eq hsurj hker hφ ha hl l x] with k hk
        rw [hl0, ZeroMemClass.coe_zero, LinearMap.zero_apply] at hk
        simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.zero_apply, hk]).exists
    refine (pr'.apply_eq_zero_iff_exists_invariantsUOperator_pow_apply_eq_zero
      (L := (K.toSubgroup ⊓ N : Subgroup G)) (a := a⁻¹) hker' hK
      (fun _ ↦ hKL.exists_eq_mul_symm) (fun _ h ↦ (Subgroup.mem_inf.1 h).1)
      (fun m ↦ (Subgroup.mem_normalizer_iff''.1 (Subgroup.center_le_normalizer _ (inv_mem ha)) m).1)
      hKL.map_inv_conj_mem hKL.inv_map_inv_conj_mem hKL.exists_map_inv_pow_conj_mem ⟨l, hlK⟩).2
      ⟨k, invariantsUOperator_smoothDual_pow_apply_eq_zero ha hK hKL hlK
        fun x hx ↦ by simpa only [LinearMap.comp_apply, Submodule.subtype_apply,
          LinearMap.zero_apply] using LinearMap.congr_fun hk ⟨x, hx⟩⟩
  · rw [hker', Coinvariants.ker, Submodule.span_le]
    rintro _ ⟨⟨n', l⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, toLinearMap_apply, map_sub, sub_eq_zero]
    refine pr.casselmanMap_apply_eq_of_forall_eventually hsurj hker hφ ha hl fun v ↦ ?_
    filter_upwards [pr.eventually_casselmanMap_apply_eq hsurj hker hφ ha hl l v,
      (hl.tendsto_inv_pow_conj (inv_mem n'.property)).eventually
        ((IsSmooth.isOpen_stabilizer (ρ := ρ) v).mem_nhds (one_mem _))] with k hk hn'
    have hfix : ρ (φ (a ^ k)) v = ρ (n' : G)⁻¹ (ρ (φ (a ^ k)) v) := by
      conv_lhs => rw [← mem_stabilizer.1 hn']
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, map_pow φ]
      simp only [mul_assoc, mul_inv_cancel_left]
    rw [hk, MonoidHom.comp_apply, Subgroup.coe_subtype, smoothDual_apply_coe, ← hfix]

end Pairing

end Representation.IntertwiningMap
