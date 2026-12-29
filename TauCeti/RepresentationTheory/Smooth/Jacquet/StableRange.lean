/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Contraction
public import TauCeti.Topology.Algebra.Group.IwahoriFactorization
import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Jacquet's lemma on invariants and the canonical lifting

Let `ρ` be a smooth representation of `G` on an `A`-module `V`, let `φ : M → G` be a homomorphism,
and let `pr : V → W` be a surjective `M`-equivariant map with kernel `V(N)`, for instance the
projection onto the Jacquet module `V_N`. Let `K` be a compact open subgroup of `G`, of pro-order
invertible in `A`, with an Iwahori factorization `K = (K ∩ N) φ(K_M) (K ∩ N')`, where
`K_M = φ⁻¹(K)`. For a positive element `b` of `M` normalizing `K_M`, let `T_b` be the double coset
operator `[K φ(b) K]` on `V^K`.

* `pr (T_b v) = [K : K ∩ b K b⁻¹] • b (pr v)` for `v ∈ V^K`, and the index is `δ(b)⁻¹` for the
  modulus `δ` of conjugation on `N`.
* Let `a` be strictly positive with `T_a` stable. Then `V^K` is the direct sum of the kernel
  `V^K ∩ V(N)` of `pr` and of the stable range `⨅ n, range (T_a ^ n)`, and `pr` maps the stable
  range isomorphically onto `W^{K_M}`. The inverse of this isomorphism is the *canonical lifting*.
  In particular `V^K → W^{K_M}` is surjective.
* Commuting strictly positive elements with stable operators have the same stable range. Every `T_b`
  with `b` positive and commuting with `a` is a bijection of it, and it is the range of `T_{b aⁿ}`
  for all large `n`.

If `A` is artinian and `ρ` is admissible, then every endomorphism of `V^K` is stable, so the
stability hypothesis always holds.

## Main definitions

* `Representation.IntertwiningMap.stableRangeEquiv`: the isomorphism of the stable range of `T_a`
  with `W^{K_M}`.

## Main results

* `Representation.IntertwiningMap.map_invariantsDoubleCosetOperator`,
  `Representation.IntertwiningMap.modulusChar_smul_map_invariantsDoubleCosetOperator`: the
  projection intertwines `T_b` with `δ(b)⁻¹ b`.
* `Representation.IntertwiningMap.isCompl_ker_invariantsComap_iInf_range_pow`: the decomposition of
  `V^K`.
* `Representation.IntertwiningMap.invariantsComap_surjective_of_isStable`: Jacquet's lemma.
* `Representation.IntertwiningMap.iInf_range_pow_eq_of_commute`: independence of the stable range.
* `Representation.IntertwiningMap.eventually_range_invariantsDoubleCosetOperator_mul_pow_eq`: the
  stable range is the range of a single operator.
* `Representation.IsAdmissible.isStable_invariants`: stability for admissible representations.
* `Representation.IsAdmissible.of_surjective_of_ker_eq_coinvariantsKer`: a criterion for the
  Jacquet module of an admissible representation to be admissible.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §3.3 and §4.1.
* J. Bernstein, *Second adjointness for representations of reductive `p`-adic groups* (1987),
  §5.1–5.3.
-/

public section

open Filter Topology
open scoped Pointwise

namespace Representation

variable {A G M V W : Type*} [CommRing A] [Group G] [Group M] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] [TopologicalSpace G] [SeparatelyContinuousMul G]
  {φ : M →* G} {N N' K : Subgroup G} {a b : M}

/-! ### Composition of the operators -/

section Operators

variable (ρ : Representation A G V) [IsSmooth ρ] [CompactSpace K]
  (hK : TauCeti.HasUnitProOrder A K) (hf : K.HasIwahoriFactorization N N' φ)
  (ha : a ∈ K.positiveSubmonoid N N' φ) (hb : b ∈ K.positiveSubmonoid N N' φ)

include hf ha hb in
/-- If `K` has an Iwahori factorization, then `U_a U_b = U_{ab}` on `V^K` for positive elements `a`
and `b`, where `b` normalizes `φ⁻¹(K)`. -/
theorem invariantsUOperator_mul_of_mem_positiveSubmonoid
    (hbK : b ∈ Subgroup.normalizer (K.comap φ : Set M)) :
    ρ.invariantsUOperator K hK (φ a) * ρ.invariantsUOperator K hK (φ b) =
      ρ.invariantsUOperator K hK (φ (a * b)) := by
  ext v
  rw [mul_apply_eq_comp, coe_invariantsUOperator_apply, coe_invariantsUOperator_apply,
    coe_invariantsUOperator_apply, map_mul]
  exact ρ.uOperator_uOperator_apply K hK
    (fun c hc ↦ hf.exists_eq_mul_of_mem_positiveSubmonoid ha hb hbK hc) v.property

include hK hf ha hb in
/-- If the compact open subgroup `K` has an Iwahori factorization, then
`[K a K] [K b K] = [K ab K]` on `V^K` for positive elements `a` and `b` that normalize `N` and
`φ⁻¹(K)`. -/
theorem invariantsDoubleCosetOperator_mul_of_mem_positiveSubmonoid (hKo : IsOpen (K : Set G))
    (haK : a ∈ Subgroup.normalizer (K.comap φ : Set M))
    (haN : φ a ∈ Subgroup.normalizer (N : Set G))
    (hbK : b ∈ Subgroup.normalizer (K.comap φ : Set M))
    (hbN : φ b ∈ Subgroup.normalizer (N : Set G)) :
    ρ.invariantsDoubleCosetOperator K (φ a) * ρ.invariantsDoubleCosetOperator K (φ b) =
      ρ.invariantsDoubleCosetOperator K (φ (a * b)) := by
  have h (g : G) := ρ.invariantsDoubleCosetOperator_eq_relIndex_smul_invariantsUOperator K hK
    (K.isOpen_conjAct_smul_subgroupOf hKo g)
  rw [h, h, h, smul_mul_smul_comm, ρ.invariantsUOperator_mul_of_mem_positiveSubmonoid hK hf ha hb
    hbK, hf.relIndex_conjAct_mul_smul ha haK haN hb hbK hbN, Nat.cast_mul]

include hK hf ha hb in
/-- If the compact open subgroup `K` has an Iwahori factorization, then the operators `[K a K]` and
`[K b K]` on `V^K` commute for commuting positive elements `a` and `b` that normalize `φ⁻¹(K)`. -/
theorem commute_invariantsDoubleCosetOperator_of_mem_positiveSubmonoid (hKo : IsOpen (K : Set G))
    (haK : a ∈ Subgroup.normalizer (K.comap φ : Set M))
    (hbK : b ∈ Subgroup.normalizer (K.comap φ : Set M)) (hab : Commute a b) :
    Commute (ρ.invariantsDoubleCosetOperator K (φ a))
      (ρ.invariantsDoubleCosetOperator K (φ b)) := by
  have h (g : G) := ρ.invariantsDoubleCosetOperator_eq_relIndex_smul_invariantsUOperator K hK
    (K.isOpen_conjAct_smul_subgroupOf hKo g)
  rw [h, h]
  refine (Commute.smul_right ?_ _).smul_left _
  rw [commute_iff_eq, ρ.invariantsUOperator_mul_of_mem_positiveSubmonoid hK hf ha hb hbK,
    ρ.invariantsUOperator_mul_of_mem_positiveSubmonoid hK hf hb ha haK, hab.eq]

end Operators

/-! ### Jacquet's lemma -/

namespace IntertwiningMap

variable {ρ : Representation A G V} {J : Representation A M W} [IsSmooth ρ] [CompactSpace K]
  (pr : IntertwiningMap (ρ.comp φ) J)

/-- **The projection intertwines `[K b K]` with a multiple of `b`.** Let `pr` kill the vectors
`n v - v` with `n ∈ N`, and let the compact open subgroup `K` have an Iwahori factorization. Then
`pr ([K b K] v) = [K : K ∩ b K b⁻¹] • b (pr v)` for `v ∈ V^K` and `b` positive normalizing
`φ⁻¹(K)`. -/
theorem map_invariantsDoubleCosetOperator
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hK : TauCeti.HasUnitProOrder A K) (hKo : IsOpen (K : Set G))
    (hf : K.HasIwahoriFactorization N N' φ) (hb : b ∈ K.positiveSubmonoid N N' φ)
    (hbK : b ∈ Subgroup.normalizer (K.comap φ : Set M)) (v : invariants (ρ.comp K.subtype)) :
    pr (ρ.invariantsDoubleCosetOperator K (φ b) v) =
      ((ConjAct.toConjAct (φ b) • K).relIndex K : A) • J b (pr v) := by
  rw [ρ.invariantsDoubleCosetOperator_eq_relIndex_smul_invariantsUOperator K hK
    (K.isOpen_conjAct_smul_subgroupOf hKo _), LinearMap.smul_apply, SetLike.val_smul, map_smul,
    coe_invariantsUOperator_apply]
  congr 1
  exact pr.map_uOperator_apply hN hK
    (fun c hc ↦
      let ⟨n, hn, h⟩ := Subgroup.hasIwahoriFactorization_iff.1 hf c hc
      ⟨n, hn.2, h⟩)
    (fun m hm ↦ (Subgroup.mem_normalizer_iff''.1 hbK m).1 hm) 
    (fun l hl ↦ ((Subgroup.mem_positiveSubmonoid_iff.1 hb).2 l hl).1) v.property

/-- **The projection intertwines `[K b K]` with `δ(b)⁻¹ b`**, where `δ` is the modulus character,
with coefficients in `A`, of a subgroup `P` normalizing the closed subgroup `N`. -/
theorem modulusChar_smul_map_invariantsDoubleCosetOperator [NonarchimedeanGroup N]
    [WeaklyLocallyCompactSpace N]
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hNc : IsClosed (N : Set G)) (hK : TauCeti.HasUnitProOrder A K) (hKo : IsOpen (K : Set G))
    (hf : K.HasIwahoriFactorization N N' φ) (hb : b ∈ K.positiveSubmonoid N N' φ)
    (hbK : b ∈ Subgroup.normalizer (K.comap φ : Set M)) {P : Subgroup G}
    (hP : P ≤ Subgroup.normalizer (N : Set G)) {q : ℕ} (hq : 1 < q)
    (hPq : ∀ p : P, ∃ k : ℤ, N.conjModulus (Subgroup.inclusion hP p) = (q : ℚ≥0) ^ k)
    {u : Aˣ} (hu : (u : A) = q) (hbP : φ b ∈ P) (v : invariants (ρ.comp K.subtype)) :
    N.modulusChar hP hq hPq u ⟨φ b, hbP⟩ • pr (ρ.invariantsDoubleCosetOperator K (φ b) v) =
      J b (pr v) := by
  rw [pr.map_invariantsDoubleCosetOperator hN hK hKo hf hb hbK, Units.smul_def, smul_smul,
    hf.modulusChar_mul_relIndex hKo (isCompact_iff_compactSpace.2 ‹_›) hNc hb hbK hP hq hPq hu hbP,
    one_smul]

section Stable

variable (hsurj : Function.Surjective pr)
  (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
  (hK : TauCeti.HasUnitProOrder A K) (hKo : IsOpen (K : Set G))
  (hf : K.HasIwahoriFactorization N N' φ) (ha : K.IsStrictlyPositive N N' φ a)
  (haK : a ∈ Subgroup.normalizer (K.comap φ : Set M))

include hker hK hKo hf ha haK in
/-- **The kernel of the projection on `V^K`** is the stable kernel of `[K a K]`, for a strictly
positive element `a` normalizing `φ⁻¹(K)`. -/
theorem ker_invariantsComap_eq_iSup_ker_pow :
    LinearMap.ker (pr.invariantsComap K) =
      ⨆ n, LinearMap.ker (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) := by
  ext v
  have hmem : v ∈ ⨆ n, LinearMap.ker (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) ↔
      ∃ n, v ∈ LinearMap.ker (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) :=
    Submodule.mem_iSup_of_directed _
      (ρ.invariantsDoubleCosetOperator K (φ a)).iterateKer.monotone.directed_le
  rw [hmem, LinearMap.mem_ker,
    ← Subtype.val_inj, coe_invariantsComap_apply, ZeroMemClass.coe_zero,
    pr.apply_eq_zero_iff_exists_invariantsUOperator_pow_apply_eq_zero hker hK
      (Subgroup.hasIwahoriFactorization_iff.1 hf) (fun _ h ↦ h.1)
      (fun m hm ↦ (Subgroup.mem_normalizer_iff''.1 haK m).1 hm)
      (Subgroup.mem_positiveSubmonoid_iff.1 ha.mem_positiveSubmonoid).1
      (Subgroup.mem_positiveSubmonoid_iff.1 ha.mem_positiveSubmonoid).2
      ha.exists_pow_mul_mul_inv_mem]
  simp only [ρ.invariantsDoubleCosetOperator_eq_unit_smul K hK hKo, smul_pow, LinearMap.mem_ker,
    LinearMap.smul_apply, smul_eq_zero_iff_eq]

variable (hT : (ρ.invariantsDoubleCosetOperator K (φ a)).IsStable)

/-- **The canonical lifting.** Let `pr : V → W` be a surjective intertwining map with kernel `V(N)`,
let the compact open subgroup `K` have an Iwahori factorization, and let `a` be a strictly positive
element normalizing `φ⁻¹(K)` such that `[K a K]` is stable on `V^K`. Then `pr` maps the stable range
of `[K a K]` isomorphically onto the vectors of `W` fixed by `φ⁻¹(K)`. -/
noncomputable def stableRangeEquiv :
    (⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) :
      Submodule A (invariants (ρ.comp K.subtype))) ≃ₗ[A]
      invariants (J.comp (K.comap φ).subtype) :=
  .ofBijective _ <| pr.invariantsComap_domRestrict_bijective_of_isStable hsurj hker hK
    (Subgroup.hasIwahoriFactorization_iff.1 hf)
    (fun _ h ↦ h.1) haK (Subgroup.mem_positiveSubmonoid_iff.1 ha.mem_positiveSubmonoid).1
    (Subgroup.mem_positiveSubmonoid_iff.1 ha.mem_positiveSubmonoid).2
    ha.exists_pow_mul_mul_inv_mem ha.exists_inv_pow_mul_mul_mem _
    (ρ.invariantsDoubleCosetOperator_eq_unit_smul K hK hKo (φ a)) hT

@[simp]
theorem stableRangeEquiv_apply (v : (⨅ n, LinearMap.range
    (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) : Submodule A (invariants (ρ.comp K.subtype)))) :
    pr.stableRangeEquiv hsurj hker hK hKo hf ha haK hT v = pr.invariantsComap K v :=
  (rfl)

/-- The canonical lift of `w` is a lift of `w`. -/
@[simp]
theorem invariantsComap_stableRangeEquiv_symm_apply (w : invariants (J.comp (K.comap φ).subtype)) :
    pr.invariantsComap K ((pr.stableRangeEquiv hsurj hker hK hKo hf ha haK hT).symm w) = w := by
  rw [← pr.stableRangeEquiv_apply hsurj hker hK hKo hf ha haK hT, LinearEquiv.apply_symm_apply]

include hsurj hker hK hKo hf ha haK hT

/-- **Jacquet's lemma on invariants.** Under the hypotheses of
`Representation.IntertwiningMap.stableRangeEquiv`, the projection maps `V^K` onto the vectors of `W`
fixed by `φ⁻¹(K)`. -/
theorem invariantsComap_surjective_of_isStable : Function.Surjective (pr.invariantsComap K) :=
  fun w ↦ ⟨_, pr.invariantsComap_stableRangeEquiv_symm_apply hsurj hker hK hKo hf ha haK hT w⟩

omit hsurj in
/-- `V^K` is the direct sum of the kernel of the projection and of the stable range of `[K a K]`. -/
theorem isCompl_ker_invariantsComap_iInf_range_pow :
    IsCompl (LinearMap.ker (pr.invariantsComap K))
      (⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n)) := by
  rw [pr.ker_invariantsComap_eq_iSup_ker_pow hker hK hKo hf ha haK]
  exact hT.isCompl_iSup_ker_pow_iInf_range_pow

/-- The case of `Representation.IntertwiningMap.bijOn_iInf_range_pow_of_commute` in which `pr` is
surjective. -/
private theorem bijOn_iInf_range_pow_of_surjective (hb : b ∈ K.positiveSubmonoid N N' φ)
    (hbK : b ∈ Subgroup.normalizer (K.comap φ : Set M)) (hab : Commute a b) :
    Set.BijOn (ρ.invariantsDoubleCosetOperator K (φ b))
      (⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) :
        Submodule A (invariants (ρ.comp K.subtype)))
      (⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) :
        Submodule A (invariants (ρ.comp K.subtype))) := by
  set e := pr.stableRangeEquiv hsurj hker hK hKo hf ha haK hT
  have hmaps := Submodule.map_le_iff_le_comap.1 <| Module.End.map_iInf_range_pow_le
    (ρ.commute_invariantsDoubleCosetOperator_of_mem_positiveSubmonoid hK hf
      ha.mem_positiveSubmonoid hb hKo haK hbK hab).eq
  -- On `W` the operator `[K b K]` becomes a unit multiple of the action of `b`.
  let c := (hK.isUnit_relIndex_conjAct_smul hKo (φ b)).unit
  have hS : Function.Bijective (c • J.invariantsNormalizer hbK) :=
    (MulAction.bijective c).comp (J.invariantsNormalizer_bijective hbK)
  have he (x) : e ⟨_, hmaps (Subtype.property x)⟩ = (c • J.invariantsNormalizer hbK) (e x) :=
    Subtype.ext <| by
      simpa [e, c, Units.smul_def] using
        pr.map_invariantsDoubleCosetOperator hker.ge hK hKo hf hb hbK x
  refine ⟨hmaps, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
  · have h : e ⟨x, hx⟩ = e ⟨y, hy⟩ := hS.1 <| by
      rw [← he ⟨x, hx⟩, ← he ⟨y, hy⟩]
      exact congrArg e (Subtype.ext hxy)
    exact congrArg Subtype.val (e.injective h)
  · obtain ⟨w, hw⟩ := hS.2 (e ⟨y, hy⟩)
    refine ⟨e.symm w, (e.symm w).property, congrArg Subtype.val (e.injective ?_ :
      (⟨_, hmaps (e.symm w).property⟩ : ↥(⨅ n, LinearMap.range _)) = ⟨y, hy⟩)⟩
    rw [he, e.apply_symm_apply, hw]

omit hsurj

/-- **The positive elements act bijectively on the stable range.** Let `pr` have kernel `V(N)`, let
the compact open subgroup `K` have an Iwahori factorization, and let `a` be a strictly positive
element normalizing `φ⁻¹(K)` such that `[K a K]` is stable on `V^K`. If `b` is a positive element
that normalizes `φ⁻¹(K)` and commutes with `a`, then `[K b K]` is a bijection of the stable range of
`[K a K]`. -/
theorem bijOn_iInf_range_pow_of_commute (hb : b ∈ K.positiveSubmonoid N N' φ)
    (hbK : b ∈ Subgroup.normalizer (K.comap φ : Set M)) (hab : Commute a b) :
    Set.BijOn (ρ.invariantsDoubleCosetOperator K (φ b))
      (⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) :
        Submodule A (invariants (ρ.comp K.subtype)))
      (⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) :
        Submodule A (invariants (ρ.comp K.subtype))) := by
  -- Replace the codomain of `pr` by the range of `pr`.
  let pr' := pr.codRestrict (IntertwiningMap.range _ _ pr) fun v ↦ ⟨v, rfl⟩
  refine pr'.bijOn_iInf_range_pow_of_surjective (fun ⟨w, v, hv⟩ ↦ ⟨v, Subtype.ext ?_⟩) ?_ hK hKo hf
    ha haK hT hb hbK hab
  · exact (codRestrict_apply_coe pr _ _ v).trans hv
  · rw [← hker]
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← Subtype.val_inj]
    exact Eq.congr_left (codRestrict_apply_coe pr _ _ v)

/-- **The stable range does not depend on the strictly positive element**: `[K a K]` and `[K b K]`
have the same stable range for commuting strictly positive elements `a` and `b` that normalize
`φ⁻¹(K)`, if both operators are stable. -/
theorem iInf_range_pow_eq_of_commute (hb : K.IsStrictlyPositive N N' φ b)
    (hbK : b ∈ Subgroup.normalizer (K.comap φ : Set M))
    (hTb : (ρ.invariantsDoubleCosetOperator K (φ b)).IsStable) (hab : Commute a b) :
    ⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) =
      ⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ b) ^ n) :=
  le_antisymm
    (Module.End.le_iInf_range_pow_of_le_map (pr.bijOn_iInf_range_pow_of_commute hker hK hKo hf
      ha haK hT hb.mem_positiveSubmonoid hbK hab).surjOn)
    (Module.End.le_iInf_range_pow_of_le_map (pr.bijOn_iInf_range_pow_of_commute hker hK hKo hf
      hb hbK hTb ha.mem_positiveSubmonoid haK hab.symm).surjOn)

/-- **The stable range is the range of a single operator.** Under the hypotheses of
`Representation.IntertwiningMap.bijOn_iInf_range_pow_of_commute`, for all large `n` the range of
`[K b aⁿ K]` on `V^K` is the stable range of `[K a K]`. -/
theorem eventually_range_invariantsDoubleCosetOperator_mul_pow_eq
    (hb : b ∈ K.positiveSubmonoid N N' φ) (hbK : b ∈ Subgroup.normalizer (K.comap φ : Set M))
    (hab : Commute a b) :
    ∀ᶠ n : ℕ in atTop, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ (b * a ^ n))) =
      ⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) := by
  have hrange (c : Aˣ) (T : Module.End A (invariants (ρ.comp K.subtype))) :
      LinearMap.range (c • T) = LinearMap.range T :=
    (LinearMap.range_smul_le_range T (c : A)).antisymm <| by
      simpa [smul_smul, Units.smul_def] using
        LinearMap.range_smul_le_range ((c : A) • T) ((c⁻¹ : Aˣ) : A)
  have hpow (n : ℕ) : ρ.invariantsUOperator K hK (φ (b * a ^ n)) =
      ρ.invariantsUOperator K hK (φ b) * ρ.invariantsUOperator K hK (φ a) ^ n := by
    induction n with
    | zero => rw [pow_zero, pow_zero, mul_one, mul_one]
    | succ n ih =>
      rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc, ← ih,
        ρ.invariantsUOperator_mul_of_mem_positiveSubmonoid hK hf
          (mul_mem hb (pow_mem ha.mem_positiveSubmonoid n)) ha.mem_positiveSubmonoid haK]
  filter_upwards [hT.eventually_iInf_range_pow_eq] with n hn
  have h : LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ (b * a ^ n))) =
      LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ b) *
        ρ.invariantsDoubleCosetOperator K (φ a) ^ n) := by
    simp only [ρ.invariantsDoubleCosetOperator_eq_unit_smul K hK hKo, hpow, smul_pow,
      smul_mul_smul_comm, hrange]
  rw [h, Module.End.mul_eq_comp, LinearMap.range_comp, ← hn]
  exact SetLike.coe_injective <| (Submodule.map_coe _ _).trans
    (pr.bijOn_iInf_range_pow_of_commute hker hK hKo hf ha haK hT hb hbK hab).image_eq

end Stable

end IntertwiningMap

/-! ### Admissible representations -/

variable {ρ : Representation A G V}

omit [SeparatelyContinuousMul G] in
/-- Over an artinian ring, every endomorphism of the invariants of an admissible representation
under a compact open subgroup is stable. -/
theorem IsAdmissible.isStable_invariants [IsArtinianRing A] [IsAdmissible ρ] [CompactSpace K]
    (hKo : IsOpen (K : Set G)) (T : Module.End A (invariants (ρ.comp K.subtype))) : T.IsStable := by
  have : Module.Finite A (invariants (ρ.comp K.subtype)) :=
    IsAdmissible.finite_invariants (ρ := ρ) ⟨K, hKo⟩ (isCompact_iff_compactSpace.2 ‹_›)
  exact Module.End.isStable_of_isArtinian_of_isNoetherian T

/-- **Admissibility of the Jacquet module.** Let `A` be artinian, let `ρ` be an admissible
representation of `G`, and let `pr : V → W` be a surjective intertwining map with kernel `V(N)`.
Suppose that every open subgroup of `M` contains `φ⁻¹(K)` for some compact open subgroup `K` of `G`,
of pro-order invertible in `A`, that has an Iwahori factorization and a strictly positive element
normalizing `φ⁻¹(K)`. Then `W` is an admissible representation of `M`. -/
theorem IsAdmissible.of_surjective_of_ker_eq_coinvariantsKer [IsArtinianRing A] [IsAdmissible ρ]
    [TopologicalSpace M] [SeparatelyContinuousMul M] {J : Representation A M W}
    (hφ : Continuous φ) (pr : IntertwiningMap (ρ.comp φ) J) (hsurj : Function.Surjective pr)
    (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
    (h : ∀ U : OpenSubgroup M, ∃ K N' : Subgroup G, ∃ a : M, IsCompact (K : Set G) ∧
      IsOpen (K : Set G) ∧ TauCeti.HasUnitProOrder A K ∧ K.HasIwahoriFactorization N N' φ ∧
      K.IsStrictlyPositive N N' φ a ∧ a ∈ Subgroup.normalizer (K.comap φ : Set M) ∧
      K.comap φ ≤ U) : IsAdmissible J := by
  have : IsSmooth (ρ.comp φ) := IsSmooth.comp hφ
  have : IsSmooth J := IsSmooth.of_surjective pr hsurj
  refine IsAdmissible.of_forall_le (p := fun K : Subgroup G ↦ IsCompact (K : Set G) ∧
    IsOpen (K : Set G) ∧ Function.Surjective (pr.invariantsComap K)) (U := fun K ↦ K.comap φ)
    (fun U _ ↦ ?_) fun K ⟨hKc, hKo, hKs⟩ ↦ ?_
  · obtain ⟨K, N', a, hKc, hKo, hK, hf, ha, haK, hKU⟩ := h U
    have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    exact ⟨K, ⟨hKc, hKo, pr.invariantsComap_surjective_of_isStable hsurj hker hK hKo hf ha haK
      (IsAdmissible.isStable_invariants hKo _)⟩, hKU⟩
  · have : Module.Finite A (invariants (ρ.comp K.subtype)) :=
      IsAdmissible.finite_invariants (ρ := ρ) ⟨K, hKo⟩ hKc
    exact isNoetherian_of_surjective _ (LinearMap.range_eq_top.2 hKs)

end Representation
