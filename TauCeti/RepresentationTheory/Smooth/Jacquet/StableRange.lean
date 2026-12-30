/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeOperator.Jacquet
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Contraction
public import TauCeti.Topology.Algebra.Group.IwahoriFactorization
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Group.Semiconj
import TauCeti.RepresentationTheory.HeckeOperator.Positive
import TauCeti.RepresentationTheory.Smooth.Admissible.Stable
import TauCeti.RepresentationTheory.Smooth.UOperator.Positive

/-!
# Jacquet's lemma on invariants and the canonical lifting

Let `ρ` be a representation of `G` on an `A`-module `V`, let `φ : M → G` be a homomorphism, and let
`pr : V → W` be a surjective `M`-equivariant map with kernel `V(N)`, for instance the projection
onto the Jacquet module `V_N`. Let `K` be a subgroup of `G` with an Iwahori factorization
`K = (K ∩ N) φ(K_M) (K ∩ N')`, where `K_M = φ⁻¹(K)`. For a positive element `b` of `M` with
`b⁻¹ K_M b ⊆ K_M`, let `T_b` be the double coset operator `[K φ(b) K]` on `V^K`. Then
`pr (T_b v) = [K : K ∩ b K b⁻¹] • b (pr v)` for `v ∈ V^K`
(`Representation.IntertwiningMap.map_invariantsDoubleCosetOperator`). If moreover `N` is
nonarchimedean, `K ∩ N` is compact and open in `N` and `φ b` normalizes `N`, then the index is
`δ(b)⁻¹` for the modulus `δ` of conjugation on `N`.

Now let `ρ` be smooth, and let `K` be compact and open, of pro-order invertible in `A`.

* Let `a` be strictly positive, normalizing `K_M`, with `T_a` stable. Then `V^K` is the direct sum
  of the kernel `V^K ∩ V(N)` of `pr` and of the stable range `⨅ n, range (T_a ^ n)`, and `pr` maps
  the stable range isomorphically onto `W^{K_M}`. The inverse of this isomorphism is the
  *canonical lifting*. It carries the action of `[K : K ∩ b K b⁻¹] • b` on `W^{K_M}` to `T_b`, for
  every positive `b` normalizing `K_M` and commuting with `a`. In particular `V^K → W^{K_M}` is
  surjective.
* Every such `T_b` is a bijection of the stable range of `T_a`, and for all large `n` this is the
  range of `T_{b aⁿ}` for all these `b` at once. If `b` is also strictly positive and `T_b` is
  stable, then `T_a` and `T_b` have the same stable range.

If `A` is artinian and `ρ` is admissible, then every endomorphism of `V^K` is stable
(`Representation.IsAdmissible.isStable_invariants`), so the stability hypothesis always holds.

## Main definitions

* `Representation.IntertwiningMap.stableRangeEquiv`: the isomorphism of the stable range of `T_a`
  with `W^{K_M}`.

## Main results

* `Representation.IntertwiningMap.modulusChar_smul_map_invariantsDoubleCosetOperator`: the formula
  for `pr (T_b v)` in terms of the modulus character, for `K ∩ N` compact open in `N` and `φ b`
  normalizing `N`.
* `Representation.IntertwiningMap.isCompl_ker_invariantsComap_iInf_range_pow`: the decomposition of
  `V^K`.
* `Representation.IntertwiningMap.invariantsComap_surjective_of_range_pow_succ_eq`,
  `Representation.IntertwiningMap.invariantsComap_surjective_of_isStable`: Jacquet's lemma.
* `Representation.IntertwiningMap.invariantsDoubleCosetOperator_stableRangeEquiv_symm_apply`: the
  operators `T_b` on canonical lifts.
* `Representation.IntertwiningMap.iInf_range_pow_eq_of_commute`: independence of the stable range.
* `Representation.IntertwiningMap.eventually_range_invariantsDoubleCosetOperator_mul_pow_eq`: the
  stable range is the range of a single operator.
* `Representation.IsAdmissible.of_surjective_of_coinvariantsKer_le`: a criterion for the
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
  [AddCommGroup W] [Module A W] {φ : M →* G} {N N' K : Subgroup G} {a b : M}

namespace IntertwiningMap

variable {ρ : Representation A G V} {J : Representation A M W} (pr : IntertwiningMap (ρ.comp φ) J)

/-! ### The projection and the modulus character -/

variable [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- **The projection intertwines `[K b K]` with `δ(b)⁻¹ b`**, for `N` nonarchimedean and `K ∩ N`
compact and open in `N`, where `δ` is the modulus character, with coefficients in `A`, of a
subgroup `P` normalizing `N` and containing `φ b`. -/
theorem modulusChar_smul_map_invariantsDoubleCosetOperator [NonarchimedeanGroup N]
    [WeaklyLocallyCompactSpace N]
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hKo : IsOpen ((K ⊓ N).subgroupOf N : Set N)) (hKc : IsCompact ((K ⊓ N : Subgroup G) : Set G))
    (hf : K.HasIwahoriFactorization N N' φ) (hb : b ∈ K.positiveSubmonoid N N' φ)
    (hbK : ∀ m ∈ K.comap φ, b⁻¹ * m * b ∈ K.comap φ) {P : Subgroup G}
    (hP : P ≤ Subgroup.normalizer (N : Set G)) {q : ℕ} (hq : 1 < q)
    (hPq : ∀ p : P, ∃ k : ℤ, N.conjModulus (Subgroup.inclusion hP p) = (q : ℚ≥0) ^ k)
    {u : Aˣ} (hu : (u : A) = q) (hbP : φ b ∈ P) (v : invariants (ρ.comp K.subtype)) :
    N.modulusChar hP hq hPq u ⟨φ b, hbP⟩ • pr (ρ.invariantsDoubleCosetOperator K (φ b) v) =
      J b (pr v) := by
  rw [pr.map_invariantsDoubleCosetOperator hN hf hb hbK, Units.smul_def, smul_smul,
    hf.modulusChar_mul_relIndex hKo hKc hb hbK hP hq hPq hu hbP, one_smul]

/-! ### Jacquet's lemma -/

variable [IsSmooth ρ] [CompactSpace K]

/-- **Jacquet's lemma on invariants.** Let `pr : V → W` be a surjective intertwining map that kills
the vectors `n v - v` with `n ∈ N`, and let the compact open subgroup `K` have an Iwahori
factorization. Let `a` be a positive element normalizing `φ⁻¹(K)`, such that the powers of `φ(a)⁻¹`
conjugate `K ∩ N'` into every neighbourhood of `1` and the decreasing chain of the ranges of the
powers of `[K a K]` on `V^K` stops. Then `pr` maps `V^K` onto the vectors of `W` fixed by
`φ⁻¹(K)`. -/
theorem invariantsComap_surjective_of_range_pow_succ_eq (hsurj : Function.Surjective pr)
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hK : TauCeti.HasUnitProOrder A K) (hKo : IsOpen (K : Set G))
    (hf : K.HasIwahoriFactorization N N' φ) (ha : a ∈ K.positiveSubmonoid N N' φ)
    (hcon : ∀ U ∈ 𝓝 (1 : G), ∃ k : ℕ, ∀ n ∈ K ⊓ N', (φ a ^ k)⁻¹ * n * φ a ^ k ∈ U)
    (haK : a ∈ Subgroup.normalizer (K.comap φ : Set M))
    (hT : ∃ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ (n + 1)) =
      LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n)) :
    Function.Surjective (pr.invariantsComap K) := by
  refine Module.End.surjective_of_forall_exists_pow_apply_mem_range
    (S := ((ConjAct.toConjAct (φ a) • K).relIndex K : A) • J.invariantsNormalizer haK) hT
    (LinearMap.ext fun v ↦
      (pr.invariantsComap_invariantsDoubleCosetOperator hN hf ha haK v).symm)
    ((hK.isUnit_relIndex_conjAct_smul hKo (φ a)).smul_bijective.injective.comp
      (J.invariantsNormalizer_bijective haK).injective)
    (pr.exists_pow_apply_mem_range_invariantsComap hsurj hN hK (fun c hc ↦
      let ⟨n, hn, h⟩ := hf.exists_eq_mul c hc
      ⟨n, hn.2, h⟩) haK hcon _)

/-- **Jacquet's lemma for a stable operator**: the case of
`Representation.IntertwiningMap.invariantsComap_surjective_of_range_pow_succ_eq` in which `[K a K]`
is stable on `V^K`. -/
theorem invariantsComap_surjective_of_isStable (hsurj : Function.Surjective pr)
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hK : TauCeti.HasUnitProOrder A K) (hKo : IsOpen (K : Set G))
    (hf : K.HasIwahoriFactorization N N' φ) (ha : a ∈ K.positiveSubmonoid N N' φ)
    (hcon : ∀ U ∈ 𝓝 (1 : G), ∃ k : ℕ, ∀ n ∈ K ⊓ N', (φ a ^ k)⁻¹ * n * φ a ^ k ∈ U)
    (haK : a ∈ Subgroup.normalizer (K.comap φ : Set M))
    (hT : (ρ.invariantsDoubleCosetOperator K (φ a)).IsStable) :
    Function.Surjective (pr.invariantsComap K) :=
  pr.invariantsComap_surjective_of_range_pow_succ_eq hsurj hN hK hKo hf ha hcon haK
    hT.exists_range_pow_succ_eq

section Kernel

variable (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
  (hK : TauCeti.HasUnitProOrder A K) (hKo : IsOpen (K : Set G))
  (hf : K.HasIwahoriFactorization N N' φ) (ha : a ∈ K.positiveSubmonoid N N' φ)
  (hexp : ∀ n ∈ N, ∃ k : ℕ, φ a ^ k * n * (φ a ^ k)⁻¹ ∈ K ⊓ N)
  (haK : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ)

include hker hK hKo hf ha hexp haK

/-- **The kernel of the projection on `V^K`** is the stable kernel of `[K a K]`, for a positive
element `a` with `a⁻¹ φ⁻¹(K) a ⊆ φ⁻¹(K)` such that some power of `φ a` conjugates any given element
of `N` into `K ∩ N`. -/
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
      hf.exists_eq_mul (fun _ h ↦ h.1) haK
      (Subgroup.mem_positiveSubmonoid_iff.1 ha).1 (Subgroup.mem_positiveSubmonoid_iff.1 ha).2 hexp]
  simp only [ρ.invariantsDoubleCosetOperator_eq_unit_smul K hK hKo, smul_pow, LinearMap.mem_ker,
    LinearMap.smul_apply, smul_eq_zero_iff_eq]

/-- `V^K` is the direct sum of the kernel of the projection and of the stable range of `[K a K]`,
under the hypotheses of `Representation.IntertwiningMap.ker_invariantsComap_eq_iSup_ker_pow`, if
`[K a K]` is stable on `V^K`. -/
theorem isCompl_ker_invariantsComap_iInf_range_pow
    (hT : (ρ.invariantsDoubleCosetOperator K (φ a)).IsStable) :
    IsCompl (LinearMap.ker (pr.invariantsComap K))
      (⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n)) := by
  rw [pr.ker_invariantsComap_eq_iSup_ker_pow hker hK hKo hf ha hexp haK]
  exact hT.isCompl_iSup_ker_pow_iInf_range_pow

/-- **The stable range does not depend on the element**: `[K a K]` and `[K b K]` have the same
stable range for commuting elements `a` and `b` that satisfy the hypotheses of
`Representation.IntertwiningMap.ker_invariantsComap_eq_iSup_ker_pow`, if both operators are
stable. -/
theorem iInf_range_pow_eq_of_commute (hb : b ∈ K.positiveSubmonoid N N' φ)
    (hexpb : ∀ n ∈ N, ∃ k : ℕ, φ b ^ k * n * (φ b ^ k)⁻¹ ∈ K ⊓ N)
    (hbK : ∀ m ∈ K.comap φ, b⁻¹ * m * b ∈ K.comap φ)
    (hT : (ρ.invariantsDoubleCosetOperator K (φ a)).IsStable)
    (hTb : (ρ.invariantsDoubleCosetOperator K (φ b)).IsStable) (hab : Commute a b) :
    ⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) =
      ⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ b) ^ n) :=
  hT.iInf_range_pow_eq_of_commute hTb
    (ρ.commute_invariantsDoubleCosetOperator_of_mem_positiveSubmonoid hf ha haK hb hbK hab)
    ((pr.ker_invariantsComap_eq_iSup_ker_pow hker hK hKo hf ha hexp haK).symm.trans
      (pr.ker_invariantsComap_eq_iSup_ker_pow hker hK hKo hf hb hexpb hbK))

end Kernel

/-! ### The canonical lifting -/

section Stable

variable (hsurj : Function.Surjective pr)
  (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
  (hK : TauCeti.HasUnitProOrder A K) (hKo : IsOpen (K : Set G))
  (hf : K.HasIwahoriFactorization N N' φ) (ha : K.IsStrictlyPositive N N' φ a)
  (haK : a ∈ Subgroup.normalizer (K.comap φ : Set M))
  (hT : (ρ.invariantsDoubleCosetOperator K (φ a)).IsStable)

/-- **The canonical lifting.** Let `pr : V → W` be a surjective intertwining map with kernel `V(N)`,
let the compact open subgroup `K` have an Iwahori factorization, and let `a` be a strictly positive
element normalizing `φ⁻¹(K)` such that `[K a K]` is stable on `V^K`. Then `pr` maps the stable range
of `[K a K]` isomorphically onto the vectors of `W` fixed by `φ⁻¹(K)`. -/
noncomputable def stableRangeEquiv :
    (⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) :
      Submodule A (invariants (ρ.comp K.subtype))) ≃ₗ[A]
      invariants (J.comp (K.comap φ).subtype) :=
  .ofBijective _ <| pr.invariantsComap_domRestrict_bijective_of_isStable hsurj hker hK
    hf.exists_eq_mul (fun _ h ↦ h.1) haK
    (Subgroup.mem_positiveSubmonoid_iff.1 ha.mem_positiveSubmonoid).1
    (Subgroup.mem_positiveSubmonoid_iff.1 ha.mem_positiveSubmonoid).2
    ha.exists_pow_mul_mul_inv_mem ha.exists_inv_pow_mul_mul_mem _
    (ρ.invariantsDoubleCosetOperator_eq_unit_smul K hK hKo (φ a)) hT

@[simp]
theorem stableRangeEquiv_apply (v : (⨅ n, LinearMap.range
    (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) : Submodule A (invariants (ρ.comp K.subtype)))) :
    pr.stableRangeEquiv hsurj hker hK hKo hf ha haK hT v = pr.invariantsComap K v := by
  rw [stableRangeEquiv, LinearEquiv.ofBijective_apply, LinearMap.domRestrict_apply]

/-- The canonical lift of `w` is a lift of `w`. -/
@[simp]
theorem invariantsComap_stableRangeEquiv_symm_apply (w : invariants (J.comp (K.comap φ).subtype)) :
    pr.invariantsComap K ((pr.stableRangeEquiv hsurj hker hK hKo hf ha haK hT).symm w) = w := by
  rw [← pr.stableRangeEquiv_apply hsurj hker hK hKo hf ha haK hT, LinearEquiv.apply_symm_apply]

/-- A vector of the stable range is the canonical lift of its projection. -/
@[simp]
theorem stableRangeEquiv_symm_invariantsComap_apply (v : (⨅ n, LinearMap.range
    (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) : Submodule A (invariants (ρ.comp K.subtype)))) :
    (pr.stableRangeEquiv hsurj hker hK hKo hf ha haK hT).symm (pr.invariantsComap K v) = v := by
  rw [← pr.stableRangeEquiv_apply hsurj hker hK hKo hf ha haK hT, LinearEquiv.symm_apply_apply]

/-- **The operators on canonical lifts.** For a positive element `b` that normalizes `φ⁻¹(K)` and
commutes with `a`, the operator `[K b K]` sends the canonical lift of `w` to the canonical lift of
`[K : K ∩ b K b⁻¹] • b w`. -/
theorem invariantsDoubleCosetOperator_stableRangeEquiv_symm_apply
    (hb : b ∈ K.positiveSubmonoid N N' φ) (hbK : b ∈ Subgroup.normalizer (K.comap φ : Set M))
    (hab : Commute a b) (w : invariants (J.comp (K.comap φ).subtype)) :
    ρ.invariantsDoubleCosetOperator K (φ b)
        ((pr.stableRangeEquiv hsurj hker hK hKo hf ha haK hT).symm w) =
      (pr.stableRangeEquiv hsurj hker hK hKo hf ha haK hT).symm
        (((ConjAct.toConjAct (φ b) • K).relIndex K : A) • J.invariantsNormalizer hbK w) := by
  set e := pr.stableRangeEquiv hsurj hker hK hKo hf ha haK hT
  have hmaps := Submodule.map_le_iff_le_comap.1 <| Module.End.map_iInf_range_pow_le
    (ρ.commute_invariantsDoubleCosetOperator_of_mem_positiveSubmonoid hf ha.mem_positiveSubmonoid
      (fun m hm ↦ (Subgroup.mem_normalizer_iff''.1 haK m).1 hm) hb
      (fun m hm ↦ (Subgroup.mem_normalizer_iff''.1 hbK m).1 hm) hab).eq
  have h : e ⟨_, hmaps (e.symm w).property⟩ =
      ((ConjAct.toConjAct (φ b) • K).relIndex K : A) • J.invariantsNormalizer hbK w := by
    rw [stableRangeEquiv_apply, pr.invariantsComap_invariantsDoubleCosetOperator hker.ge hf hb hbK,
      pr.invariantsComap_stableRangeEquiv_symm_apply]
  exact congrArg Subtype.val (e.eq_symm_apply.2 h)

include hsurj hker hK hKo hf ha haK hT

/-- The case of `Representation.IntertwiningMap.bijOn_iInf_range_pow_of_commute` in which `pr` is
surjective. -/
private theorem bijOn_iInf_range_pow_of_surjective (hb : b ∈ K.positiveSubmonoid N N' φ)
    (hbK : b ∈ Subgroup.normalizer (K.comap φ : Set M)) (hab : Commute a b) :
    Set.BijOn (ρ.invariantsDoubleCosetOperator K (φ b))
      (⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) :
        Submodule A (invariants (ρ.comp K.subtype)))
      (⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) :
        Submodule A (invariants (ρ.comp K.subtype))) := by
  let e := pr.stableRangeEquiv hsurj hker hK hKo hf ha haK hT
  have h := Function.Semiconj.bijOn_range (f := Subtype.val ∘ e.symm)
    (fun w ↦ (pr.invariantsDoubleCosetOperator_stableRangeEquiv_symm_apply hsurj hker hK hKo hf ha
      haK hT hb hbK hab w).symm)
    ((hK.isUnit_relIndex_conjAct_smul hKo (φ b)).smul_bijective.comp
      (J.invariantsNormalizer_bijective hbK))
    (Subtype.val_injective.comp e.symm.injective)
  simpa only [e.symm.surjective.range_comp, Subtype.range_coe_subtype,
    SetLike.setOfPred_mem_eq] using h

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
  have hpr' : pr'.toLinearMap = pr.toLinearMap.rangeRestrict :=
    LinearMap.ext fun v ↦ Subtype.ext (codRestrict_apply_coe pr _ _ v)
  refine pr'.bijOn_iInf_range_pow_of_surjective ?_ ?_ hK hKo hf ha haK hT hb hbK hab
  · rw [← coe_toLinearMap, hpr']
    exact pr.toLinearMap.surjective_rangeRestrict
  · rw [hpr']
    exact pr.toLinearMap.ker_rangeRestrict.trans hker

/-- **The stable range is the range of a single operator.** Under the hypotheses of
`Representation.IntertwiningMap.bijOn_iInf_range_pow_of_commute` on `pr`, `K` and `a`, there is a
bound such that for all larger `n` the range of `[K b aⁿ K]` on `V^K` is the stable range of
`[K a K]`, for every positive element `b` that normalizes `φ⁻¹(K)` and commutes with `a`. -/
theorem eventually_range_invariantsDoubleCosetOperator_mul_pow_eq :
    ∀ᶠ n : ℕ in atTop, ∀ b ∈ K.positiveSubmonoid N N' φ,
      b ∈ Subgroup.normalizer (K.comap φ : Set M) → Commute a b →
        LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ (b * a ^ n))) =
          ⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) := by
  have hrange (c : Aˣ) (T : Module.End A (invariants (ρ.comp K.subtype))) :
      LinearMap.range (c • T) = LinearMap.range T := by
    rw [← Submodule.smul_eq_self (N := LinearMap.range T) c]
    exact SetLike.coe_injective (Set.range_smul c T)
  have haK' (m : M) (hm : m ∈ K.comap φ) : a⁻¹ * m * a ∈ K.comap φ :=
    (Subgroup.mem_normalizer_iff''.1 haK m).1 hm
  filter_upwards [hT.eventually_iInf_range_pow_eq] with n hn b hb hbK hab
  have hpow : ρ.invariantsUOperator K hK (φ (b * a ^ n)) =
      ρ.invariantsUOperator K hK (φ b) * ρ.invariantsUOperator K hK (φ a) ^ n := by
    rw [ρ.invariantsUOperator_pow_of_mem_positiveSubmonoid hK hf ha.mem_positiveSubmonoid haK',
      ρ.invariantsUOperator_mul_of_mem_positiveSubmonoid hK hf hb
        (pow_mem ha.mem_positiveSubmonoid n)
        (Set.inv_pow_mul_mul_mem_of_forall (s := (K.comap φ : Set M)) haK' n)]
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

/-- **Admissibility of the Jacquet module.** Let `A` be artinian, let `ρ` be an admissible
representation of `G`, let `φ : M → G` be a continuous homomorphism, and let `pr : V → W` be a
surjective intertwining map that kills the vectors `n v - v` with `n ∈ N`. Suppose that every
compact open subgroup of `M` contains `φ⁻¹(K)` for some compact open subgroup `K` of `G`, of
pro-order invertible in `A`, that has an Iwahori factorization and a positive element `a`
normalizing `φ⁻¹(K)` such that the powers of `φ(a)⁻¹` conjugate `K ∩ N'` into every neighbourhood of
`1`. Then `W` is an admissible representation of `M`. -/
theorem IsAdmissible.of_surjective_of_coinvariantsKer_le [IsArtinianRing A] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {ρ : Representation A G V} [IsAdmissible ρ] [TopologicalSpace M]
    [SeparatelyContinuousMul M] {J : Representation A M W} (hφ : Continuous φ)
    (pr : IntertwiningMap (ρ.comp φ) J) (hsurj : Function.Surjective pr)
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (h : ∀ U : OpenSubgroup M, IsCompact (U : Set M) → ∃ K N' : Subgroup G, ∃ a : M,
      IsCompact (K : Set G) ∧ IsOpen (K : Set G) ∧ TauCeti.HasUnitProOrder A K ∧
      K.HasIwahoriFactorization N N' φ ∧ a ∈ K.positiveSubmonoid N N' φ ∧
      (∀ U ∈ 𝓝 (1 : G), ∃ k : ℕ, ∀ n ∈ K ⊓ N', (φ a ^ k)⁻¹ * n * φ a ^ k ∈ U) ∧
      a ∈ Subgroup.normalizer (K.comap φ : Set M) ∧ K.comap φ ≤ U) : IsAdmissible J := by
  have : IsSmooth (ρ.comp φ) := IsSmooth.comp hφ
  have : IsSmooth J := IsSmooth.of_surjective pr hsurj
  refine IsAdmissible.of_forall_le (p := fun K : Subgroup G ↦ IsCompact (K : Set G) ∧
    IsOpen (K : Set G) ∧ Function.Surjective (pr.invariantsComap K)) (U := fun K ↦ K.comap φ)
    (fun U hU ↦ ?_) fun K ⟨hKc, hKo, hKs⟩ ↦ ?_
  · obtain ⟨K, N', a, hKc, hKo, hK, hf, ha, hcon, haK, hKU⟩ := h U hU
    have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    exact ⟨K, ⟨hKc, hKo, pr.invariantsComap_surjective_of_isStable hsurj hN hK hKo hf ha hcon haK
      (IsAdmissible.isStable_invariants hKo _)⟩, hKU⟩
  · have : Module.Finite A (invariants (ρ.comp K.subtype)) :=
      IsAdmissible.finite_invariants (ρ := ρ) ⟨K, hKo⟩ hKc
    exact isNoetherian_of_surjective _ (LinearMap.range_eq_top.2 hKs)

end Representation
