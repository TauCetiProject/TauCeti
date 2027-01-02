/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Contraction
public import TauCeti.Topology.Algebra.Group.IwahoriFactorization
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Algebra.Module.LinearMap.UnitSMul
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.RepresentationTheory.HeckeOperator.Jacquet.Basic
import TauCeti.RepresentationTheory.HeckeOperator.Positive
import TauCeti.RepresentationTheory.Intertwining.Restriction
import TauCeti.RepresentationTheory.Smooth.Admissible.Stable
import TauCeti.RepresentationTheory.Smooth.UOperator.Positive
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Jacquet's lemma on invariants and the canonical lifting

Let `ρ` be a representation of `G` on an `A`-module `V`, let `φ : M → G` be a homomorphism, and let
`pr : V → W` be a surjective `M`-equivariant map with kernel `V(N)`, for instance the projection
onto the Jacquet module `V_N`. Let `K` be a subgroup of `G` with an Iwahori factorization
`K = (K ∩ N) φ(K_M) (K ∩ N')`, where `K_M = φ⁻¹(K)`. For a positive element `b` of `M` with
`b⁻¹ K_M b ⊆ K_M`, let `T_b` be the double coset operator `[K φ(b) K]` on `V^K`. Then
`pr (T_b v) = [K : K ∩ b K b⁻¹] • b (pr v)` for `v ∈ V^K`
(`Representation.IntertwiningMap.map_invariantsDoubleCosetOperator_of_mem_positiveSubmonoid`); the
formula in terms of the modulus character is in
`TauCeti.RepresentationTheory.HeckeOperator.Jacquet.Modulus`.

Now let `ρ` be smooth, and let `K` be compact and open, of pro-order invertible in `A`.

* Let `a` be strictly positive with `a⁻¹ K_M a ⊆ K_M`, and let `T_a` be stable. Then `V^K` is the
  direct sum of the kernel `V^K ∩ V(N)` of `pr` and of the stable range `⨅ n, range (T_a ^ n)`, and
  `pr` maps the stable range isomorphically onto `W^{K_M}`. The inverse of this isomorphism is the
  *canonical lifting*. It carries the action of `[K : K ∩ b K b⁻¹] • b` on `W^{K_M}` to `T_b`, for
  every positive `b` with `b⁻¹ K_M b ⊆ K_M` such that `φ a` and `φ b` commute. In particular
  `V^K → W^{K_M}` is surjective.
* If `b` moreover normalizes `K_M`, then `T_b` is a bijection of the stable range of `T_a`, and for
  all large `n` this is the range of `T_{b aⁿ}` for all these `b` at once. If `b` is also strictly
  positive and `T_b` is stable, then `T_a` and `T_b` have the same stable range.

If `T_a` is invertible on `V^K`, then the stable range is `V^K` and `pr` maps `V^K` isomorphically
onto `W^{K_M}`. This holds for all smooth `ρ` at once if the indicator of `K φ(a) K` is invertible
in the Hecke algebra of `(G, K)` over `A`. For these results `K` need not be open.

The first of them has a version in which the pro-order of `K` need not be invertible
(`Representation.IntertwiningMap.invariantsComap_bijective_of_isUnit_of_le`). Let `K₁` be a compact
subgroup of `K` with `K = K₁ φ(K_M)` that `φ(K_M)` normalizes. It is enough that `K₁` has a
pro-order invertible in `A` and is the product of `K₁ ∩ N`, `φ(φ⁻¹(K₁))` and `K₁ ∩ N'`, as in an
Iwahori factorization, that `a` is strictly positive for `K₁`, and that conjugation by `a⁻¹` maps
`φ⁻¹(K₁)` and `K_M` into themselves. For an Iwahori subgroup `K` one can take its pro-`p` radical as
`K₁`.

If `A` is artinian and `ρ` is admissible, then every endomorphism of `V^K` is stable
(`Representation.IsAdmissible.isStable_invariants`), so the stability hypothesis always holds.

## Main definitions

* `Representation.IntertwiningMap.stableRangeEquiv`: the isomorphism of the stable range of `T_a`
  with `W^{K_M}`.

## Main results

* `Representation.IntertwiningMap.isCompl_ker_iInf_range_invariantsDoubleCosetOperator_pow`: the
  decomposition of `V^K`.
* `Representation.IntertwiningMap.invariantsComap_surjective_of_range_pow_succ_eq`: Jacquet's lemma.
* `Representation.IntertwiningMap.invariantsComap_domRestrict_stableRange_bijective`: `pr` maps the
  stable range of `T_a` bijectively onto `W^{K_M}`.
* `Representation.IntertwiningMap.invariantsDoubleCosetOperator_stableRangeEquiv_symm_apply`: the
  operators `T_b` on canonical lifts.
* `Representation.IntertwiningMap.iInf_range_invariantsDoubleCosetOperator_pow_eq_of_commute`:
  independence of the stable range.
* `Representation.IntertwiningMap.eventually_range_invariantsDoubleCosetOperator_mul_pow_eq`: the
  stable range is the range of a single operator.
* `Representation.IntertwiningMap.invariantsComap_bijective_of_isUnit_of_le`: bijectivity of
  `V^K → W^{K_M}` if `T_a` is invertible and `K = K₁ φ(K_M)` for a subgroup `K₁` of `K` of pro-order
  invertible in `A` whose elements factor as in an Iwahori factorization.
* `Representation.IntertwiningMap.invariantsComap_bijective_of_isUnit` and
  `Representation.IntertwiningMap.invariantsComap_bijective_of_isUnit_indicatorDoubleCoset`:
  bijectivity of `V^K → W^{K_M}` if `T_a` or `1_{K a K}` is invertible.
* `Representation.IsAdmissible.of_surjective_of_coinvariantsKer_le` and
  `Representation.IsAdmissible.of_surjective_of_forall_exists_hasIwahoriFactorization`: criteria for
  the Jacquet module of an admissible representation to be admissible.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §3.3 and §4.1.
* J. Bernstein, *Second adjointness for representations of reductive `p`-adic groups* (1987),
  §5.1–5.3.
* C. J. Bushnell and P. C. Kutzko, *Smooth representations of reductive `p`-adic groups: structure
  theory via types*, Proc. London Math. Soc. (3) **77** (1998), §7.
-/

public section

open Filter Topology
open scoped Pointwise

namespace Representation

variable {A G M V W : Type*} [CommRing A] [Group G] [Group M] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] {φ : M →* G} {N N' K : Subgroup G} {a b : M}

namespace IntertwiningMap

variable {ρ : Representation A G V} {J : Representation A M W} (pr : IntertwiningMap (ρ.comp φ) J)

/-! ### Jacquet's lemma -/

variable [TopologicalSpace G] [SeparatelyContinuousMul G] [IsSmooth ρ] [CompactSpace K]

/-- **Jacquet's lemma on invariants.** Let `ρ` be smooth, let `pr : V → W` be a surjective
intertwining map that kills the vectors `n v - v` with `n ∈ N`, and let the compact open subgroup
`K`, of pro-order invertible in `A`, have an Iwahori factorization. Let `a` be a positive element
with `a⁻¹ φ⁻¹(K) a ⊆ φ⁻¹(K)`, such that the powers of `φ(a)⁻¹` conjugate `K ∩ N'` into every
neighbourhood of `1` and the decreasing chain of the ranges of the powers of `[K a K]` on `V^K`
stops, for instance because `[K a K]` is stable (`Module.End.IsStable.exists_range_pow_succ_eq`).
Then `pr` maps `V^K` onto the vectors of `W` fixed by `φ⁻¹(K)`. -/
theorem invariantsComap_surjective_of_range_pow_succ_eq (hsurj : Function.Surjective pr)
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (hK : TauCeti.HasUnitProOrder A K) (hKo : IsOpen (K : Set G))
    (hf : K.HasIwahoriFactorization N N' φ) (ha : a ∈ K.positiveSubmonoid N N' φ)
    (hcon : ∀ U ∈ 𝓝 (1 : G), ∃ k : ℕ, ∀ n ∈ K ⊓ N', (φ a ^ k)⁻¹ * n * φ a ^ k ∈ U)
    (haK : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ)
    (hT : ∃ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ (n + 1)) =
      LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n)) :
    Function.Surjective (pr.invariantsComap K) :=
  pr.invariantsComap_surjective_of_eq_smul hsurj hN hK
    (Subgroup.exists_mem_eq_mul (L := (K ⊓ N' : Subgroup G)) hf.exists_eq_mul) haK
    (fun l hl ↦ ((Subgroup.mem_positiveSubmonoid_iff.1 ha).2 l hl).1) hcon
    (ρ.invariantsDoubleCosetOperator_eq_relIndex_smul_invariantsUOperator K hK)
    (hK.isUnit_index (K.isOpen_conjAct_smul_subgroupOf hKo _)) hT

section Kernel

variable (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
  (hK : TauCeti.HasUnitProOrder A K) (hKo : IsOpen (K : Set G))
  (hf : K.HasIwahoriFactorization N N' φ) (ha : a ∈ K.positiveSubmonoid N N' φ)
  (hexp : ∀ n ∈ N, ∃ k : ℕ, φ a ^ k * n * (φ a ^ k)⁻¹ ∈ K ⊓ N)
  (haK : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ)

include hker hK hKo hf ha hexp haK

/-- **The kernel of the projection on `V^K`.** Let `ρ` be smooth, let `pr` have kernel `V(N)`, and
let the compact open subgroup `K`, of pro-order invertible in `A`, have an Iwahori factorization.
Let `a` be a positive element with `a⁻¹ φ⁻¹(K) a ⊆ φ⁻¹(K)` such that some power of `φ a` conjugates
any given element of `N` into `K ∩ N`. Then the kernel of `pr` on `V^K` is the stable kernel of
`[K a K]`. -/
theorem ker_invariantsComap_eq_iSup_ker_invariantsDoubleCosetOperator_pow :
    LinearMap.ker (pr.invariantsComap K) =
      ⨆ n, LinearMap.ker (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) :=
  pr.ker_invariantsComap_eq_iSup_ker_pow_of_eq_smul hker hK hf.exists_eq_mul (fun _ h ↦ h.1) haK
    (Subgroup.mem_positiveSubmonoid_iff.1 ha).1 (Subgroup.mem_positiveSubmonoid_iff.1 ha).2 hexp
    (ρ.invariantsDoubleCosetOperator_eq_relIndex_smul_invariantsUOperator K hK)
    (hK.isUnit_index (K.isOpen_conjAct_smul_subgroupOf hKo _))

/-- `V^K` is the direct sum of the kernel of the projection and of the stable range of `[K a K]`,
under the hypotheses of
`Representation.IntertwiningMap.ker_invariantsComap_eq_iSup_ker_invariantsDoubleCosetOperator_pow`,
if `[K a K]` is stable on `V^K`. -/
theorem isCompl_ker_iInf_range_invariantsDoubleCosetOperator_pow
    (hT : (ρ.invariantsDoubleCosetOperator K (φ a)).IsStable) :
    IsCompl (LinearMap.ker (pr.invariantsComap K))
      (⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n)) := by
  rw [pr.ker_invariantsComap_eq_iSup_ker_invariantsDoubleCosetOperator_pow hker hK hKo hf ha hexp
    haK]
  exact hT.isCompl_iSup_ker_pow_iInf_range_pow

/-- **The stable range does not depend on the element**: `[K a K]` and `[K b K]` have the same
stable range for elements `a` and `b` with commuting images in `G` that satisfy the hypotheses of
`Representation.IntertwiningMap.ker_invariantsComap_eq_iSup_ker_invariantsDoubleCosetOperator_pow`,
if both operators are stable. -/
theorem iInf_range_invariantsDoubleCosetOperator_pow_eq_of_commute
    (hb : b ∈ K.positiveSubmonoid N N' φ)
    (hexpb : ∀ n ∈ N, ∃ k : ℕ, φ b ^ k * n * (φ b ^ k)⁻¹ ∈ K ⊓ N)
    (hbK : ∀ m ∈ K.comap φ, b⁻¹ * m * b ∈ K.comap φ)
    (hT : (ρ.invariantsDoubleCosetOperator K (φ a)).IsStable)
    (hTb : (ρ.invariantsDoubleCosetOperator K (φ b)).IsStable) (hab : Commute (φ a) (φ b)) :
    ⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) =
      ⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ b) ^ n) :=
  hT.iInf_range_pow_eq_of_commute hTb
    (ρ.commute_invariantsDoubleCosetOperator_of_mem_positiveSubmonoid hf ha haK hb hbK hab)
    ((pr.ker_invariantsComap_eq_iSup_ker_invariantsDoubleCosetOperator_pow hker hK hKo hf ha hexp
      haK).symm.trans (pr.ker_invariantsComap_eq_iSup_ker_invariantsDoubleCosetOperator_pow hker hK
        hKo hf hb hexpb hbK))

end Kernel

/-! ### The canonical lifting -/

section Stable

variable (hsurj : Function.Surjective pr)
  (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
  (hK : TauCeti.HasUnitProOrder A K) (hKo : IsOpen (K : Set G))
  (hf : K.HasIwahoriFactorization N N' φ) (ha : K.IsStrictlyPositive N N' φ a)
  (haK : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ)
  (hT : (ρ.invariantsDoubleCosetOperator K (φ a)).IsStable)

include hsurj hker hK hKo hf ha haK hT in
/-- Let `ρ` be smooth, let `pr : V → W` be a surjective intertwining map with kernel `V(N)`, let the
compact open subgroup `K`, of pro-order invertible in `A`, have an Iwahori factorization, and let
`a` be a strictly positive element with `a⁻¹ φ⁻¹(K) a ⊆ φ⁻¹(K)` such that `[K a K]` is stable on
`V^K`. Then `pr` maps the stable range of `[K a K]` bijectively onto the vectors of `W` fixed by
`φ⁻¹(K)`. -/
theorem invariantsComap_domRestrict_stableRange_bijective :
    Function.Bijective ((pr.invariantsComap K).domRestrict
      (⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n))) :=
  pr.invariantsComap_domRestrict_bijective_of_isStable hsurj hker hK
    hf.exists_eq_mul (fun _ h ↦ h.1) haK
    (Subgroup.mem_positiveSubmonoid_iff.1 ha.mem_positiveSubmonoid).1
    (Subgroup.mem_positiveSubmonoid_iff.1 ha.mem_positiveSubmonoid).2
    ha.exists_pow_mul_mul_inv_mem ha.exists_inv_pow_mul_mul_mem
    (ρ.invariantsDoubleCosetOperator_eq_relIndex_smul_invariantsUOperator K hK)
    (hK.isUnit_index (K.isOpen_conjAct_smul_subgroupOf hKo _)) hT

/-- **The canonical lifting.** Under the hypotheses of
`Representation.IntertwiningMap.invariantsComap_domRestrict_stableRange_bijective`, this is the
isomorphism of the stable range of `[K a K]` with the vectors of `W` fixed by `φ⁻¹(K)` that is given
by `pr`. Its inverse is the canonical lifting. -/
noncomputable def stableRangeEquiv :
    (⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) :
      Submodule A (invariants (ρ.comp K.subtype))) ≃ₗ[A]
      invariants (J.comp (K.comap φ).subtype) :=
  .ofBijective _ <|
    pr.invariantsComap_domRestrict_stableRange_bijective hsurj hker hK hKo hf ha haK hT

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

/-- **The operators on canonical lifts.** Under the hypotheses of
`Representation.IntertwiningMap.stableRangeEquiv` on `ρ`, `pr`, `K` and `a`, for a positive element
`b` with `b⁻¹ φ⁻¹(K) b ⊆ φ⁻¹(K)` such that `φ a` and `φ b` commute, the operator `[K b K]` sends the
canonical lift of `w` to the canonical lift of the vector `w' = [K : K ∩ b K b⁻¹] • b w`, which is
again fixed by `φ⁻¹(K)`. -/
theorem invariantsDoubleCosetOperator_stableRangeEquiv_symm_apply
    (hb : b ∈ K.positiveSubmonoid N N' φ) (hbK : ∀ m ∈ K.comap φ, b⁻¹ * m * b ∈ K.comap φ)
    (hab : Commute (φ a) (φ b)) {w w' : invariants (J.comp (K.comap φ).subtype)}
    (hw : (w' : W) = ((ConjAct.toConjAct (φ b) • K).relIndex K : A) • J b w) :
    ρ.invariantsDoubleCosetOperator K (φ b)
        ((pr.stableRangeEquiv hsurj hker hK hKo hf ha haK hT).symm w) =
      (pr.stableRangeEquiv hsurj hker hK hKo hf ha haK hT).symm w' := by
  set e := pr.stableRangeEquiv hsurj hker hK hKo hf ha haK hT
  have hmaps := Submodule.map_le_iff_le_comap.1 <| Module.End.map_iInf_range_pow_le
    (ρ.commute_invariantsDoubleCosetOperator_of_mem_positiveSubmonoid hf ha.mem_positiveSubmonoid
      haK hb hbK hab).eq
  have h : e ⟨_, hmaps (e.symm w).property⟩ = w' := by
    refine Subtype.ext ?_
    rw [stableRangeEquiv_apply, coe_invariantsComap_apply,
      pr.map_invariantsDoubleCosetOperator_of_mem_positiveSubmonoid hker.ge hf hb hbK,
      ← coe_invariantsComap_apply, pr.invariantsComap_stableRangeEquiv_symm_apply, hw]
  exact congrArg Subtype.val (e.eq_symm_apply.2 h)

include hsurj hker hK hKo hf ha haK hT

/-- The case of
`Representation.IntertwiningMap.bijOn_invariantsDoubleCosetOperator_iInf_range_pow_of_commute` in
which `pr` is surjective. -/
private theorem bijOn_invariantsDoubleCosetOperator_iInf_range_pow_of_surjective
    (hb : b ∈ K.positiveSubmonoid N N' φ)
    (hbK : b ∈ Subgroup.normalizer (K.comap φ : Set M)) (hab : Commute (φ a) (φ b)) :
    Set.BijOn (ρ.invariantsDoubleCosetOperator K (φ b))
      (⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) :
        Submodule A (invariants (ρ.comp K.subtype)))
      (⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) :
        Submodule A (invariants (ρ.comp K.subtype))) := by
  let e := pr.stableRangeEquiv hsurj hker hK hKo hf ha haK hT
  have hu : IsUnit ((ConjAct.toConjAct (φ b) • K).relIndex K : A) :=
    hK.isUnit_index (K.isOpen_conjAct_smul_subgroupOf hKo (φ b))
  have h := Function.Semiconj.bijOn_range (f := Subtype.val ∘ e.symm)
    (fa := ((ConjAct.toConjAct (φ b) • K).relIndex K : A) • J.invariantsNormalizer hbK)
    (fun w ↦ (pr.invariantsDoubleCosetOperator_stableRangeEquiv_symm_apply hsurj hker hK hKo hf ha
      haK hT hb (fun m hm ↦ (Subgroup.mem_normalizer_iff''.1 hbK m).1 hm) hab (by simp)).symm)
    (by
      rw [Algebra.smul_def, ← Module.End.isUnit_iff]
      exact (hu.map _).mul ((Module.End.isUnit_iff _).2 (J.invariantsNormalizer_bijective hbK)))
    (Subtype.val_injective.comp e.symm.injective)
  simpa only [e.symm.surjective.range_comp, Subtype.range_coe_subtype,
    SetLike.setOfPred_mem_eq] using h

omit hsurj

/-- **The positive elements act bijectively on the stable range.** Let `ρ` be smooth, let `pr` have
kernel `V(N)`, let the compact open subgroup `K`, of pro-order invertible in `A`, have an Iwahori
factorization, and let `a` be a strictly positive element with `a⁻¹ φ⁻¹(K) a ⊆ φ⁻¹(K)` such that
`[K a K]` is stable on `V^K`. If `b` is a positive element that normalizes `φ⁻¹(K)`, and `φ a`
and `φ b` commute, then `[K b K]` is a bijection of the stable range of `[K a K]`. -/
theorem bijOn_invariantsDoubleCosetOperator_iInf_range_pow_of_commute
    (hb : b ∈ K.positiveSubmonoid N N' φ)
    (hbK : b ∈ Subgroup.normalizer (K.comap φ : Set M)) (hab : Commute (φ a) (φ b)) :
    Set.BijOn (ρ.invariantsDoubleCosetOperator K (φ b))
      (⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) :
        Submodule A (invariants (ρ.comp K.subtype)))
      (⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) :
        Submodule A (invariants (ρ.comp K.subtype))) := by
  -- Replace the codomain of `pr` by the range of `pr`.
  let pr' := pr.codRestrict (IntertwiningMap.range _ _ pr) fun v ↦ ⟨v, rfl⟩
  have hpr' : pr'.toLinearMap = pr.toLinearMap.rangeRestrict :=
    LinearMap.ext fun v ↦ Subtype.ext (codRestrict_apply_coe pr _ _ v)
  refine pr'.bijOn_invariantsDoubleCosetOperator_iInf_range_pow_of_surjective ?_ ?_ hK hKo hf ha haK
    hT hb hbK hab
  · rw [← coe_toLinearMap, hpr']
    exact pr.toLinearMap.surjective_rangeRestrict
  · rw [hpr']
    exact pr.toLinearMap.ker_rangeRestrict.trans hker

/-- **The stable range is the range of a single operator.** Under the hypotheses of
`Representation.IntertwiningMap.bijOn_invariantsDoubleCosetOperator_iInf_range_pow_of_commute` on
`pr`, `K` and `a`, there is a bound such that for all larger `n` the range of `[K b aⁿ K]` on `V^K`
is the stable range of `[K a K]`, for every positive element `b` that normalizes `φ⁻¹(K)` and whose
image in `G` commutes with `φ a`. -/
theorem eventually_range_invariantsDoubleCosetOperator_mul_pow_eq :
    ∀ᶠ n : ℕ in atTop, ∀ b ∈ K.positiveSubmonoid N N' φ,
      b ∈ Subgroup.normalizer (K.comap φ : Set M) → Commute (φ a) (φ b) →
        LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ (b * a ^ n))) =
          ⨅ n, LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ a) ^ n) := by
  filter_upwards [hT.eventually_iInf_range_pow_eq] with n hn b hb hbK hab
  have hpow : ρ.invariantsUOperator K hK (φ (b * a ^ n)) =
      ρ.invariantsUOperator K hK (φ b) * ρ.invariantsUOperator K hK (φ a) ^ n := by
    rw [ρ.invariantsUOperator_pow_of_mem_positiveSubmonoid hK hf ha.mem_positiveSubmonoid haK,
      ρ.invariantsUOperator_mul_of_mem_positiveSubmonoid hK hf hb
        (pow_mem ha.mem_positiveSubmonoid n)
        (Set.inv_pow_mul_mul_mem_of_forall (s := (K.comap φ : Set M)) haK n)]
  have h : LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ (b * a ^ n))) =
      LinearMap.range (ρ.invariantsDoubleCosetOperator K (φ b) *
        ρ.invariantsDoubleCosetOperator K (φ a) ^ n) := by
    have hu (c : M) : IsUnit ((ConjAct.toConjAct (φ c) • K).relIndex K : A) :=
      hK.isUnit_index (K.isOpen_conjAct_smul_subgroupOf hKo _)
    simp only [ρ.invariantsDoubleCosetOperator_eq_relIndex_smul_invariantsUOperator K hK,
      hpow, smul_pow, smul_mul_smul_comm,
      LinearMap.range_smul_of_isUnit _ (hu _),
      LinearMap.range_smul_of_isUnit _ ((hu b).mul ((hu a).pow n))]
  rw [h, Module.End.mul_eq_comp, LinearMap.range_comp, ← hn]
  exact SetLike.coe_injective <| (Submodule.map_coe _ _).trans
    (pr.bijOn_invariantsDoubleCosetOperator_iInf_range_pow_of_commute hker hK hKo hf ha haK hT hb
      hbK hab).image_eq

end Stable

/-! ### Invertible double coset operators -/

section Unit

section Le

variable {K₁ : Subgroup G} [CompactSpace K₁]

/-- Let `ρ` be smooth, and let `pr : V → W` be a surjective intertwining map with kernel `V(N)`. Let
the compact subgroup `K` be a product `K₁ φ(φ⁻¹(K))`, where `K₁ ≤ K` is a compact subgroup of
pro-order invertible in `A` that `φ(φ⁻¹(K))` normalizes. Let every element of `K₁` be a product
`n φ(m) l` with `n ∈ N`, `m ∈ φ⁻¹(K₁)` and `l ∈ K₁ ∩ N'`, and let `a` be strictly positive for `K₁`,
such that conjugation by `a⁻¹` maps `φ⁻¹(K₁)` and `φ⁻¹(K)` into themselves. Then for every `w ∈ W`
fixed by `φ⁻¹(K)` some `aᵏ w` is the image under `pr` of a vector of `V^K`. The pro-order of `K`
need not be invertible. -/
theorem exists_mem_invariants_apply_eq_pow_apply_of_le (hsurj : Function.Surjective pr)
    (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
    (hK₁ : TauCeti.HasUnitProOrder A K₁) (hK₁K : K₁ ≤ K)
    (hKM : ∀ k ∈ K, ∃ c ∈ K₁, ∃ m ∈ K.comap φ, k = c * φ m)
    (hnorm : ∀ m ∈ K.comap φ, φ m ∈ Subgroup.normalizer (K₁ : Set G))
    (hdec : ∀ c ∈ K₁, ∃ n ∈ N, ∃ m ∈ K₁.comap φ, ∃ l ∈ K₁ ⊓ N', c = n * φ m * l)
    (ha : K₁.IsStrictlyPositive N N' φ a)
    (haK₁ : ∀ m ∈ K₁.comap φ, a⁻¹ * m * a ∈ K₁.comap φ)
    (haK : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ)
    {w : W} (hw : w ∈ invariants (J.comp (K.comap φ).subtype)) :
    ∃ k : ℕ, ∃ v ∈ invariants (ρ.comp K.subtype), pr v = J (a ^ k) w := by
  have hle : K₁.comap φ ≤ K.comap φ := Subgroup.comap_mono hK₁K
  obtain ⟨n, v, hv, hvw⟩ := pr.exists_apply_eq_apply_pow_apply hsurj hker.ge hK₁ hdec haK₁
    ha.exists_inv_pow_mul_mul_mem (invariants_comp_subtype_antitone hle hw)
  -- `pr v` is fixed by `φ⁻¹(K)`, so the finitely many vectors `m v - v` are killed by a power.
  have hcoinv (m : M) (hm : m ∈ K.comap φ) :
      ρ (φ m) v - v ∈ Coinvariants.ker (ρ.comp N.subtype) := by
    have h := invariants_comp_subtype_antitone (ρ := J) (fun m hm ↦ Subgroup.mem_map.2
      ⟨_, Set.inv_pow_mul_mul_mem_of_forall (s := (K.comap φ : Set M)) haK n m hm,
        by simp [-map_pow, mul_assoc]⟩)
      (J.invariantsConjLinearEquiv (K.comap φ) (a ^ n) ⟨w, hw⟩).property
    rw [invariantsConjLinearEquiv_apply, ← hvw] at h
    rw [← hker, LinearMap.mem_ker, map_sub, toLinearMap_apply, toLinearMap_apply, sub_eq_zero]
    exact (pr.apply_map_apply m v).trans (mem_invariants_comp_subtype_iff.1 h hm)
  have hfin : ((fun g ↦ ρ g v) '' (K : Set G)).Finite :=
    (ρ.isLocallyConstant_orbit v).finite_image_of_isCompact (isCompact_iff_compactSpace.2 ‹_›)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ m ∈ K.comap φ,
      ρ.uOperator K₁ hK₁ (φ a ^ k) (ρ (φ m) v) = ρ.uOperator K₁ hK₁ (φ a ^ k) v := by
    have h := (Filter.eventually_all_finite hfin (l := atTop) (p := fun x (k : ℕ) ↦
      x - v ∈ Coinvariants.ker (ρ.comp N.subtype) → ρ.uOperator K₁ hK₁ (φ a ^ k) (x - v) = 0)).2
        fun x _ ↦ ?_
    · exact h.exists.imp fun k h m hm ↦ by
        simpa [sub_eq_zero] using h _ ⟨φ m, hm, rfl⟩ (hcoinv m hm)
    · by_cases hx : x - v ∈ Coinvariants.ker (ρ.comp N.subtype)
      · exact (eventually_uOperator_apply_eq_zero_of_mem_coinvariantsKer hK₁ (fun n hn ↦
          (ha.eventually_pow_mul_mul_inv_mem hn).mono fun _ h ↦ h.1) hx).mono fun _ h _ ↦ h
      · exact .of_forall fun _ h ↦ absurd h hx
  refine ⟨k + n, ρ.uOperator K₁ hK₁ (φ a ^ k) v,
    mem_invariants_comp_subtype_iff.2 fun g hg ↦ ?_, ?_⟩
  · obtain ⟨c, hc, m, hm, rfl⟩ := hKM g hg
    have hm' := Set.inv_pow_mul_mul_mem_of_forall (s := (K.comap φ : Set M)) haK k m hm
    rw [mem_stabilizer, map_mul, mul_apply_eq_comp,
      ← uOperator_mul_left_apply_of_mem_normalizer ρ K₁ hK₁ (hnorm m hm),
      show φ m * φ a ^ k = φ a ^ k * φ ((a ^ k)⁻¹ * m * a ^ k) by simp [mul_assoc],
      uOperator_mul_right_apply, hk _ hm']
    exact mem_invariants_comp_subtype_iff.1 (ρ.uOperator_apply_mem_invariants K₁ hK₁ _ v) hc
  · rw [← map_pow, pr.map_uOperator_apply hker.ge hK₁ hdec
      (Set.inv_pow_mul_mul_mem_of_forall (s := (K₁.comap φ : Set M)) haK₁ k) (fun l hl ↦ ?_) hv,
      hvw, pow_add, map_mul, mul_apply_eq_comp]
    rw [map_pow]
    exact (Subgroup.inv_pow_mul_mul_mem_of_mem_positiveSubmonoid ha.mem_positiveSubmonoid k hl).1

/-- **Bijectivity for an invertible operator, with a smaller subgroup of invertible pro-order.** Let
`ρ` be smooth, and let `pr : V → W` be a surjective intertwining map with kernel `V(N)`. Let the
compact subgroup `K` be a product `K₁ φ(φ⁻¹(K))`, where `K₁ ≤ K` is a compact subgroup of pro-order
invertible in `A` that `φ(φ⁻¹(K))` normalizes. Let every element of `K₁` be a product `n φ(m) l`
with `n ∈ K₁ ∩ N`, `m ∈ φ⁻¹(K₁)` and `l ∈ K₁ ∩ N'`, as in an Iwahori factorization of `K₁`. Let `a`
be strictly positive for `K₁`, such that conjugation by `a⁻¹` maps `φ⁻¹(K₁)` and `φ⁻¹(K)` into
themselves. If `[K a K]` is invertible on `V^K`, then `pr` maps `V^K` isomorphically onto the
vectors of `W` fixed by `φ⁻¹(K)`. For an Iwahori subgroup `K` one can take its pro-`p` radical for
`K₁`. -/
theorem invariantsComap_bijective_of_isUnit_of_le (hsurj : Function.Surjective pr)
    (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
    (hK₁ : TauCeti.HasUnitProOrder A K₁) (hK₁K : K₁ ≤ K)
    (hKM : ∀ k ∈ K, ∃ c ∈ K₁, ∃ m ∈ K.comap φ, k = c * φ m)
    (hnorm : ∀ m ∈ K.comap φ, φ m ∈ Subgroup.normalizer (K₁ : Set G))
    (hdec : ∀ c ∈ K₁, ∃ n ∈ K₁ ⊓ N, ∃ m ∈ K₁.comap φ, ∃ l ∈ K₁ ⊓ N', c = n * φ m * l)
    (ha : K₁.IsStrictlyPositive N N' φ a)
    (haK₁ : ∀ m ∈ K₁.comap φ, a⁻¹ * m * a ∈ K₁.comap φ)
    (haK : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ)
    (hT : IsUnit (ρ.invariantsDoubleCosetOperator K (φ a))) :
    Function.Bijective (pr.invariantsComap K) := by
  set T := ρ.invariantsDoubleCosetOperator K (φ a)
  let q : A := ((ConjAct.toConjAct (φ a) • K).relIndex K : A)
  let i := Submodule.inclusion (ρ.invariants_comp_subtype_antitone hK₁K)
  have hTU : i ∘ₗ T = (q • ρ.invariantsUOperator K₁ hK₁ (φ a)) ∘ₗ i := by
    ext v
    have h := ρ.doubleCosetOperator_apply_eq_relIndex_smul_uOperator_of_subset_mul K₁ hK₁
      (t := φ a) hK₁K (fun k hk ↦ ?_) v.property
    · simpa [T, q, i, Nat.cast_smul_eq_nsmul] using h
    · obtain ⟨c, hc, m, hm, rfl⟩ := hKM k hk
      exact ⟨c, hc, φ m, Subgroup.mem_conjAct_smul_iff.2 (by simpa using haK m hm), rfl⟩
  have hpow (k : ℕ) (v : invariants (ρ.comp K.subtype)) :
      q ^ k • (ρ.invariantsUOperator K₁ hK₁ (φ a) ^ k) (i v) = i ((T ^ k) v) := by
    simpa only [smul_pow, LinearMap.smul_apply] using Module.End.pow_apply_of_comp_eq hTU k v
  have hbij (k : ℕ) := (Module.End.isUnit_iff _).1 (hT.pow k)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨k, hk⟩ := (pr.apply_eq_zero_iff_exists_invariantsUOperator_pow_apply_eq_zero hker hK₁
      (L := (K₁ ⊓ N' : Subgroup G)) hdec inf_le_left haK₁
      (Subgroup.mem_positiveSubmonoid_iff.1 ha.mem_positiveSubmonoid).1
      (Subgroup.mem_positiveSubmonoid_iff.1 ha.mem_positiveSubmonoid).2
      ha.exists_pow_mul_mul_inv_mem (i v)).1
      ((pr.coe_invariantsComap_apply K v).symm.trans (congrArg Subtype.val hv))
    refine (hbij k).injective (Submodule.inclusion_injective
      (ρ.invariants_comp_subtype_antitone hK₁K) ?_)
    exact (hpow k v).symm.trans (by rw [hk, smul_zero, map_zero, map_zero])
  · intro w
    obtain ⟨k, v, hv, hvw⟩ := pr.exists_mem_invariants_apply_eq_pow_apply_of_le hsurj hker
      hK₁ hK₁K hKM hnorm (Subgroup.exists_mem_eq_mul hdec) ha haK₁ haK w.property
    obtain ⟨u, hu⟩ := (hbij k).surjective ⟨v, hv⟩
    refine ⟨q ^ k • u, Subtype.ext ((J.apply_bijective (a ^ k)).injective ?_)⟩
    have hUu := hpow k u
    rw [hu] at hUu
    have h := pr.map_invariantsUOperator_pow_apply hker.ge hK₁ (L := (K₁ ⊓ N' : Subgroup G))
      (Subgroup.exists_mem_eq_mul hdec) haK₁
      (fun l hl ↦ ((Subgroup.mem_positiveSubmonoid_iff.1 ha.mem_positiveSubmonoid).2 l hl).1) k
      (q ^ k • i u)
    rw [map_smul, hUu] at h
    rw [coe_invariantsComap_apply, hvw.symm.trans h]
    simp [i]

end Le

variable (hsurj : Function.Surjective pr)
  (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp N.subtype))
  (hK : TauCeti.HasUnitProOrder A K)
  (hf : K.HasIwahoriFactorization N N' φ) (ha : K.IsStrictlyPositive N N' φ a)
  (haK : ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ)

include hsurj hker hK hf ha haK

/-- **Bijectivity for an invertible operator.** Let `ρ` be smooth, let `pr : V → W` be a surjective
intertwining map with kernel `V(N)`, let the compact subgroup `K`, of pro-order invertible in `A`,
have an Iwahori factorization, and let `a` be a strictly positive element with
`a⁻¹ φ⁻¹(K) a ⊆ φ⁻¹(K)`. If `[K a K]` is invertible on `V^K`, then `pr` maps `V^K` isomorphically
onto the vectors of `W` fixed by `φ⁻¹(K)`. -/
theorem invariantsComap_bijective_of_isUnit
    (hT : IsUnit (ρ.invariantsDoubleCosetOperator K (φ a))) :
    Function.Bijective (pr.invariantsComap K) :=
  pr.invariantsComap_bijective_of_isUnit_of_le hsurj hker hK le_rfl
    (fun k hk ↦ ⟨k, hk, 1, one_mem _, by simp⟩) (fun _ hm ↦ Subgroup.le_normalizer hm)
    hf.exists_eq_mul ha haK haK hT

/-- **Bijectivity for an invertible element of the Hecke algebra.** Under the hypotheses of
`Representation.IntertwiningMap.invariantsComap_bijective_of_isUnit` on `ρ`, `pr`, `K` and `a`, if
the indicator of `K φ(a) K` is invertible in the Hecke algebra of `(G, K)` over `A`, then `pr` maps
`V^K` isomorphically onto the vectors of `W` fixed by `φ⁻¹(K)`. This condition on `a` does not
involve `ρ`. The index of `K ∩ φ(a) K φ(a)⁻¹` in `K` is assumed to be finite, which is automatic if
`K` is open (`Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact`). -/
theorem invariantsComap_bijective_of_isUnit_indicatorDoubleCoset
    [(ConjAct.toConjAct (φ a) • K).IsFiniteRelIndex K]
    (hT : IsUnit (Subgroup.HeckeFunctionAlgebra.indicatorDoubleCoset K A (φ a))) :
    Function.Bijective (pr.invariantsComap K) :=
  pr.invariantsComap_bijective_of_isUnit hsurj hker hK hf ha haK
    (ρ.isUnit_invariantsDoubleCosetOperator_of_isUnit_indicatorDoubleCoset hT)

end Unit

end IntertwiningMap

/-! ### Admissible representations -/

/-- **Admissibility of the Jacquet module.** Let `A` be artinian, let `ρ` be an admissible
representation of `G`, let `φ : M → G` be a continuous homomorphism, and let `pr : V → W` be a
surjective intertwining map that kills the vectors `n v - v` with `n ∈ N`. Suppose that every
compact open subgroup of `M` contains `φ⁻¹(K)` for some compact open subgroup `K` of `G`, of
pro-order invertible in `A`, such that `K ⊆ N φ(φ⁻¹(K)) L` for a set `L`, where for some `a` in
`M` the element `a⁻¹` conjugates `φ⁻¹(K)` into itself and `L` into `K`, and the powers of `φ(a)⁻¹`
conjugate `L` into every neighbourhood of `1`. Then `W` is an admissible representation of `M`. For
an Iwahori factorization `L` is `K ∩ N'`, and `a` is positive. -/
theorem IsAdmissible.of_surjective_of_coinvariantsKer_le [IsArtinianRing A] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {ρ : Representation A G V} [IsAdmissible ρ] [TopologicalSpace M]
    [SeparatelyContinuousMul M] {J : Representation A M W} (hφ : Continuous φ)
    (pr : IntertwiningMap (ρ.comp φ) J) (hsurj : Function.Surjective pr)
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (h : ∀ U : OpenSubgroup M, IsCompact (U : Set M) → ∃ (K : Subgroup G) (L : Set G) (a : M),
      IsCompact (K : Set G) ∧ IsOpen (K : Set G) ∧ TauCeti.HasUnitProOrder A K ∧
      (∀ c ∈ K, ∃ n ∈ N, ∃ m ∈ K.comap φ, ∃ l ∈ L, c = n * φ m * l) ∧
      (∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ) ∧ (∀ l ∈ L, (φ a)⁻¹ * l * φ a ∈ K) ∧
      (∀ U ∈ 𝓝 (1 : G), ∃ k : ℕ, ∀ l ∈ L, (φ a ^ k)⁻¹ * l * φ a ^ k ∈ U) ∧ K.comap φ ≤ U) :
    IsAdmissible J := by
  have : IsSmooth (ρ.comp φ) := IsSmooth.comp hφ
  have : IsSmooth J := IsSmooth.of_surjective pr hsurj
  refine IsAdmissible.of_forall_le (p := fun K : Subgroup G ↦ IsCompact (K : Set G) ∧
    IsOpen (K : Set G) ∧ Function.Surjective (pr.invariantsComap K)) (U := fun K ↦ K.comap φ)
    (fun U hU ↦ ?_) fun K ⟨hKc, hKo, hKs⟩ ↦ ?_
  · obtain ⟨K, L, a, hKc, hKo, hK, hdec, haK, hL, hcon, hKU⟩ := h U hU
    have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    exact ⟨K, ⟨hKc, hKo, pr.invariantsComap_surjective_of_eq_smul hsurj hN hK hdec haK hL hcon
      (one_smul _ _).symm isUnit_one
      (IsAdmissible.isStable_invariants hKo _).exists_range_pow_succ_eq⟩, hKU⟩
  · have : Module.Finite A (invariants (ρ.comp K.subtype)) :=
      IsAdmissible.finite_invariants (ρ := ρ) ⟨K, hKo⟩ hKc
    exact isNoetherian_of_surjective _ (LinearMap.range_eq_top.2 hKs)

/-- **Admissibility of the Jacquet module from Iwahori factorizations.** Let `A` be artinian, let
the compact open subgroups of `G` of pro-order invertible in `A` form a neighbourhood basis of `1`,
let `ρ` be an admissible representation of `G`, and let the topology of `M` be induced by
`φ : M → G`. Suppose that every neighbourhood of `1` in `G` contains a compact open subgroup `K`
with an Iwahori factorization, for which some `a` in `M` with `a⁻¹ φ⁻¹(K) a ⊆ φ⁻¹(K)` is strictly
positive. If `pr : V → W` is a surjective intertwining map that kills the vectors `n v - v` with
`n ∈ N`, then `W` is an admissible representation of `M`. -/
theorem IsAdmissible.of_surjective_of_forall_exists_hasIwahoriFactorization [IsArtinianRing A]
    [TopologicalSpace G] [SeparatelyContinuousMul G] {ρ : Representation A G V} [IsAdmissible ρ]
    [TopologicalSpace M] {J : Representation A M W}
    (hA : TauCeti.HasCofinalUnitProOrder A G) (hφ : IsInducing φ)
    (pr : IntertwiningMap (ρ.comp φ) J) (hsurj : Function.Surjective pr)
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap)
    (h : ∀ s ∈ 𝓝 (1 : G), ∃ (K : Subgroup G) (a : M), (K : Set G) ⊆ s ∧ IsCompact (K : Set G) ∧
      IsOpen (K : Set G) ∧ K.HasIwahoriFactorization N N' φ ∧ K.IsStrictlyPositive N N' φ a ∧
      ∀ m ∈ K.comap φ, a⁻¹ * m * a ∈ K.comap φ) :
    IsAdmissible J := by
  have : SeparatelyContinuousMul M := hφ.separatelyContinuousMul φ
  refine IsAdmissible.of_surjective_of_coinvariantsKer_le hφ.continuous pr hsurj hN fun U _ ↦ ?_
  have hU : (U : Set M) ∈ 𝓝 1 := U.isOpen.mem_nhds U.one_mem
  rw [hφ.nhds_eq_comap, map_one] at hU
  obtain ⟨s, hs, hsU⟩ := hU
  obtain ⟨K₀, hK₀c, hK₀, hK₀s⟩ := hA.exists_openSubgroup_subset hs
  obtain ⟨K, a, hKK₀, hKc, hKo, hf, ha, haK⟩ := h K₀ (K₀.isOpen.mem_nhds K₀.one_mem)
  exact ⟨K, K ⊓ N', a, hKc, hKo, hK₀.mono_openSubgroup (H := ⟨K, hKo⟩) hK₀c hKK₀, fun c hc ↦
    let ⟨n, hn, h⟩ := hf.exists_eq_mul c hc
    ⟨n, hn.2, h⟩, haK,
    fun l hl ↦ ((Subgroup.mem_positiveSubmonoid_iff.1 ha.mem_positiveSubmonoid).2 l hl).1,
    ha.exists_inv_pow_mul_mul_mem, fun x hx ↦ hsU (hK₀s (hKK₀ hx))⟩

end Representation
