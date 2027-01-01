/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Scale
public import TauCeti.Combinatorics.Young.HookLength.Jack
public import TauCeti.RepresentationTheory.Character.Spherical
public import TauCeti.RepresentationTheory.Symmetric.MatchingGelfandPair
public import TauCeti.RepresentationTheory.Symmetric.Stable.WeightedHallInner
import TauCeti.Combinatorics.Young.HookLength.Scale
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.GroupTheory.DoubleCoset.Orbits
import TauCeti.RepresentationTheory.Character.Spherical.Integral
import TauCeti.RepresentationTheory.Character.Spherical.Orthogonality
import TauCeti.RepresentationTheory.CharacterTable.Cyclotomic.FieldOfValues
import TauCeti.RepresentationTheory.HeckeAlgebra.FixedDimension
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
import TauCeti.RepresentationTheory.Symmetric.Specht.PerfectMatching

/-!
# The zonal characteristic

Let `D` be a perfect matching of a set `α` with `2 n` points and let `K` be its centralizer in the
group of permutations of `α`, the hyperoctahedral group of order `2 ^ n * n !`. The double cosets
`K g K` are classified by the coset type of `g`, a partition of `n`
(`TauCeti.PerfectMatching.cosetType`). Recording this partition by a power-sum product gives a
linear map from the functions on the permutations to the symmetric functions of degree `n`,

`ch'(f) = ∑_g f(g) p_(type g)`,

the analogue for the pair `(S_{2 n}, H_n)` of the Frobenius characteristic of `S_n`. On the
bi-`K`-invariant functions the normalized map `|K|⁻¹ ch'` is bijective, and it is an isometry from
the counting pairing `∑_g f(g) h(g)` to the scalar product `⟨p_μ, p_ν⟩_2 = δ_(μν) 2 ^ ℓ(μ) z_μ`,
the scalar product of the Jack functions for the parameter `α = 2`.

The image of the spherical function `ω` of a representation `ρ` of the permutation group is

`Z_ρ = |K|⁻¹ ch'(ω) = ∑_μ (2 ^ n * n ! / (2 ^ ℓ(μ) * z_μ)) ω(g_μ) p_μ`,

for `g_μ` of coset type `μ`. If `ρ` is the Specht module of the shape `2 λ`, for a partition `λ` of
`n`, this is the zonal symmetric function `Z_λ`. For irreducible representations the functions `Z_ρ`
are orthogonal, with `⟨Z_ρ, Z_ρ⟩_2 = (2 n)! dim(ρ^K) / dim ρ`. For the Specht module of the shape
`2 λ` the hook-length formula turns this norm into the hook product
`h(2 λ) = c_λ(2) c'_λ(2) = ∏_{s ∈ λ} (2 a(s) + l(s) + 1) (2 a(s) + l(s) + 2)`.

The coordinate of `Z_ρ` at `p_(type g)` is the spherical scalar `|K g K / K| ω(g)`. For irreducible
`ρ` it is an algebraic integer: it is the eigenvalue of the double coset operator `[K g K]` on `ρ^K`
if this fixed space is a line, and it vanishes if the fixed space is zero. Since the characters of a
symmetric group are integer-valued, the coordinates are in fact integers, for every representation
`ρ` over a field of characteristic zero such that `ρ^K` has dimension at most one.

The bijection `|K|⁻¹ ch'` is linear only: the convolution of bi-invariant functions on a fixed
permutation group does not correspond to the product of symmetric functions, which changes the
degree.

## Main definitions

* `TauCeti.PerfectMatching.cosetTypeCharacteristic`: the linear map `ch'`.
* `TauCeti.PerfectMatching.zonalCharacteristic`: the linear equivalence `|K|⁻¹ ch'` from the
  bi-`K`-invariant functions to the symmetric functions of degree `n`.
* `TauCeti.PerfectMatching.zonalSymmetricFunction`: the symmetric function `Z_ρ`.

## Main results

* `TauCeti.PerfectMatching.cosetTypeCharacteristic_indicator_doubleCoset`:
  `ch'(1_(K g K)) = |K g K| p_(type g)`.
* `TauCeti.PerfectMatching.cosetTypeCharacteristic_mul_mul`: `ch'` is unchanged by translating its
  argument on both sides by elements of `K`.
* `TauCeti.PerfectMatching.jackHallInner_zonalCharacteristic`,
  `TauCeti.PerfectMatching.jackHallInner_zonalCharacteristic_map_conj`: the isometry, for the
  bilinear pairing and for the pairing twisted by a star ring structure, such as the Hermitian
  pairing over `ℂ`.
* `TauCeti.PerfectMatching.zonalSymmetricFunction_eq_sum`: the power-sum expansion of `Z_ρ`.
* `TauCeti.PerfectMatching.jackHallInner_zonalSymmetricFunction`: the orthogonality relations.
* `TauCeti.PerfectMatching.jackHallInner_zonalSymmetricFunction_spechtModuleℂ_scale_two`: the
  zonal symmetric functions `Z_λ` of the Specht modules `S^{2 λ}` are orthogonal with
  `⟨Z_λ, Z_λ⟩_2 = c_λ(2) c'_λ(2)`.
* `TauCeti.PerfectMatching.isIntegral_stablePsumPartBasis_repr_zonalSymmetricFunction`,
  `TauCeti.PerfectMatching.zonalSymmetricFunction_mem_range_stableSymmetricMap`,
  `TauCeti.PerfectMatching.zonalSymmetricFunction_spechtModuleℂ_mem_range`: integrality.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter VII.2,
  (2.7)–(2.16), pp. 403–406, and pp. 406–408 for the norm of `Z_λ` as a hook product.
-/

public section

open Equiv Module Representation Subgroup
open scoped Nat

namespace TauCeti.PerfectMatching

open SymmetricFunction

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (D : PerfectMatching α)
  (hα : Fintype.card α = 2 * n)

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- **The unnormalized characteristic of a perfect matching** `D` of `2 n` points: the linear map
`ch'(f) = ∑_g f(g) p_(type g)` from the functions on the permutations to the symmetric functions of
degree `n`, where `type g` is the coset type of `g` relative to `D`. -/
noncomputable def cosetTypeCharacteristic : (Perm α → R) →ₗ[R] stableSymmetricSubmodule R n :=
  Fintype.linearCombination R fun g ↦ stablePsumPart R (D.cosetType hα g)

variable {R}

/-- The defining formula `ch'(f) = ∑_g f(g) p_(type g)`. -/
theorem cosetTypeCharacteristic_apply (f : Perm α → R) :
    D.cosetTypeCharacteristic hα R f = ∑ g, f g • stablePsumPart R (D.cosetType hα g) :=
  Fintype.linearCombination_apply ..

/-- The characteristic `ch'` sends a function supported at `g` to a multiple of `p_(type g)`. -/
@[simp]
theorem cosetTypeCharacteristic_single (g : Perm α) (r : R) :
    D.cosetTypeCharacteristic hα R (Pi.single g r) = r • stablePsumPart R (D.cosetType hα g) :=
  Fintype.linearCombination_apply_single ..

/-- Translating a function on both sides by elements of the centralizer `K` of `D` does not change
its characteristic `ch'`, since the coset type is `K`-bi-invariant. -/
theorem cosetTypeCharacteristic_mul_mul (F : Perm α → R) {l l' : Perm α}
    (hl : l ∈ centralizer {D.val}) (hl' : l' ∈ centralizer {D.val}) :
    D.cosetTypeCharacteristic hα R (fun x ↦ F (l * x * l')) =
      D.cosetTypeCharacteristic hα R F := by
  rw [cosetTypeCharacteristic_apply, cosetTypeCharacteristic_apply]
  exact Fintype.sum_equiv ((Equiv.mulRight l').trans (Equiv.mulLeft l)) _ _ fun x ↦ by
    simp [mul_assoc,
      ← Subgroup.biInvariant_iff.1 (D.biInvariant_cosetType hα) ⟨l, hl⟩ ⟨l', hl'⟩ x]

/-- The characteristic `ch'` of a function of the coset type, collected by coset types. -/
theorem cosetTypeCharacteristic_comp_cosetType (F : n.Partition → R) :
    D.cosetTypeCharacteristic hα R (F ∘ D.cosetType hα) =
      ∑ μ, ((Nat.card {g : Perm α // D.cosetType hα g = μ} : R) * F μ) • stablePsumPart R μ := by
  simp only [cosetTypeCharacteristic_apply, Function.comp_apply, mul_smul, Nat.cast_smul_eq_nsmul,
    ← Function.occCount_def]
  exact (Function.sum_occCount_nsmul (D.cosetType hα) (fun _ ↦ Finset.mem_univ _)
    fun μ ↦ F μ • stablePsumPart R μ).symm

/-- **The characteristic of a double coset**: the characteristic `ch'` sends the indicator function
of `K g K` to `|K g K| p_(type g)`. -/
theorem cosetTypeCharacteristic_indicator_doubleCoset (g : Perm α) :
    D.cosetTypeCharacteristic hα R (Set.indicator
        (DoubleCoset.doubleCoset g (centralizer {D.val} : Set (Perm α)) (centralizer {D.val})) 1) =
      (Nat.card (DoubleCoset.doubleCoset g (centralizer {D.val} : Set (Perm α))
        (centralizer {D.val})) : R) • stablePsumPart R (D.cosetType hα g) := by
  classical
  have h : Set.indicator (DoubleCoset.doubleCoset g (centralizer {D.val} : Set (Perm α))
      (centralizer {D.val})) (1 : Perm α → R) =
        Pi.single (D.cosetType hα g) 1 ∘ D.cosetType hα := by
    funext x
    simp [Set.indicator_apply, D.mem_doubleCoset_centralizer_iff hα, Pi.single_apply]
  rw [h, cosetTypeCharacteristic_comp_cosetType, Finset.sum_eq_single (D.cosetType hα g)
    (fun μ _ hμ ↦ by simp [hμ]) (by simp), Pi.single_eq_same, mul_one,
    D.card_subtype_cosetType_eq_card_doubleCoset hα]

/-- The characteristic `ch'` commutes with changing the coefficients. -/
@[simp]
theorem stableSymmetricMap_cosetTypeCharacteristic {S : Type*} [CommSemiring S] (e : R →+* S)
    (f : Perm α → R) :
    stableSymmetricMap e n (D.cosetTypeCharacteristic hα R f) =
      D.cosetTypeCharacteristic hα S (e ∘ f) := by
  simp [cosetTypeCharacteristic_apply, map_smulₛₗ]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- **The characteristic `ch'` is an isometry up to a factor `|K| ^ 2`** on the bi-`K`-invariant
functions, from the counting pairing `∑_g f(g) h(g)` to the scalar product of the Jack functions for
`α = 2`. -/
theorem jackHallInner_cosetTypeCharacteristic [Algebra ℚ R] {f h : Perm α → R}
    (hf : (centralizer {D.val}).BiInvariant f) (hh : (centralizer {D.val}).BiInvariant h) :
    jackHallInner R 2 (DirectSum.of _ n (D.cosetTypeCharacteristic hα R f))
        (DirectSum.of _ n (D.cosetTypeCharacteristic hα R h)) =
      (2 ^ n * n ! : R) ^ 2 * ∑ g, f g * h g := by
  classical
  obtain ⟨F, rfl⟩ := (Function.factorsThrough_iff _).1
    ((D.biInvariant_iff_factorsThrough_cosetType hα).1 hf)
  obtain ⟨H, rfl⟩ := (Function.factorsThrough_iff _).1
    ((D.biInvariant_iff_factorsThrough_cosetType hα).1 hh)
  have hsum := (Function.sum_occCount_nsmul (D.cosetType hα) (T := Finset.univ)
    (fun _ ↦ Finset.mem_univ _) fun μ ↦ F μ * H μ).symm
  simp only [Function.occCount_def] at hsum
  simp only [Function.comp_apply, hsum, cosetTypeCharacteristic_comp_cosetType,
    ← DirectSum.lof_eq_of R, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  simp only [DirectSum.lof_eq_of, jackHallInner_of_stablePsumPart_of_stablePsumPart, smul_eq_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.mul_sum, nsmul_eq_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hc := congrArg (Nat.cast (R := R)) (D.card_subtype_cosetType_eq_mul_two_pow_mul_zPart hα μ)
  push_cast at hc
  rw [← hc]
  ring

/-- **The power-sum coordinates of `ch'(f)`**: for a bi-invariant `f`, the coefficient of `p_μ` in
`ch'(f)` is the number of permutations of coset type `μ` times the value of `f` on them. -/
theorem stablePsumPartBasis_repr_cosetTypeCharacteristic [Algebra ℚ R] {f : Perm α → R}
    (hf : (centralizer {D.val}).BiInvariant f) (g : Perm α) :
    (stablePsumPartBasis R n).repr (D.cosetTypeCharacteristic hα R f) (D.cosetType hα g) =
      Nat.card {h : Perm α // D.cosetType hα h = D.cosetType hα g} * f g := by
  obtain ⟨F, rfl⟩ := (Function.factorsThrough_iff _).1
    ((D.biInvariant_iff_factorsThrough_cosetType hα).1 hf)
  simp [cosetTypeCharacteristic_comp_cosetType, Finsupp.single_apply]

end CommRing

section Field

variable (k : Type*) [Field k] [CharZero k]

private theorem bijective_inv_smul_cosetTypeCharacteristic : Function.Bijective
    fun f : (centralizer {D.val}).HeckeFunctionAlgebra k ↦
      (2 ^ n * n ! : k)⁻¹ • D.cosetTypeCharacteristic hα k f := by
  have hc (g : Perm α) :
      (Nat.card {h : Perm α // D.cosetType hα h = D.cosetType hα g} : k) ≠ 0 := by
    have : Nonempty {h : Perm α // D.cosetType hα h = D.cosetType hα g} := ⟨⟨g, rfl⟩⟩
    exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine ⟨fun f h hfh ↦ HeckeFunctionAlgebra.ext fun g ↦ ?_, fun x ↦ ?_⟩
  · have := congrArg (fun y ↦ (stablePsumPartBasis k n).repr y (D.cosetType hα g))
      (smul_right_injective _ (inv_ne_zero (Nat.cast_two_pow_mul_factorial_ne_zero n)) hfh)
    simp only [D.stablePsumPartBasis_repr_cosetTypeCharacteristic hα
      (IsHeckeFunction.biInvariant (HeckeFunctionAlgebra.isHeckeFunction _))] at this
    exact mul_left_cancel₀ (hc g) this
  · let F (μ : n.Partition) : k := (Nat.card {g : Perm α // D.cosetType hα g = μ} : k)⁻¹ *
      ((2 ^ n * n ! : k) * (stablePsumPartBasis k n).repr x μ)
    refine ⟨⟨F ∘ D.cosetType hα, BiInvariant.isHeckeFunction
      ((D.biInvariant_iff_factorsThrough_cosetType hα).2 fun g h hgh ↦ congrArg F hgh)⟩, ?_⟩
    dsimp only
    rw [HeckeFunctionAlgebra.coe_mk, cosetTypeCharacteristic_comp_cosetType, Finset.smul_sum]
    conv_rhs => rw [← (stablePsumPartBasis k n).sum_repr x]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    obtain ⟨g, rfl⟩ := D.cosetType_surjective hα μ
    rw [mul_inv_cancel_left₀ (hc g), mul_smul,
      inv_smul_smul₀ (Nat.cast_two_pow_mul_factorial_ne_zero n), stablePsumPartBasis_apply]

/-- **The zonal characteristic**: the linear equivalence `|K|⁻¹ ch'` from the functions that are
bi-invariant under the centralizer `K` of a perfect matching of `2 n` points to the symmetric
functions of degree `n`. The bi-invariant functions are the elements of the Hecke algebra of `K`,
of which only the linear structure is used. -/
noncomputable def zonalCharacteristic :
    (centralizer {D.val}).HeckeFunctionAlgebra k ≃ₗ[k] stableSymmetricSubmodule k n :=
  LinearEquiv.ofBijective
    ((2 ^ n * n ! : k)⁻¹ • (D.cosetTypeCharacteristic hα k ∘ₗ
      FunLike.coeLinearMap k ((centralizer {D.val}).HeckeFunctionAlgebra k)))
    (D.bijective_inv_smul_cosetTypeCharacteristic hα k)

variable {k}

/-- The zonal characteristic is `|K|⁻¹ ch'`, with `|K| = 2 ^ n * n !`. -/
theorem zonalCharacteristic_apply (f : (centralizer {D.val}).HeckeFunctionAlgebra k) :
    D.zonalCharacteristic hα k f = (2 ^ n * n ! : k)⁻¹ • D.cosetTypeCharacteristic hα k f :=
  (rfl)

/-- **The zonal characteristic is an isometry** from the counting pairing `∑_g f(g) h(g)` to the
scalar product `⟨p_μ, p_ν⟩_2 = δ_(μν) 2 ^ ℓ(μ) z_μ`. -/
theorem jackHallInner_zonalCharacteristic (f h : (centralizer {D.val}).HeckeFunctionAlgebra k) :
    jackHallInner k 2 (DirectSum.of _ n (D.zonalCharacteristic hα k f))
      (DirectSum.of _ n (D.zonalCharacteristic hα k h)) = ∑ g, f g * h g := by
  simp only [zonalCharacteristic_apply, ← DirectSum.lof_eq_of k, map_smul, LinearMap.smul_apply]
  rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, D.jackHallInner_cosetTypeCharacteristic hα
    f.isHeckeFunction.biInvariant h.isHeckeFunction.biInvariant]
  simp only [smul_eq_mul]
  field_simp [Nat.cast_two_pow_mul_factorial_ne_zero]

/-- **The power-sum coordinates of the zonal characteristic**: the coefficient of `p_(type g)` is
`|K g K / K| f(g)`, where `|K g K / K|` is the size of the `K`-orbit of the coset `g K`. -/
@[simp]
theorem stablePsumPartBasis_repr_zonalCharacteristic
    (f : (centralizer {D.val}).HeckeFunctionAlgebra k) (g : Perm α) :
    (stablePsumPartBasis k n).repr (D.zonalCharacteristic hα k f) (D.cosetType hα g) =
      Nat.card (MulAction.orbit (centralizer {D.val}) (g : Perm α ⧸ centralizer {D.val})) *
        f g := by
  rw [zonalCharacteristic_apply, map_smul, smul_apply,
    D.stablePsumPartBasis_repr_cosetTypeCharacteristic hα f.isHeckeFunction.biInvariant,
    D.card_subtype_cosetType_eq_card_doubleCoset hα, ← preimage_orbit_eq_doubleCoset,
    QuotientGroup.card_preimage_mk, D.card_centralizer hα, smul_eq_mul]
  push_cast
  rw [mul_assoc, inv_mul_cancel_left₀ (Nat.cast_two_pow_mul_factorial_ne_zero n)]

/-- **The power-sum expansion of the zonal characteristic**, for any choice of permutations `g μ` of
coset type `μ`: the coefficient of `p_μ` is `2 ^ n * n ! / (2 ^ ℓ(μ) * z_μ)` times `f (g μ)`. -/
theorem zonalCharacteristic_eq_sum (f : (centralizer {D.val}).HeckeFunctionAlgebra k)
    {g : n.Partition → Perm α} (hg : ∀ μ, D.cosetType hα (g μ) = μ) :
    D.zonalCharacteristic hα k f =
      ∑ μ : n.Partition, ((2 ^ n * n ! : k) / (2 ^ Multiset.card μ.parts * zPart μ) * f (g μ)) •
        stablePsumPart k μ := by
  rw [← (stablePsumPartBasis k n).sum_repr (D.zonalCharacteristic hα k f)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have h := D.stablePsumPartBasis_repr_zonalCharacteristic hα f (g μ)
  have hc := congrArg (Nat.cast (R := k)) (D.card_orbit_centralizer_mul_two_pow_mul_zPart hα (g μ))
  push_cast at hc
  rw [hg] at h hc
  have hz : (2 ^ Multiset.card μ.parts * zPart μ : k) ≠ 0 := by simp [(zPart_pos _).ne']
  rw [h, stablePsumPartBasis_apply, eq_div_of_mul_eq hz hc]

/-- **The zonal characteristic is an isometry for the conjugate pairings**: over a field with a star
ring structure, conjugating the coefficients of the second symmetric function turns the scalar
product for `α = 2` into `∑_g f(g) conj(h(g))`. Over `ℂ` this is the isometry for the Hermitian
pairings. -/
theorem jackHallInner_zonalCharacteristic_map_conj [StarRing k]
    (f h : (centralizer {D.val}).HeckeFunctionAlgebra k) :
    jackHallInner k 2 (DirectSum.of _ n (D.zonalCharacteristic hα k f))
      (SymmetricFunction.map (starRingEnd k) (DirectSum.of _ n (D.zonalCharacteristic hα k h))) =
      ∑ g, f g * starRingEnd k (h g) := by
  let h' : (centralizer {D.val}).HeckeFunctionAlgebra k :=
    ⟨starRingEnd k ∘ h, BiInvariant.isHeckeFunction <| biInvariant_iff.2 fun a b x ↦
      congrArg (starRingEnd k) (biInvariant_iff.1 h.isHeckeFunction.biInvariant a b x)⟩
  have hcoe : ⇑h' = starRingEnd k ∘ h := HeckeFunctionAlgebra.coe_mk _ _
  have hh' : stableSymmetricMap (starRingEnd k) n (D.zonalCharacteristic hα k h) =
      D.zonalCharacteristic hα k h' := by
    rw [zonalCharacteristic_apply, map_smulₛₗ, stableSymmetricMap_cosetTypeCharacteristic,
      zonalCharacteristic_apply, hcoe]
    simp only [map_inv₀, map_mul, map_pow, map_ofNat, map_natCast]
  rw [map_of, hh', jackHallInner_zonalCharacteristic]
  simp [hcoe]

end Field

section Representation

universe u

variable {k : Type u} [Field k] [CharZero k] [Fintype (centralizer {D.val})]

section General

variable {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k (Perm α) V)

/-- **The zonal symmetric function of a representation** `ρ` of the permutations of `2 n` points
relative to a perfect matching: the zonal characteristic of the spherical function of `ρ` for the
centralizer of the matching. For the Specht module of the shape `2 λ` it is the zonal symmetric
function `Z_λ`. -/
noncomputable def zonalSymmetricFunction : stableSymmetricSubmodule k n :=
  D.zonalCharacteristic hα k
    ⟨ρ.sphericalFunction (centralizer {D.val}),
      (ρ.biInvariant_sphericalFunction _).isHeckeFunction⟩

/-- The defining equation of the zonal symmetric function of `ρ`: it is the zonal characteristic of
the spherical function of `ρ`, as an element of the Hecke algebra of the centralizer of the
matching. -/
theorem zonalSymmetricFunction_def :
    D.zonalSymmetricFunction hα ρ = D.zonalCharacteristic hα k
      ⟨ρ.sphericalFunction (centralizer {D.val}),
        (ρ.biInvariant_sphericalFunction _).isHeckeFunction⟩ :=
  (rfl)

/-- The zonal symmetric function of `ρ` is `|K|⁻¹ ch'(ω)`, for `ω` the spherical function of
`ρ`. -/
theorem zonalSymmetricFunction_eq_smul_cosetTypeCharacteristic :
    D.zonalSymmetricFunction hα ρ = (2 ^ n * n ! : k)⁻¹ •
      D.cosetTypeCharacteristic hα k (ρ.sphericalFunction (centralizer {D.val})) :=
  D.zonalCharacteristic_apply hα _

/-- **The power-sum coordinates of a zonal symmetric function**: the coefficient of `p_(type g)` is
`|K g K / K| ω(g)`, for `ω` the spherical function of `ρ`. -/
@[simp]
theorem stablePsumPartBasis_repr_zonalSymmetricFunction (g : Perm α) :
    (stablePsumPartBasis k n).repr (D.zonalSymmetricFunction hα ρ) (D.cosetType hα g) =
      Nat.card (MulAction.orbit (centralizer {D.val}) (g : Perm α ⧸ centralizer {D.val})) *
        ρ.sphericalFunction (centralizer {D.val}) g :=
  D.stablePsumPartBasis_repr_zonalCharacteristic hα _ g

/-- **The power-sum expansion of a zonal symmetric function**, for any choice of permutations `g μ`
of coset type `μ`: the coefficient of `p_μ` is `2 ^ n * n ! / (2 ^ ℓ(μ) * z_μ)` times `ω (g μ)`, for
`ω` the spherical function of `ρ`. -/
theorem zonalSymmetricFunction_eq_sum {g : n.Partition → Perm α}
    (hg : ∀ μ, D.cosetType hα (g μ) = μ) :
    D.zonalSymmetricFunction hα ρ =
      ∑ μ : n.Partition, ((2 ^ n * n ! : k) / (2 ^ Multiset.card μ.parts * zPart μ) *
        ρ.sphericalFunction (centralizer {D.val}) (g μ)) • stablePsumPart k μ :=
  D.zonalCharacteristic_eq_sum hα _ hg

/-- The coefficient of `p_1 ^ n` in the zonal symmetric function of `ρ` is the dimension of the
space of vectors fixed by the centralizer of the matching. -/
@[simp]
theorem stablePsumPartBasis_repr_zonalSymmetricFunction_ones [FiniteDimensional k V] :
    (stablePsumPartBasis k n).repr (D.zonalSymmetricFunction hα ρ) (Nat.Partition.ones n) =
      finrank k (invariants (ρ.comp (centralizer {D.val}).subtype)) := by
  let : Invertible (Fintype.card (centralizer {D.val}) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  rw [← D.cosetType_one hα, stablePsumPartBasis_repr_zonalSymmetricFunction, sphericalFunction_one,
    Subgroup.card_orbit_quotientGroup_mk]
  simp

/-- **The zonal symmetric function of the trivial representation** is
`∑_μ (2 ^ n * n ! / (2 ^ ℓ(μ) * z_μ)) p_μ`. For `n = 2` it is `p_1 ^ 2 + 2 p_2`. -/
theorem zonalSymmetricFunction_trivial :
    D.zonalSymmetricFunction hα (Representation.trivial k (Perm α) k) =
      ∑ μ : n.Partition, ((2 ^ n * n ! : k) / (2 ^ Multiset.card μ.parts * zPart μ)) •
        stablePsumPart k μ := by
  choose g hg using D.cosetType_surjective hα
  rw [D.zonalSymmetricFunction_eq_sum hα _ hg]
  simp [sphericalFunction_apply]

/-- **The power-sum coordinates of the zonal symmetric function of a representation are integers**,
if the space of vectors fixed by the centralizer of the matching has dimension at most one. -/
theorem stablePsumPartBasis_repr_zonalSymmetricFunction_mem_range_intCast
    (h : finrank k (invariants (ρ.comp (centralizer {D.val}).subtype)) ≤ 1) (μ : n.Partition) :
    (stablePsumPartBasis k n).repr (D.zonalSymmetricFunction hα ρ) μ ∈
      Set.range ((↑) : ℤ → k) := by
  obtain ⟨g, rfl⟩ := D.cosetType_surjective hα μ
  rw [stablePsumPartBasis_repr_zonalSymmetricFunction]
  refine ρ.natCard_orbit_mul_sphericalFunction_mem_range_intCast _ (Set.finite_range _)
    (fun x ↦ ?_) h g
  obtain ⟨z, hz⟩ := Equiv.Perm.isRationalGroup.character_mem_range_intCast ρ x
  exact ⟨z, by rw [Rat.cast_intCast, hz]⟩

/-- **The zonal symmetric function of a representation has integer coefficients**, if the space of
vectors fixed by the centralizer of the matching has dimension at most one: it is the image of a
symmetric function over `ℤ`. -/
theorem zonalSymmetricFunction_mem_range_stableSymmetricMap
    (h : finrank k (invariants (ρ.comp (centralizer {D.val}).subtype)) ≤ 1) :
    D.zonalSymmetricFunction hα ρ ∈ Set.range (stableSymmetricMap (Int.castRingHom k) n) := by
  choose c hc using
    D.stablePsumPartBasis_repr_zonalSymmetricFunction_mem_range_intCast hα ρ h
  refine ⟨∑ ν, c ν • stablePsumPart ℤ ν, ?_⟩
  conv_rhs => rw [← (stablePsumPartBasis k n).sum_repr (D.zonalSymmetricFunction _ _)]
  simp [← hc, map_smulₛₗ]

end General

section Irreducible

variable [IsAlgClosed k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (ρ : Representation k (Perm α) V) (σ : Representation k (Perm α) W) [ρ.IsIrreducible]

open scoped Classical in
/-- **Orthogonality of the zonal symmetric functions.** For irreducible representations `ρ` and `σ`
of the permutations of `2 n` points,

`⟨Z_ρ, Z_σ⟩_2 = δ_(ρσ) (2 n)! dim(ρ^K) / dim ρ`,

where `K` is the centralizer of the matching. If `ρ` has a `K`-fixed line, the nonzero value is
`(2 n)! / dim ρ`. -/
theorem jackHallInner_zonalSymmetricFunction [σ.IsIrreducible] :
    jackHallInner k 2 (DirectSum.of _ n (D.zonalSymmetricFunction hα ρ))
        (DirectSum.of _ n (D.zonalSymmetricFunction hα σ)) =
      if Nonempty (ρ.Equiv σ) then
        ((2 * n)! : k) * finrank k (invariants (ρ.comp (centralizer {D.val}).subtype)) /
          finrank k V
      else 0 := by
  have hG : (Fintype.card (Perm α) : k) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h := ρ.sphericalFunction_orthogonal σ (centralizer {D.val}) hG
  simp only [D.apply_inv_of_biInvariant_centralizer (σ.biInvariant_sphericalFunction _),
    inv_mul_eq_iff_eq_mul₀ hG] at h
  rw [zonalSymmetricFunction_def, zonalSymmetricFunction_def, jackHallInner_zonalCharacteristic]
  simp only [HeckeFunctionAlgebra.coe_mk]
  rw [h, Fintype.card_perm, hα, mul_ite, mul_zero, mul_div_assoc]

end Irreducible

/-- **The power-sum coordinates of the zonal symmetric function of an irreducible representation are
algebraic integers.** The coordinate at the coset type of `g` is the spherical scalar
`|K g K / K| ω(g)`, for `K` the centralizer of the matching. It is the eigenvalue of the double
coset operator `[K g K]` on the `K`-fixed vectors if they form a line, and it vanishes if there are
no nonzero ones. -/
theorem isIntegral_stablePsumPartBasis_repr_zonalSymmetricFunction [IsAlgClosed k] {V : Type u}
    [AddCommGroup V] [Module k V] (ρ : Representation k (Perm α) V) [ρ.IsIrreducible]
    (μ : n.Partition) :
    IsIntegral ℤ ((stablePsumPartBasis k n).repr (D.zonalSymmetricFunction hα ρ) μ) := by
  obtain ⟨g, rfl⟩ := D.cosetType_surjective hα μ
  rw [stablePsumPartBasis_repr_zonalSymmetricFunction]
  exact ρ.isIntegral_natCard_orbit_mul_sphericalFunction _ (Set.finite_range _)
    (D.isGelfandPair_centralizer.finrank_invariants_le_one
      (Nat.cast_ne_zero.2 Fintype.card_ne_zero) ρ) g

end Representation

section Specht

variable (D : PerfectMatching (Fin (2 * n))) [Fintype (centralizer {D.val})]

/-- **The power-sum coordinates of the zonal symmetric function of a complex Specht module are
integers.** -/
theorem stablePsumPartBasis_repr_zonalSymmetricFunction_spechtModuleℂ_mem_range
    (μ : (2 * n).Partition) (ν : n.Partition) :
    (stablePsumPartBasis ℂ n).repr
        (D.zonalSymmetricFunction (Fintype.card_fin _) (spechtModuleℂ μ).ρ) ν ∈
      Set.range ((↑) : ℤ → ℂ) := by
  have := FDRep.isIrreducible_of_simple (spechtModuleℂ μ)
  exact D.stablePsumPartBasis_repr_zonalSymmetricFunction_mem_range_intCast _ _
    (D.isGelfandPair_centralizer.finrank_invariants_le_one
      (Nat.cast_ne_zero.2 Fintype.card_ne_zero) _) ν

/-- **The zonal symmetric function of a complex Specht module has integer coefficients**: it is the
image of a symmetric function over `ℤ`. -/
theorem zonalSymmetricFunction_spechtModuleℂ_mem_range (μ : (2 * n).Partition) :
    D.zonalSymmetricFunction (Fintype.card_fin _) (spechtModuleℂ μ).ρ ∈
      Set.range (stableSymmetricMap (Int.castRingHom ℂ) n) := by
  have := FDRep.isIrreducible_of_simple (spechtModuleℂ μ)
  exact D.zonalSymmetricFunction_mem_range_stableSymmetricMap _ _
    (D.isGelfandPair_centralizer.finrank_invariants_le_one
      (Nat.cast_ne_zero.2 Fintype.card_ne_zero) _)

/-- **Orthogonality of the zonal symmetric functions of the complex Specht modules**:
`⟨Z_μ, Z_ν⟩_2 = δ_(μν) (2 n)! dim((S^μ)^K) / dim S^μ` for partitions `μ` and `ν` of `2 n`, where `K`
is the centralizer of the matching. -/
theorem jackHallInner_zonalSymmetricFunction_spechtModuleℂ (μ ν : (2 * n).Partition) :
    jackHallInner ℂ 2
        (DirectSum.of _ n (D.zonalSymmetricFunction (Fintype.card_fin _) (spechtModuleℂ μ).ρ))
        (DirectSum.of _ n (D.zonalSymmetricFunction (Fintype.card_fin _) (spechtModuleℂ ν).ρ)) =
      if μ = ν then
        ((2 * n)! : ℂ) *
          finrank ℂ (invariants ((spechtModuleℂ μ).ρ.comp (centralizer {D.val}).subtype)) /
            finrank ℂ (spechtModuleℂ μ)
      else 0 := by
  have := FDRep.isIrreducible_of_simple (spechtModuleℂ μ)
  have := FDRep.isIrreducible_of_simple (spechtModuleℂ ν)
  rw [jackHallInner_zonalSymmetricFunction]
  simp only [← nonempty_fdRepIso_iff, spechtModuleℂ_iso_iff]

open YoungDiagram in
/-- **The norms of the zonal symmetric functions are hook products.** For partitions `λ` and `ρ` of
`n`, the zonal symmetric functions of the complex Specht modules of the doubled shapes `2λ` and `2ρ`
satisfy

`⟨Z_λ, Z_ρ⟩_2 = δ_(λρ) c_λ(2) c'_λ(2) = δ_(λρ) ∏_{s ∈ λ} (2 a(s) + l(s) + 1) (2 a(s) + l(s) + 2)`,

the product of Stanley's lower and upper hook lengths of `λ` at the parameter `α = 2`, which is the
product `h(2λ)` of the hook lengths of `2λ`. -/
theorem jackHallInner_zonalSymmetricFunction_spechtModuleℂ_scale_two (l l' : n.Partition) :
    jackHallInner ℂ 2
        (DirectSum.of _ n
          (D.zonalSymmetricFunction (Fintype.card_fin _) (spechtModuleℂ (l.scale 2)).ρ))
        (DirectSum.of _ n
          (D.zonalSymmetricFunction (Fintype.card_fin _) (spechtModuleℂ (l'.scale 2)).ρ)) =
      if l = l' then
        (ofPartition l).jackLowerHookProduct (2 : ℂ) * (ofPartition l).jackUpperHookProduct 2
      else 0 := by
  have heven : ∀ r ∈ (l.scale 2).parts, Even r := by
    simp
  rw [jackHallInner_zonalSymmetricFunction_spechtModuleℂ, D.finrank_invariants_spechtModuleℂ,
    ite_eq_left heven]
  simp only [(Nat.Partition.scale_injective two_ne_zero).eq_iff]
  refine if_congr Iff.rfl ?_ rfl
  -- By the hook-length formula, `(2 n)! / dim S^{2λ}` is the product of the hook lengths of `2λ`.
  rw [finrank_spechtModuleℂ, cast_finrank_spechtModule_eq_factorial_div_prod_hookLength,
    Nat.cast_one, mul_one, div_div_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))]
  -- Cast the identity `h(2λ) = c_λ(2) c'_λ(2)` between natural numbers to `ℂ`.
  simpa only [map_prod, map_mul, map_jackLowerHookProduct, map_jackUpperHookProduct, map_ofNat,
    Nat.coe_castRingHom] using
    congr(Nat.castRingHom ℂ $(prod_hookLength_ofPartition_scale_two l))

end Specht

end TauCeti.PerfectMatching
