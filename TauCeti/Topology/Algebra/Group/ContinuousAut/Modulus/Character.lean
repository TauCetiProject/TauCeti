/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.Rat.Cast.Lemmas
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Basic
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import TauCeti.Data.Nat.Cast.Field

/-!
# The modulus character with values in a ring of coefficients, and its square root

Let `N` be a locally profinite subgroup of a topological group `G`, and let `P` be a subgroup of the
normalizer of `N`. The conjugation modulus `mod_N(p)` of `Subgroup.conjModulus` is a positive
rational number. Suppose that it is a power of `q` for every `p ∈ P`, where `q > 1` is an integer.
This holds if `P = M ⋉ N` is a parabolic subgroup of a reductive group over a nonarchimedean local
field with residue field of order `q`. Then, for a unit `u` of a monoid `A`,

`p ↦ u ^ k` if `mod_N(p) = q ^ k`

is a character `P →* Aˣ`, written `Subgroup.modulusChar` here. There are two cases of interest.

* If `u = q`, for a ring `A` in which `q` is invertible, it is the modulus character `δ_P` with
  coefficients in `A`.
* If `u` is a chosen square root of `q` in `A`, it is the square root `δ_P^{1/2}`. The choice is one
  of coefficients and not of the group.

## Main definitions

* `Subgroup.modulusExponent`: the homomorphism `p ↦ k` if `mod_N(p) = q ^ k`.
* `Subgroup.modulusChar`: the character `p ↦ u ^ k`.

## Main results

* `Subgroup.modulusChar_pow`, `Subgroup.sq_modulusChar_of_sq_eq`: the character for `u ^ n` is the
  `n`-th power of the character for `u`. So the character for a square root of `q` is a square root
  of `δ_P`.
* `Subgroup.val_modulusChar_eq_conjModulus`: over a division semiring, the character for `u = q`
  is the conjugation modulus.
* `Subgroup.val_modulusChar_eq_map_conjModulus`: over a semiring `K` with a homomorphism
  `φ : ℚ≥0 →+* K`, the character for `u = q` is the image of the conjugation modulus under `φ`.
* `Subgroup.modulusChar_mul_natCast_eq_one`: in a semiring, the character for `u = q` takes the
  value `n⁻¹` where the conjugation modulus is the inverse of a natural number `n`.
* `Subgroup.modulusChar_inv`: the character for `u⁻¹` is the inverse of the character for `u`.
* `Subgroup.unitsMap_comp_modulusChar`: compatibility with changes of coefficients.
* `Subgroup.modulusChar_apply_eq_one_of_mem`: the character is trivial on the elements of `N` that
  lie in a compact open subgroup of `N`.
* `Subgroup.modulusChar_eq_one_of_compactSpace`: the character is trivial if `N` is compact.
* `Subgroup.isSmoothCharacter_modulusChar`: the character is smooth.
* `ContinuousMulEquiv.modulusChar_eq_modulusChar`: the character is invariant under isomorphisms of
  the ambient topological group.
* `Subgroup.modulusChar_apply_eq_one_of_isCompact`: the character is trivial on every compact
  subgroup of `P`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5 and Lemma 1.5.1.
-/

public section

open TauCeti

namespace Subgroup

section SeparatelyContinuousMul

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  {N P : Subgroup G} [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N]
  (hP : P ≤ normalizer (N : Set G)) {q : ℕ} (hq : 1 < q)
  (h : ∀ p : P, ∃ k : ℤ, N.conjModulus (inclusion hP p) = (q : ℚ≥0) ^ k)

variable (N) in
/-- The exponent `k` of the conjugation modulus `mod_N(p) = q ^ k`, as a homomorphism on a subgroup
`P` of the normalizer of `N` on which the modulus takes values in the powers of `q`. -/
noncomputable def modulusExponent : P →* Multiplicative ℤ :=
  .mk' (fun p ↦ .ofAdd (h p).choose) fun p p' ↦ by
    rw [← ofAdd_add]
    refine congrArg Multiplicative.ofAdd
      ((zpow_right_strictMono₀ (a := (q : ℚ≥0)) (Nat.one_lt_cast.2 hq)).injective ?_)
    have hq₀ : (q : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine (h (p * p')).choose_spec.symm.trans ?_
    rw [map_mul, map_mul, zpow_add₀ hq₀, ← (h p).choose_spec, ← (h p').choose_spec]

/-- The defining property of the exponent: `mod_N(p) = q ^ k`. -/
theorem conjModulus_eq_zpow_modulusExponent (p : P) :
    N.conjModulus (inclusion hP p) = (q : ℚ≥0) ^ (N.modulusExponent hP hq h p).toAdd :=
  (h p).choose_spec

/-- The exponent is `k` as soon as `mod_N(p) = q ^ k`. -/
theorem modulusExponent_eq_of_conjModulus_eq {p : P} {k : ℤ}
    (hk : N.conjModulus (inclusion hP p) = (q : ℚ≥0) ^ k) :
    N.modulusExponent hP hq h p = .ofAdd k :=
  Multiplicative.toAdd.injective <|
    (zpow_right_strictMono₀ (a := (q : ℚ≥0)) (Nat.one_lt_cast.2 hq)).injective <|
    (conjModulus_eq_zpow_modulusExponent hP hq h p).symm.trans hk

section Monoid

variable {A : Type*} [Monoid A]

variable (N) in
/-- **The modulus character with coefficients**, for a subgroup `P` of the normalizer of `N` on
which the conjugation modulus `mod_N` takes values in the powers of `q`: for a unit `u` of `A`, it
sends `p` to `u ^ k` if `mod_N(p) = q ^ k`. For `u = q` this is the modulus character `δ_P` with
values in `Aˣ`, and for `u = q^{1/2}` it is its square root `δ_P^{1/2}`. -/
noncomputable def modulusChar (u : Aˣ) : P →* Aˣ :=
  (zpowersHom Aˣ u).comp (N.modulusExponent hP hq h)

/-- The modulus character in terms of the exponent of the conjugation modulus. -/
theorem modulusChar_apply (u : Aˣ) (p : P) :
    N.modulusChar hP hq h u p = u ^ (N.modulusExponent hP hq h p).toAdd :=
  zpowersHom_apply (α := Aˣ) u _

/-- The character for `1` is trivial. -/
@[simp]
theorem modulusChar_one : N.modulusChar hP hq h (1 : Aˣ) = 1 :=
  MonoidHom.ext fun p ↦ by simp [modulusChar_apply]

/-- If `mod_N(p) = q ^ k`, the character for `u` sends `p` to `u ^ k`. -/
theorem modulusChar_apply_of_conjModulus_eq (u : Aˣ) {p : P} {k : ℤ}
    (hk : N.conjModulus (inclusion hP p) = (q : ℚ≥0) ^ k) : N.modulusChar hP hq h u p = u ^ k := by
  rw [modulusChar_apply, modulusExponent_eq_of_conjModulus_eq hP hq h hk, toAdd_ofAdd]

/-- The modulus character is trivial where the conjugation modulus is. -/
theorem modulusChar_apply_eq_one (u : Aˣ) {p : P} (hp : N.conjModulus (inclusion hP p) = 1) :
    N.modulusChar hP hq h u p = 1 := by
  rw [modulusChar_apply_of_conjModulus_eq hP hq h u (k := 0) (by rw [hp, zpow_zero]), zpow_zero]

/-- The modulus character is trivial if `N` is compact, for instance if `N` is trivial. -/
theorem modulusChar_eq_one_of_compactSpace [CompactSpace N] (u : Aˣ) :
    N.modulusChar hP hq h u = 1 :=
  MonoidHom.ext fun p ↦ modulusChar_apply_eq_one hP hq h u <| by
    rw [conjModulus_apply, ContinuousAut.modulus_apply_eq_one_of_compactSpace]

/-- The modulus character is trivial on every compact open subgroup of `N`. In particular it is
trivial on `N` if `N` is a union of compact open subgroups. -/
theorem modulusChar_apply_eq_one_of_mem (u : Aˣ) {p : P} {U : Subgroup G} (hUN : U ≤ N)
    (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G)) (hp : (p : G) ∈ U) :
    N.modulusChar hP hq h u p = 1 :=
  modulusChar_apply_eq_one hP hq h u <| conjModulus_apply_eq_one_of_mem _ hUN ho hc hp

/-- Changing coefficients along `f` replaces `u` by `f u`. -/
theorem unitsMap_comp_modulusChar {B : Type*} [Monoid B] (f : A →* B) (u : Aˣ) :
    (Units.map f).comp (N.modulusChar hP hq h u) = N.modulusChar hP hq h (Units.map f u) :=
  MonoidHom.ext fun p ↦ by simp [modulusChar_apply]

end Monoid

section CommMonoid

variable {A : Type*} [CommMonoid A]

/-- The modulus character as a homomorphism in the unit `u`. -/
private noncomputable def modulusCharHom : Aˣ →* P →* Aˣ :=
  (MonoidHom.compHom' (N.modulusExponent hP hq h)).comp (zpowersMulHom Aˣ).toMonoidHom

private theorem modulusCharHom_apply (u : Aˣ) :
    modulusCharHom hP hq h u = N.modulusChar hP hq h u :=
  MonoidHom.ext fun p ↦ by simp [modulusCharHom, modulusChar_apply, zpowersMulHom_apply]

/-- The modulus character is multiplicative in the unit `u`. -/
@[simp]
theorem modulusChar_mul (u v : Aˣ) :
    N.modulusChar hP hq h (u * v) = N.modulusChar hP hq h u * N.modulusChar hP hq h v := by
  simp only [← modulusCharHom_apply, map_mul]

/-- The character for `u⁻¹` is the inverse of the character for `u`. -/
@[simp]
theorem modulusChar_inv (u : Aˣ) : N.modulusChar hP hq h u⁻¹ = (N.modulusChar hP hq h u)⁻¹ := by
  simp only [← modulusCharHom_apply, map_inv]

/-- The character for `u ^ n` is the `n`-th power of the character for `u`. -/
@[simp]
theorem modulusChar_pow (u : Aˣ) (n : ℕ) :
    N.modulusChar hP hq h (u ^ n) = N.modulusChar hP hq h u ^ n := by
  simp only [← modulusCharHom_apply, map_pow]

/-- **The square root of the modulus character.** If `r` is a square root of `u`, the character for
`r` is a square root of the character for `u`. For `u = q` this is `(δ_P^{1/2})² = δ_P`. -/
theorem sq_modulusChar_of_sq_eq {r u : Aˣ} (hr : r ^ 2 = u) :
    N.modulusChar hP hq h r ^ 2 = N.modulusChar hP hq h u := by
  rw [← modulusChar_pow, hr]

end CommMonoid

/-- Over a division semiring, the modulus character for `u = q` is the conjugation modulus. -/
theorem val_modulusChar_eq_conjModulus {K : Type*} [DivisionSemiring K] {u : Kˣ}
    (hu : (u : K) = q) (p : P) :
    (N.modulusChar hP hq h u p : K) = (N.conjModulus (inclusion hP p) : K) := by
  have hq₀ : ((q : ℚ≥0).num : K) ≠ 0 := by simp [← hu]
  rw [modulusChar_apply, conjModulus_eq_zpow_modulusExponent hP hq h, Units.val_zpow_eq_zpow_val,
    hu, NNRat.cast_zpow_of_ne_zero _ _ hq₀, NNRat.cast_natCast]

/-- Over a semiring `K` with a homomorphism `φ` from the nonnegative rational numbers, the modulus
character for `u = q` is the image of the conjugation modulus under `φ`. -/
theorem val_modulusChar_eq_map_conjModulus {K : Type*} [Semiring K] (φ : ℚ≥0 →+* K) {u : Kˣ}
    (hu : (u : K) = q) (p : P) :
    (N.modulusChar hP hq h u p : K) = φ (N.conjModulus (inclusion hP p)) := by
  -- The character for `u` is the image under `φ` of the character with coefficients in `ℚ≥0`.
  let u₀ : ℚ≥0ˣ := .mk0 q (Nat.cast_ne_zero.2 (by omega))
  obtain rfl : Units.map φ u₀ = u := Units.ext <| by
    rw [hu, Units.coe_map, MonoidHom.coe_ofClass, Units.val_mk0, map_natCast]
  rw [← unitsMap_comp_modulusChar, MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_ofClass,
    val_modulusChar_eq_conjModulus hP hq h (Units.val_mk0 _), NNRat.cast_id]

/-- **The modulus character is invariant under isomorphisms.** Let `e : G ≃ₜ* G'` carry the
subgroup `N` onto `N'`, and let `P` and `P'` normalize `N` and `N'`. Then the modulus characters of
`P` and `P'` agree at elements that correspond under `e`. -/
theorem _root_.ContinuousMulEquiv.modulusChar_eq_modulusChar {G' : Type*} [Group G']
    [TopologicalSpace G'] [SeparatelyContinuousMul G'] {N' P' : Subgroup G'}
    [NonarchimedeanGroup N'] [WeaklyLocallyCompactSpace N'] (hP' : P' ≤ normalizer (N' : Set G'))
    (h' : ∀ p : P', ∃ k : ℤ, N'.conjModulus (inclusion hP' p) = (q : ℚ≥0) ^ k) (e : G ≃ₜ* G')
    (he : N.map ((e : G ≃* G') : G →* G') = N') {A : Type*} [Monoid A] (u : Aˣ) {p : P} {p' : P'}
    (hp : e p = p') : N'.modulusChar hP' hq h' u p' = N.modulusChar hP hq h u p := by
  obtain ⟨k, hk⟩ := h p
  rw [modulusChar_apply_of_conjModulus_eq hP hq h u hk]
  exact modulusChar_apply_of_conjModulus_eq hP' hq h' u <|
    (e.conjModulus_eq_conjModulus he (m := inclusion hP p) (m' := inclusion hP' p') hp).trans hk

variable (N) in
/-- If the conjugation modulus of `p` is the inverse of a natural number `n`, then so is the value
at `p` of the modulus character for `u = q`, in every semiring in which `q` is invertible. -/
theorem modulusChar_mul_natCast_eq_one {A : Type*} [Semiring A] {u : Aˣ} (hu : (u : A) = q) {p : P}
    {n : ℕ} (hn : N.conjModulus (inclusion hP p) * n = 1) :
    (N.modulusChar hP hq h u p : A) * n = 1 := by
  obtain ⟨k, hk⟩ := h p
  have hd : ((1 : ℕ) / n : ℚ≥0) = (q : ℚ≥0) ^ k := by
    rw [Nat.cast_one, one_div, ← hk]
    exact (eq_inv_of_mul_eq_one_left hn).symm
  rw [modulusChar_apply_of_conjModulus_eq hP hq h u hk, ← Nat.cast_eq_zpow_mul_of_div_eq_zpow hd hu,
    Nat.cast_one]

end SeparatelyContinuousMul

/-- **The modulus character is smooth**: its kernel is open. -/
theorem isSmoothCharacter_modulusChar {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N P : Subgroup G} [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N]
    (hP : P ≤ normalizer (N : Set G)) {q : ℕ} (hq : 1 < q)
    (h : ∀ p : P, ∃ k : ℤ, N.conjModulus (inclusion hP p) = (q : ℚ≥0) ^ k)
    {A : Type*} [Monoid A] (u : Aˣ) : IsSmoothCharacter (N.modulusChar hP hq h u) :=
  isSmoothCharacter_iff.2 <| isOpen_mono (H₁ := N.conjModulus.ker.comap (inclusion hP))
    (fun _ hp ↦ modulusChar_apply_eq_one hP hq h u hp)
    (N.isOpen_ker_conjModulus.preimage (continuous_inclusion hP))

/-- **The modulus character is trivial on every compact subgroup** of `P`. -/
theorem modulusChar_apply_eq_one_of_isCompact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N P : Subgroup G} [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N]
    (hP : P ≤ normalizer (N : Set G)) {q : ℕ} (hq : 1 < q)
    (h : ∀ p : P, ∃ k : ℤ, N.conjModulus (inclusion hP p) = (q : ℚ≥0) ^ k)
    {A : Type*} [Monoid A] (u : Aˣ) {K : Subgroup P} (hK : IsCompact (K : Set P)) {p : P}
    (hp : p ∈ K) : N.modulusChar hP hq h u p = 1 :=
  modulusChar_apply_eq_one hP hq h u <| N.conjModulus_apply_eq_one_of_isCompact
    (K := K.map (inclusion hP))
    (by rw [coe_map]; exact hK.image (continuous_inclusion hP)) (mem_map_of_mem _ hp)

end Subgroup
