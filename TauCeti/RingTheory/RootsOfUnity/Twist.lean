/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.GroupTheory.Torsion.Map
import TauCeti.RingTheory.RootsOfUnity.Torsion

/-!
# The integral twists of the group of roots of unity

Let a group `G` act by ring automorphisms on a domain `L`, and let `μ = CommGroup.torsion Lˣ` be the
group of all roots of unity of `L`. An automorphism of `L` raises the `n`-th roots of unity to a
fixed power, so the automorphisms of `μ` induced by `G` commute with one another. Hence, for every
integer `i`, letting `g` act on `μ` as `g ^ i` does is again an action of `G`. This is the `i`-th
twist `μ(i)`, `TauCeti.rootsOfUnityTwist G L i`. All twists have the same underlying group `μ`.

If `L` is a separable closure of a field `F` and `G = Gal(L/F)`, then `μ` is noncanonically the
prime-to-characteristic part of `ℚ/ℤ`, and `μ(i)` is the Galois module `ℚ/ℤ(i)`: on the roots of
unity of `ℓ`-power order, `g` acts as the `i`-th power of its `ℓ`-adic cyclotomic character
(`TauCeti.rootsOfUnityTwist_apply_eq_nsmul`). It is not a tensor power of `μ` over `ℤ`, as
`ℚ/ℤ ⊗ ℚ/ℤ = 0`.

## Main definitions

* `TauCeti.rootsOfUnityTwist`: the representation of `G` over `ℤ` on `Additive μ` in which `g` acts
  as `g ^ i`.

## Main results

* `IsOfFinOrder.exists_smul_eq_pow`: a group acts on the powers of a root of unity through a
  homomorphism to some `(ZMod n)ˣ`.
* `IsOfFinOrder.mul_zpow_smul`: `(g * h) ^ i` and `g ^ i * h ^ i` agree on roots of unity.
* `IsOfFinOrder.zpow_mul_index_smul_eq_self`: a root of unity fixed by the `i`-th powers of the
  elements of a subgroup `H` is fixed by the `i * [G : H]`-th powers of the elements of `G`.
* `TauCeti.rootsOfUnityTwist_comp`: twists restrict to twists along a homomorphism of groups acting
  compatibly.
* `TauCeti.rootsOfUnityTwist_apply_eq_nsmul`: the twist is the `i`-th power of the cyclotomic
  character.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter VI, Definition 1.7.
-/

public section

namespace TauCeti

variable {G L : Type*} [Group G] [CommRing L] [IsDomain L] [MulSemiringAction G L]

variable (G) in
/-- On the powers of a root of unity `ζ`, a group acting by ring automorphisms on a domain acts
through a homomorphism to the units of some `ZMod n`. -/
theorem _root_.IsOfFinOrder.exists_smul_eq_pow {ζ : L} (hζ : IsOfFinOrder ζ) :
    ∃ (n : ℕ) (χ : G →* (ZMod n)ˣ), ∀ g : G, g • ζ = ζ ^ (χ g).val.val := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hζ
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨_, (modularCyclotomicCharacter' L n).comp (MulSemiringAction.toRingAut G L), fun g ↦ ?_⟩
  simpa using modularCyclotomicCharacter'.spec' L n (MulSemiringAction.toRingAut G L g)
    (rootsOfUnity.mkOfPowEq ζ hpow).property

/-- **Powers of products on roots of unity.** If a group acts by ring automorphisms on a domain,
then `(g * h) ^ i` and `g ^ i * h ^ i` act in the same way on every root of unity. -/
theorem _root_.IsOfFinOrder.mul_zpow_smul {ζ : L} (hζ : IsOfFinOrder ζ) (g h : G) (i : ℤ) :
    (g * h) ^ i • ζ = g ^ i • h ^ i • ζ := by
  obtain ⟨n, χ, hχ⟩ := hζ.exists_smul_eq_pow G
  rw [smul_smul, hχ, hχ, map_zpow, map_mul, map_mul, map_zpow, map_zpow, mul_zpow]

/-- Let `H` be a subgroup of a group `G` acting by ring automorphisms on a domain. If a root of
unity is fixed by the `i`-th power of every element of `H`, it is fixed by the `i * [G : H]`-th
power of every element of `G`. -/
theorem _root_.IsOfFinOrder.zpow_mul_index_smul_eq_self {ζ : L} (hζ : IsOfFinOrder ζ)
    {H : Subgroup G} {i : ℤ} (h : ∀ g ∈ H, g ^ i • ζ = ζ) (g : G) : g ^ (i * H.index) • ζ = ζ := by
  obtain ⟨n, χ, hχ⟩ := hζ.exists_smul_eq_pow G
  -- The subgroup `H * ker χ` is normal, as `χ` has commutative target, and its index divides that
  -- of `H`.
  obtain ⟨a, ha, hag⟩ : g ^ H.index ∈ (H.map χ).comap χ := by
    obtain ⟨k, hk⟩ := Subgroup.index_dvd_of_le (H.le_comap_map χ)
    rw [hk, pow_mul]
    exact pow_mem (Subgroup.pow_index_mem _ g) k
  calc g ^ (i * H.index) • ζ = a ^ i • ζ := by
        rw [mul_comm, zpow_mul, zpow_natCast, hχ, hχ, map_zpow, ← hag, map_zpow]
    _ = ζ := h a ha

variable (G L) in
/-- **The `i`-th twist `μ(i)` of the group of roots of unity** of a domain `L` on which a group `G`
acts by ring automorphisms: the group of all roots of unity of `L`, written additively, on which
`g` acts as `g ^ i` does. When `L` is a separable closure of a field `F` and `G = Gal(L/F)`, this is
the Galois module `ℚ/ℤ(i)`, without its `p`-primary part if `F` has characteristic `p`. -/
def rootsOfUnityTwist (i : ℤ) : Representation ℤ G (Additive (CommGroup.torsion Lˣ)) where
  toFun g := (Units.map (MulSemiringAction.toRingHom G L (g ^ i) : L →* L)).torsionMap
    |>.toAdditive.toIntLinearMap
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    have hx := Units.isOfFinOrder_val.2 (CommGroup.isOfFinOrder_coe_torsion x.toMul)
    simpa using hx.mul_zpow_smul g h i

/-- In the `i`-th twist, `g` acts on a root of unity as `g ^ i` does. -/
@[simp]
theorem coe_rootsOfUnityTwist_apply (i : ℤ) (g : G) (x : Additive (CommGroup.torsion Lˣ)) :
    (((rootsOfUnityTwist G L i g x).toMul : Lˣ) : L) = g ^ i • ((x.toMul : Lˣ) : L) := by
  simp [rootsOfUnityTwist]

/-- A root of unity is fixed by `g` in the `i`-th twist exactly when it is fixed by `g ^ i`. -/
theorem rootsOfUnityTwist_apply_eq_self_iff {i : ℤ} {g : G} {x : Additive (CommGroup.torsion Lˣ)} :
    rootsOfUnityTwist G L i g x = x ↔ g ^ i • ((x.toMul : Lˣ) : L) = ((x.toMul : Lˣ) : L) := by
  rw [← coe_rootsOfUnityTwist_apply, Units.val_inj, Subtype.val_inj,
    Additive.toMul.injective.eq_iff]

/-- The twist of weight zero is the trivial representation. -/
instance isTrivial_rootsOfUnityTwist_zero : (rootsOfUnityTwist G L 0).IsTrivial where
  out g := LinearMap.ext fun x ↦ rootsOfUnityTwist_apply_eq_self_iff.2 (by simp)

/-- In the `(-i)`-th twist, `g` acts as `g⁻¹` does in the `i`-th twist. -/
theorem rootsOfUnityTwist_neg_apply (i : ℤ) (g : G) :
    rootsOfUnityTwist G L (-i) g = rootsOfUnityTwist G L i g⁻¹ := by
  ext x
  simp

/-- If `g` raises a root of unity `x` to the `a`-th power, then in the twist of weight `n : ℕ` it
raises `x` to the `a ^ n`-th power. -/
theorem rootsOfUnityTwist_natCast_apply_of_smul_eq_pow {g : G} {a : ℕ}
    {x : Additive (CommGroup.torsion Lˣ)}
    (h : g • ((x.toMul : Lˣ) : L) = ((x.toMul : Lˣ) : L) ^ a) (n : ℕ) :
    rootsOfUnityTwist G L n g x = a ^ n • x := by
  have hpow : g ^ n • ((x.toMul : Lˣ) : L) = ((x.toMul : Lˣ) : L) ^ a ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, ih, smul_pow', h, ← pow_mul, ← pow_succ']
  refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
  simpa using hpow

/-- **Twists restrict to twists.** If `φ : H →* G` is compatible with the actions of `H` and `G` on
`L`, the restriction along `φ` of the `i`-th twist for `G` is the `i`-th twist for `H`. -/
theorem rootsOfUnityTwist_comp {H : Type*} [Group H] [MulSemiringAction H L] (φ : H →* G)
    (hφ : ∀ (h : H) (x : L), φ h • x = h • x) (i : ℤ) :
    (rootsOfUnityTwist G L i).comp φ = rootsOfUnityTwist H L i := by
  have hpow (h : H) (x : L) : φ h ^ i • x = h ^ i • x := by rw [← map_zpow, hφ]
  ext h x
  simp [hpow]

/-- **The twist is the `i`-th power of the cyclotomic character.** If `L` contains all roots of
unity of `ℓ`-power order, then in the `i`-th twist `g` multiplies a root of unity killed by `ℓ ^ n`
by the residue modulo `ℓ ^ n` of the `i`-th power of its `ℓ`-adic cyclotomic character. -/
theorem rootsOfUnityTwist_apply_eq_nsmul (ℓ : ℕ) [Fact ℓ.Prime]
    [∀ n, HasEnoughRootsOfUnity L (ℓ ^ n)] {n : ℕ} {x : Additive (CommGroup.torsion Lˣ)}
    (hx : ℓ ^ n • x = 0) (i : ℤ) (g : G) :
    rootsOfUnityTwist G L i g x =
      (PadicInt.toZModPow n
        (cyclotomicCharacter L ℓ (MulSemiringAction.toRingAut G L g) ^ i : ℤ_[ℓ]ˣ).val).val •
          x := by
  have h := cyclotomicCharacter.spec ℓ (MulSemiringAction.toRingAut G L (g ^ i)) _ <|
    (mem_rootsOfUnity' _ _).1 (nsmul_eq_zero_iff_toMul_mem_rootsOfUnity.1 hx)
  rw [map_zpow, map_zpow] at h
  refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
  simpa only [coe_rootsOfUnityTwist_apply, toMul_nsmul, Subgroup.coe_pow, Units.val_pow_eq_pow_val,
    ← map_zpow, MulSemiringAction.toRingAut_apply,
    MulSemiringAction.toRingEquiv_apply_apply] using h

end TauCeti
