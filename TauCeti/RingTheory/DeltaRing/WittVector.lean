/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.RingTheory.WittVector.Frobenius
public import TauCeti.RingTheory.DeltaRing.Basic
public import TauCeti.RingTheory.DeltaRing.Distinguished
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import TauCeti.RingTheory.WittVector.Primitive.Basic
public import TauCeti.RingTheory.WittVector.Teichmuller.Coeff
public import TauCeti.RingTheory.WittVector.Units

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.Regular.NatCast
import TauCeti.RingTheory.DeltaRing.Free
import TauCeti.RingTheory.WittVector.AdicLift
import TauCeti.RingTheory.WittVector.Dwork
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.Ramified.PTypical

/-!
# Witt vectors are the cofree `δ`-rings

Fix a prime `p`. For every commutative ring `R`, possibly with `p`-torsion, the ring `W(R)` of
`p`-typical Witt vectors carries a `δ`-structure whose Frobenius lift is the Witt vector Frobenius
(`TauCeti.instDeltaRingWittVector`, `TauCeti.frobenius_wittVector`). Over `ℤ[X₀, X₁, …]`, where
`p` is a nonzerodivisor of the Witt vectors, the Witt vector Frobenius lifts the `p`-power map
(`WittVector.isFrobeniusLift_frobenius`), so it determines `δ` of the universal Witt vector
`u = (X₀, X₁, …)`; then `δ x` is the image of `δ u` under the coefficient map `ℤ[X₀, X₁, …] → R`
sending `Xₙ` to `xₙ`. In other words the coordinates of `δ x` are universal integer polynomials in
the coordinates of `x` (`WittVector.coeff_delta_eq_aeval`, `TauCeti.WittVector.delta_isPoly`); no
division by `p` happens in `R`. Coefficient maps `W(f)` are `δ`-maps
(`TauCeti.WittVector.isDeltaMap_map`), and Teichmüller representatives have `δ [x] = 0`
(`TauCeti.delta_teichmuller_wittVector`).

The coordinates of `δ x` are triangular: `(δ x)₀ = x₁` (`WittVector.coeff_zero_delta`), and
`(δ x)ₙ - xₙ₊₁` only depends on `x₀, …, xₙ`
(`TauCeti.WittVector.coeff_delta_mk_X_sub_mem_supported`,
`TauCeti.WittVector.coeff_delta_sub_coeff_succ_congr`), as one sees on ghost components of the
universal Witt vector. Hence a Witt vector is determined by the zeroth coordinates of its iterates
under `δ` (`TauCeti.WittVector.eq_of_forall_coeff_zero_iterate_delta`).

This makes `W(R)` the **cofree `δ`-ring** on `R` (Joyal; Bhatt and Scholze, Remark 2.7): for every
`δ`-ring `A`, the `δ`-maps `A → W(R)` correspond to the ring homomorphisms `A → R`, by composing
with the zeroth coordinate (`TauCeti.WittVector.deltaLift`). Its unit is the `δ`-map
`TauCeti.DeltaRing.toWittVector p A : A → W(A)` with `(w x)₀ = x`, `(w x)₁ = δ x` and `n`-th
ghost component `φⁿ x`. To construct it, write `A` as a quotient of the free `δ`-ring `F` on `A`
(`TauCeti.FreeDeltaRing`): on `F`, where `p` is a nonzerodivisor, the Dwork lift of `φ` is a
`δ`-map `F → W(F)` (`TauCeti.WittVector.dworkLift`), and its composite with `W(F) → W(A)` vanishes
on the kernel of `F → A`, since the zeroth coordinates of the iterated `δ` of the image of a
kernel element vanish.

For a commutative ring `k` of characteristic `p`, comparing first Witt coordinates, an element of
`W(k)` is distinguished as an element of a `δ`-ring (`δ x` a unit) exactly when its first Witt
coordinate is a unit, the notion `WittVector.IsDistinguished` used for Fontaine's map
(`WittVector.deltaRing_isDistinguished_iff`). If moreover `k` is perfect, the `δ`-ring `W(k)` is
perfect, and as the first Witt coordinate is the `p`-th power of the first Teichmüller coordinate,
`x` is distinguished exactly when the coefficient `a₁` of its Teichmüller expansion
`x = ∑ᵢ [aᵢ] pⁱ` is a unit (Bhatt and Scholze, Lemma 2.33).

This `δ`-structure on `W(k)` is the only one. Ring homomorphisms out of `W(k)` into a `p`-adically
separated ring are determined modulo `p` (`TauCeti.WittVector.eq_of_mk_comp_eq`), and every
Frobenius lift agrees modulo `p` with the Witt vector Frobenius; so every Frobenius lift of `W(k)`
is the Witt vector Frobenius, and a `δ`-structure on `W(k)`, which `p`-torsion-freeness makes
determined by its Frobenius lift, is the one above. Ring homomorphisms from `W(k)`, as from every
perfect `δ`-ring, to a `p`-adically separated `δ`-ring are `δ`-maps
(`TauCeti.DeltaRing.IsPerfect.isDeltaMap` in `TauCeti.RingTheory.DeltaRing.PerfectComplete`).

## Main declarations

* `TauCeti.instDeltaRingWittVector`: the `δ`-structure on `W(R)`, for every commutative ring `R`.
* `TauCeti.frobenius_wittVector`: its Frobenius lift is the Witt vector Frobenius.
* `WittVector.map_delta`, `TauCeti.WittVector.isDeltaMap_map`: coefficient maps `W(f)` are
  `δ`-maps.
* `WittVector.coeff_delta_eq_aeval`, `TauCeti.WittVector.delta_isPoly`: the coordinates of `δ x`
  are universal integer polynomials in those of `x`.
* `WittVector.coeff_zero_delta`: the zeroth Witt coordinate of `δ x` is the first Witt coordinate
  `x₁` of `x`.
* `TauCeti.delta_teichmuller_wittVector`: Teichmüller representatives have `δ [x] = 0` in `W(R)`.
* `TauCeti.WittVector.coeff_delta_mk_X_sub_mem_supported`,
  `TauCeti.WittVector.coeff_delta_sub_coeff_succ_congr`: `(δ x)ₙ - xₙ₊₁` is an integer polynomial
  in `x₀, …, xₙ`, so only depends on `x₀, …, xₙ`.
* `TauCeti.WittVector.eq_of_forall_coeff_zero_iterate_delta`: a Witt vector is determined by the
  zeroth coordinates of its iterates under `δ`.
* `TauCeti.DeltaRing.toWittVector`: the `δ`-map `A → W(A)` lifting the identity, with
  `TauCeti.DeltaRing.coeff_zero_toWittVector`, `TauCeti.DeltaRing.coeff_one_toWittVector` and
  `TauCeti.DeltaRing.ghostComponent_toWittVector`; `TauCeti.DeltaRing.IsDeltaMap.map_toWittVector`:
  it is natural for `δ`-maps.
* `TauCeti.DeltaRing.coeff_zero_iterate_delta_toWittVector`: the zeroth coordinate of
  `δ^[n] (w x)` is `δ^[n] x`; `TauCeti.DeltaRing.toWittVector_eq_teichmuller`: `w x` is the
  Teichmüller representative of `x` if `δ x = 0`.
* `TauCeti.WittVector.deltaLift`: the universal property of the cofree `δ`-ring `W(R)`,
  `(A →+* R) ≃` the `δ`-maps `A → W(R)`; `TauCeti.WittVector.isDeltaMap_ext`: `δ`-maps into
  `W(R)` with the same zeroth coordinate are equal; `WittVector.map_constantCoeff_toWittVector`:
  the counit triangle.
* `TauCeti.WittVector.exists_isDeltaMap_apply_eq_one`: if `δ q = 0` and `(q - 1, p)` is proper,
  there is a `δ`-map with `q ↦ 1` to the Witt vectors of a perfect field.
* `WittVector.deltaRing_isDistinguished_iff`: the two notions of distinguished Witt vectors agree,
  over a ring of characteristic `p`.
* `TauCeti.isPerfect_wittVector`: `W(k)` is perfect for `k` perfect of characteristic `p`.
* `TauCeti.DeltaRing.isDistinguished_iff_isUnit_teichmullerCoeff_one`: `x` is distinguished
  exactly when its first Teichmüller coordinate `a₁` is a unit.
* `TauCeti.WittVector.eq_frobenius_of_isFrobeniusLift`, `TauCeti.frobenius_wittVector_eq`: every
  Frobenius lift of `W(k)`, in particular the Frobenius of every `δ`-structure, is the Witt vector
  Frobenius.
* `TauCeti.instUniqueDeltaRingWittVector`: `W(k)` has exactly one `δ`-structure.

## References

* A. Joyal, *δ-anneaux et vecteurs de Witt*, C. R. Math. Rep. Acad. Sci. Canada 7 (1985).
* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Remark 2.7, Example 3.3, Definition 2.26, Remark 2.27, Corollary 2.31 and Lemma 2.33.
* B. Bhatt, M. Morrow, P. Scholze, *Integral p-adic Hodge theory*, Remark 3.11.
* L. Hesselholt, *The big de Rham–Witt complex*, Acta Math. 214 (2015), §1.
-/

public section

universe u

noncomputable section

namespace TauCeti

open DeltaRing

open MvPolynomial hiding map

section General

variable {p : ℕ} [hp : Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

local notation "𝕎" => _root_.WittVector p

/-! ### The `δ`-structure on `W(R)` -/

namespace WittVector

open _root_.WittVector

/-- Over a ring in which `p` is a nonzerodivisor, the Witt vector Frobenius defines a
`δ`-structure on the Witt vectors. -/
@[instance_reducible]
private noncomputable def deltaRingOfMem {A : Type*} [CommRing A]
    (hA : (p : A) ∈ nonZeroDivisors A) : DeltaRing p (𝕎 A) :=
  ofFrobeniusLift (isRegular_iff_mem_nonZeroDivisors.2
    (_root_.WittVector.natCast_mem_nonZeroDivisors hA)) frobenius
    (_root_.WittVector.isFrobeniusLift_frobenius p A)

variable (p) in
/-- `δ` of the universal Witt vector `u = (X₀, X₁, …)`, for the `δ`-structure of
`W(ℤ[X₀, X₁, …])` given by the Witt vector Frobenius: the element `y` with `p * y = φ u - u ^ p`. -/
private noncomputable def deltaUniv : 𝕎 (MvPolynomial ℕ ℤ) :=
  @delta p _ _ (deltaRingOfMem (natCast_mem_nonZeroDivisors hp.out.ne_zero)) (mk p X)

/-- The `δ`-operation of `W(R)`: the image of `δ` of the universal Witt vector under the
coefficient map `Xₙ ↦ xₙ`. -/
private noncomputable def deltaFun (x : 𝕎 R) : 𝕎 R :=
  map (eval₂Hom (Int.castRingHom R) x.coeff) (deltaUniv p)

/-- Coefficient maps commute with `deltaFun`. -/
private theorem deltaFun_map (f : R →+* S) (x : 𝕎 R) : deltaFun (map f x) = map f (deltaFun x) := by
  have hg : eval₂Hom (Int.castRingHom S) (map f x).coeff =
      f.comp (eval₂Hom (Int.castRingHom R) x.coeff) :=
    MvPolynomial.ringHom_ext (fun r ↦ by simp) fun n ↦ by simp
  rw [deltaFun, deltaFun, hg, map_comp, RingHom.comp_apply]

/-- `p * deltaFun x = φ x - x ^ p` in `W(R)`, the image of the corresponding equation for the
universal Witt vector. -/
private theorem natCast_mul_deltaFun (x : 𝕎 R) :
    (p : 𝕎 R) * deltaFun x = frobenius x - x ^ p := by
  have hu : (p : 𝕎 (MvPolynomial ℕ ℤ)) * deltaUniv p = frobenius (mk p X) - mk p X ^ p :=
    natCast_mul_delta_ofFrobeniusLift _ _ _ _
  have h := congrArg (map (eval₂Hom (Int.castRingHom R) x.coeff)) hu
  rwa [map_mul, map_natCast, map_sub, map_pow, _root_.WittVector.map_frobenius,
    map_eval₂Hom_mk_X] at h

/-- Over a ring in which `p` is a nonzerodivisor, `deltaFun` is `δ` of `deltaRingOfMem`. -/
private theorem deltaFun_eq_delta {A : Type*} [CommRing A] (hA : (p : A) ∈ nonZeroDivisors A)
    (z : 𝕎 A) : deltaFun z = @delta p _ _ (deltaRingOfMem hA) z :=
  (isRegular_iff_mem_nonZeroDivisors.2 (_root_.WittVector.natCast_mem_nonZeroDivisors hA)).left <|
    (natCast_mul_deltaFun z).trans (natCast_mul_delta_ofFrobeniusLift _ _ _ z).symm

private theorem deltaFun_map_eq_map_delta {A : Type*} [CommRing A]
    (hA : (p : A) ∈ nonZeroDivisors A) (g : A →+* R) (z : 𝕎 A) :
    deltaFun (map g z) = map g (@delta p _ _ (deltaRingOfMem hA) z) := by
  rw [deltaFun_map, deltaFun_eq_delta hA]

private theorem deltaFun_zero : deltaFun (0 : 𝕎 R) = 0 := by
  have hA : (p : ℤ) ∈ nonZeroDivisors ℤ := natCast_mem_nonZeroDivisors hp.out.ne_zero
  let := deltaRingOfMem hA
  have h := deltaFun_map_eq_map_delta hA (Int.castRingHom R) 0
  rwa [map_zero, delta_zero, map_zero] at h

private theorem deltaFun_one : deltaFun (1 : 𝕎 R) = 0 := by
  have hA : (p : ℤ) ∈ nonZeroDivisors ℤ := natCast_mem_nonZeroDivisors hp.out.ne_zero
  let := deltaRingOfMem hA
  have h := deltaFun_map_eq_map_delta hA (Int.castRingHom R) 1
  rwa [map_one, delta_one, map_zero] at h

private theorem deltaFun_add (x y : 𝕎 R) :
    deltaFun (x + y) = deltaFun x + deltaFun y + addCorrection p x y := by
  have hA : (p : MvPolynomial R ℤ) ∈ nonZeroDivisors _ :=
    natCast_mem_nonZeroDivisors hp.out.ne_zero
  obtain ⟨x, rfl⟩ := map_surjective _ (counit_surjective R) x
  obtain ⟨y, rfl⟩ := map_surjective _ (counit_surjective R) y
  let := deltaRingOfMem hA
  rw [← map_add, deltaFun_map_eq_map_delta hA, deltaFun_map_eq_map_delta hA,
    deltaFun_map_eq_map_delta hA, delta_add, map_add, map_add, map_addCorrection]

private theorem deltaFun_mul (x y : 𝕎 R) :
    deltaFun (x * y) = x ^ p * deltaFun y + y ^ p * deltaFun x + p * deltaFun x * deltaFun y := by
  have hA : (p : MvPolynomial R ℤ) ∈ nonZeroDivisors _ :=
    natCast_mem_nonZeroDivisors hp.out.ne_zero
  obtain ⟨x, rfl⟩ := map_surjective _ (counit_surjective R) x
  obtain ⟨y, rfl⟩ := map_surjective _ (counit_surjective R) y
  let := deltaRingOfMem hA
  rw [← map_mul, deltaFun_map_eq_map_delta hA, deltaFun_map_eq_map_delta hA,
    deltaFun_map_eq_map_delta hA, delta_mul]
  simp only [map_add, map_mul, map_pow, map_natCast]

end WittVector

/-- The `δ`-structure on the Witt vectors `W(R)` of a commutative ring `R`, possibly with
`p`-torsion, whose Frobenius lift is the Witt vector Frobenius (`frobenius_wittVector`). The
coordinates of `δ x` are universal integer polynomials in those of `x`: it is the image of `δ` of
the universal Witt vector over `ℤ[X₀, X₁, …]` under the coefficient map `Xₙ ↦ xₙ`. -/
-- A `def` made an instance afterwards, rather than an `instance`, so that its body, which uses
-- private definitions, is not exported; `frobenius_wittVector` and `WittVector.map_delta`
-- characterise it.
@[instance_reducible]
noncomputable def instDeltaRingWittVector : DeltaRing p (𝕎 R) where
  delta := WittVector.deltaFun
  delta_zero := WittVector.deltaFun_zero
  delta_one := WittVector.deltaFun_one
  delta_add := WittVector.deltaFun_add
  delta_mul := WittVector.deltaFun_mul

attribute [instance] instDeltaRingWittVector

namespace WittVector

open _root_.WittVector

private theorem delta_eq_deltaFun (x : 𝕎 R) : delta p x = deltaFun x :=
  (rfl)

/-- **Coefficient maps are natural for `δ`**: `W(f) (δ x) = δ (W(f) x)` for every ring
homomorphism `f : R →+* S`. -/
@[simp]
theorem _root_.WittVector.map_delta (f : R →+* S) (x : 𝕎 R) :
    map f (delta p x) = delta p (map f x) :=
  (deltaFun_map f x).symm

/-- Coefficient maps `W(f) : W(R) → W(S)` are `δ`-maps. -/
theorem isDeltaMap_map (f : R →+* S) : IsDeltaMap p (map f : 𝕎 R →+* 𝕎 S) :=
  ⟨_root_.WittVector.map_delta f⟩

end WittVector

/-- **The coordinates of `δ x` are universal integer polynomials** in those of `x`: the `n`-th
coordinate of `δ x` is the evaluation at the coordinates of `x` of the `n`-th coordinate of `δ` of
the universal Witt vector `(X₀, X₁, …)` over `ℤ[X₀, X₁, …]`. -/
theorem _root_.WittVector.coeff_delta_eq_aeval (x : 𝕎 R) (n : ℕ) :
    (delta p x).coeff n =
      aeval x.coeff ((delta p (_root_.WittVector.mk p (X : ℕ → MvPolynomial ℕ ℤ))).coeff n) := by
  rw [aeval_eq_eval₂Hom, algebraMap_int_eq, ← _root_.WittVector.map_coeff,
    _root_.WittVector.map_delta, _root_.WittVector.map_eval₂Hom_mk_X]

namespace WittVector

open _root_.WittVector

/-- `δ` on Witt vectors is a polynomial function of the Witt coordinates
(`WittVector.coeff_delta_eq_aeval`). -/
instance delta_isPoly : IsPoly p fun _ _ x ↦ delta p x :=
  ⟨⟨fun n ↦ (delta p (mk p (X : ℕ → MvPolynomial ℕ ℤ))).coeff n,
    fun _ _ x ↦ funext (coeff_delta_eq_aeval x)⟩⟩

end WittVector

/-- **The Frobenius lift of `W(R)` is the Witt vector Frobenius**, for every commutative ring
`R`. -/
@[simp]
theorem frobenius_wittVector : frobenius p (𝕎 R) = _root_.WittVector.frobenius := by
  ext1 x
  rw [frobenius_apply, WittVector.delta_eq_deltaFun, WittVector.natCast_mul_deltaFun]
  ring

/-- **The zeroth Witt coordinate of `δ x` is `x₁`**: `(δ x)₀ = x₁`, for every commutative ring
`R`. -/
@[simp]
theorem _root_.WittVector.coeff_zero_delta (x : 𝕎 R) : (delta p x).coeff 0 = x.coeff 1 := by
  -- On the universal Witt vector, the zeroth coordinate of `p δ x = φ x - x ^ p` is
  -- `p x₁ = (x₀ ^ p + p x₁) - x₀ ^ p`.
  have h := congrArg _root_.WittVector.constantCoeff
    (frobenius_sub_pow (p := p) (_root_.WittVector.mk p (X : ℕ → MvPolynomial ℕ ℤ)))
  simp only [frobenius_wittVector, map_sub, map_pow, map_mul, map_natCast,
    _root_.WittVector.constantCoeff_apply, _root_.WittVector.coeff_frobenius_zero,
    add_sub_cancel_left] at h
  rw [_root_.WittVector.coeff_delta_eq_aeval,
    ← mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero) h, aeval_X]

/-- **Teichmüller representatives have rank one**: `δ [x] = 0` in `W(R)`, for every commutative
ring `R`. -/
@[simp]
theorem delta_teichmuller_wittVector (x : R) :
    delta p (_root_.WittVector.teichmuller p x) = 0 := by
  -- Over `ℤ[X]`, `φ [X] = [X] ^ p` (`WittVector.frobenius_teichmuller`), so
  -- `p δ [X] = φ [X] - [X] ^ p = 0`, and `p` is a nonzerodivisor of `W(ℤ[X])`; then `[x]` is the
  -- image of `[X]` under the coefficient map `X ↦ x`.
  have hA : (p : MvPolynomial Unit ℤ) ∈ nonZeroDivisors _ :=
    natCast_mem_nonZeroDivisors hp.out.ne_zero
  have hX : delta p (_root_.WittVector.teichmuller p (X () : MvPolynomial Unit ℤ)) = 0 := by
    refine (isRegular_iff_mem_nonZeroDivisors.2
      (_root_.WittVector.natCast_mem_nonZeroDivisors hA)).left ?_
    dsimp only
    rw [← frobenius_sub_pow, frobenius_wittVector, mul_zero,
      _root_.WittVector.frobenius_teichmuller, sub_self]
  have hx : _root_.WittVector.teichmuller p x =
      _root_.WittVector.map (eval₂Hom (Int.castRingHom R) fun _ ↦ x)
        (_root_.WittVector.teichmuller p (X ())) := by
    rw [_root_.WittVector.map_teichmuller, eval₂Hom_X']
  rw [hx, ← _root_.WittVector.map_delta, hX, map_zero]

namespace WittVector

open _root_.WittVector

/-- On the universal Witt vector `u = (X₀, X₁, …)`, the polynomial `(δ u)ₙ - Xₙ₊₁` only involves
the variables `X₀, …, Xₙ`. Evaluated at the coordinates of a Witt vector `x`
(`WittVector.coeff_delta_eq_aeval`), this expresses `(δ x)ₙ - xₙ₊₁` as an integer polynomial in
`x₀, …, xₙ`. -/
theorem coeff_delta_mk_X_sub_mem_supported (n : ℕ) :
    (delta p (mk p (X : ℕ → MvPolynomial ℕ ℤ))).coeff n - X (n + 1) ∈
      supported ℤ (Set.Iic n) := by
  -- Writing `Dᵢ = (δ u)ᵢ`, the `n`-th ghost component of `p δ u = φ u - u ^ p` reads
  -- `∑_{i ≤ n} p ^ (i + 1) Dᵢ ^ p ^ (n - i) = w_{n+1}(u) - wₙ(u) ^ p`, in which
  -- `p ^ (n + 1) (Dₙ - Xₙ₊₁)` is a polynomial in `X₀, …, Xₙ` by induction; and `p ^ (n + 1)` is a
  -- nonzerodivisor on polynomials over `ℤ`.
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  set u := mk p (X : ℕ → MvPolynomial ℕ ℤ)
  set S := supported ℤ (Set.Iic n)
  have hu : ∀ i, u.coeff i = X i := fun i ↦ by simp [u]
  have hX : ∀ i ≤ n, X i ∈ S := fun i hi ↦ X_mem_supported.2 hi
  have hD : ∀ i < n, (delta p u).coeff i ∈ S := fun i hi ↦ by
    simpa using add_mem (supported_mono (Set.Iic_subset_Iic.2 hi.le) (ih i hi))
      (hX (i + 1) hi)
  -- The `n`-th ghost component of `p δ u = φ u - u ^ p`.
  have hgh := congrArg (ghostComponent n) (frobenius_sub_pow (p := p) u)
  rw [frobenius_wittVector, map_sub, map_pow, ghostComponent_frobenius, map_mul, map_natCast]
    at hgh
  simp only [ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ (n := n + 1),
    Finset.sum_range_succ (n := n), hu, Nat.sub_self, pow_zero, pow_one,
    Nat.add_sub_cancel_left] at hgh
  -- Hence `p ^ (n + 1) (Dₙ - Xₙ₊₁)` lies in `S`.
  have hmem : (p : MvPolynomial ℕ ℤ) ^ (n + 1) * ((delta p u).coeff n - X (n + 1)) ∈ S := by
    have heq : (p : MvPolynomial ℕ ℤ) ^ (n + 1) * ((delta p u).coeff n - X (n + 1)) =
        (∑ i ∈ Finset.range n, (p : MvPolynomial ℕ ℤ) ^ i * X i ^ p ^ (n + 1 - i) +
            (p : MvPolynomial ℕ ℤ) ^ n * X n ^ p) -
          (∑ i ∈ Finset.range n, (p : MvPolynomial ℕ ℤ) ^ i * X i ^ p ^ (n - i) +
            (p : MvPolynomial ℕ ℤ) ^ n * X n) ^ p -
          (p : MvPolynomial ℕ ℤ) * ∑ i ∈ Finset.range n,
            (p : MvPolynomial ℕ ℤ) ^ i * (delta p u).coeff i ^ p ^ (n - i) := by
      linear_combination -hgh
    rw [heq]
    refine sub_mem (sub_mem (add_mem (sum_mem fun i hi ↦ ?_) ?_)
      (pow_mem (add_mem (sum_mem fun i hi ↦ ?_) ?_) _)) (mul_mem (natCast_mem _ _)
        (sum_mem fun i hi ↦ ?_))
    · exact mul_mem (pow_mem (natCast_mem _ _) _)
        (pow_mem (hX i (Finset.mem_range.1 hi).le) _)
    · exact mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (hX n le_rfl) _)
    · exact mul_mem (pow_mem (natCast_mem _ _) _)
        (pow_mem (hX i (Finset.mem_range.1 hi).le) _)
    · exact mul_mem (pow_mem (natCast_mem _ _) _) (hX n le_rfl)
    · exact mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (hD i (Finset.mem_range.1 hi)) _)
  rw [mem_supported] at hmem ⊢
  rwa [← map_natCast (C : ℤ →+* MvPolynomial ℕ ℤ), ← map_pow,
    vars_C_mul _ (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))] at hmem

/-- **`(δ x)ₙ - xₙ₊₁` only depends on `x₀, …, xₙ`**: if two Witt vectors agree in the
coordinates `0, …, n`, then so do the differences `(δ x)ₙ - xₙ₊₁`. In particular, given
`x₀, …, xₙ`, the coordinate `xₙ₊₁` determines `(δ x)ₙ` and conversely. -/
theorem coeff_delta_sub_coeff_succ_congr {x y : 𝕎 R} {n : ℕ}
    (h : ∀ i ≤ n, x.coeff i = y.coeff i) :
    (delta p x).coeff n - x.coeff (n + 1) = (delta p y).coeff n - y.coeff (n + 1) := by
  have key (z : 𝕎 R) : (delta p z).coeff n - z.coeff (n + 1) =
      aeval z.coeff ((delta p (mk p (X : ℕ → MvPolynomial ℕ ℤ))).coeff n - X (n + 1)) := by
    rw [map_sub, coeff_delta_eq_aeval, aeval_X]
  rw [key x, key y, aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
  exact eval₂Hom_congr' rfl (fun i hi _ ↦ h i
    (mem_supported.1 (coeff_delta_mk_X_sub_mem_supported (p := p) n) hi)) rfl

/-- **A Witt vector is determined by the zeroth coordinates of its iterates under `δ`**: if
`(δⁿ x)₀ = (δⁿ y)₀` for every `n`, then `x = y`. -/
theorem eq_of_forall_coeff_zero_iterate_delta {x y : 𝕎 R}
    (h : ∀ n, ((delta p)^[n] x).coeff 0 = ((delta p)^[n] y).coeff 0) : x = y := by
  -- By induction on `n`, the zeroth coordinates of `δⁱ x` for `i ≤ n` determine `x₀, …, xₙ`.
  suffices H : ∀ n (x y : 𝕎 R), (∀ i ≤ n, ((delta p)^[i] x).coeff 0 = ((delta p)^[i] y).coeff 0) →
      ∀ i ≤ n, x.coeff i = y.coeff i from
    ext fun n ↦ H n x y (fun i _ ↦ h i) n le_rfl
  intro n
  induction n with
  | zero => exact fun x y h i hi ↦ by simpa [Nat.le_zero.1 hi] using h 0 le_rfl
  | succ n ih =>
    intro x y h
    -- The coordinates `0, …, n` of `δ x` and `δ y` agree.
    have hδ := ih (delta p x) (delta p y) fun i hi ↦ by
      simpa only [← Function.iterate_succ_apply] using h (i + 1) (by omega)
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ihi =>
    intro hi
    cases i with
    | zero => simpa using h 0 (Nat.zero_le _)
    | succ j =>
      have := coeff_delta_sub_coeff_succ_congr (p := p) (x := x) (y := y) (n := j)
        fun k hk ↦ ihi k (by omega) (by omega)
      rw [hδ j (by omega)] at this
      exact sub_right_injective this

end WittVector

/-! ### The cofree `δ`-ring -/

namespace DeltaRing

open _root_.WittVector

variable (p) (A : Type*) [CommRing A] [DeltaRing p A]

/-- The `δ`-map `FreeDeltaRing p A → A` sending the generator `x_{a,0}` to `a`. -/
private noncomputable abbrev freeProj : FreeDeltaRing p A →+* A :=
  (FreeDeltaRing.lift p A A id).val

private theorem freeProj_X (a : A) : freeProj p A (FreeDeltaRing.X a 0) = a := by
  simp [freeProj]

/-- The composite of the Dwork lift `F → W(F)` of the Frobenius of the free `δ`-ring `F` on `A`
with the coefficient map `W(F) → W(A)`. -/
private noncomputable def freeToWittVector : FreeDeltaRing p A →+* 𝕎 A :=
  (_root_.WittVector.map (freeProj p A)).comp (TauCeti.WittVector.dworkLift
    (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero))
    (frobenius p (FreeDeltaRing p A)) (natCast_dvd_frobenius_sub_pow (p := p)))

private theorem isDeltaMap_freeToWittVector : IsDeltaMap p (freeToWittVector p A) := by
  have hW := _root_.WittVector.natCast_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero) :
      (p : FreeDeltaRing p A) ∈ nonZeroDivisors (FreeDeltaRing p A))
  refine (TauCeti.WittVector.isDeltaMap_map _).comp ((isDeltaMap_iff_comp_frobenius
    (isRegular_iff_mem_nonZeroDivisors.2 hW) _).2 (RingHom.ext fun a ↦ ?_))
  rw [RingHom.comp_apply, RingHom.comp_apply, frobenius_wittVector,
    TauCeti.WittVector.frobenius_dworkLift]

private theorem coeff_zero_freeToWittVector (a : FreeDeltaRing p A) :
    (freeToWittVector p A a).coeff 0 = freeProj p A a := by
  simp [freeToWittVector]

/-- `freeToWittVector` vanishes on the kernel of `FreeDeltaRing p A → A`: the zeroth coordinates
of the iterates under `δ` of the image of a kernel element vanish. -/
private theorem freeToWittVector_eq_zero {a : FreeDeltaRing p A} (ha : freeProj p A a = 0) :
    freeToWittVector p A a = 0 :=
  TauCeti.WittVector.eq_of_forall_coeff_zero_iterate_delta fun n ↦ by
    have h₁ := Function.Semiconj.iterate_right (isDeltaMap_freeToWittVector p A).map_delta n a
    have h₂ : freeProj p A ((delta p)^[n] a) = (delta p)^[n] (freeProj p A a) :=
      Function.Semiconj.iterate_right (FreeDeltaRing.lift p A A id).property.map_delta n a
    rw [← h₁, coeff_zero_freeToWittVector, h₂, ha,
      Function.iterate_fixed (delta_zero (p := p) (A := A)) n,
      Function.iterate_fixed (delta_zero (p := p) (A := 𝕎 A)) n, zero_coeff]

/-- **The unit of the cofree `δ`-ring**: the `δ`-map `A →+* W(A)` lifting the identity of `A`
through the zeroth coordinate (`coeff_zero_toWittVector`). Its first coordinate is `δ`
(`coeff_one_toWittVector`) and its `n`-th ghost component is `φⁿ` (`ghostComponent_toWittVector`).
Composing it with coefficient maps gives the universal property of `W(R)`
(`TauCeti.WittVector.deltaLift`). -/
noncomputable def toWittVector : A →+* 𝕎 A :=
  (freeProj p A).liftOfRightInverse (fun a ↦ FreeDeltaRing.X a 0) (freeProj_X p A)
    ⟨freeToWittVector p A, fun _ ha ↦ freeToWittVector_eq_zero p A ha⟩

private theorem toWittVector_comp_freeProj :
    (toWittVector p A).comp (freeProj p A) = freeToWittVector p A :=
  RingHom.liftOfRightInverse_comp _ _ _ _

/-- The unit `A → W(A)` of the cofree `δ`-ring is a `δ`-map. -/
theorem isDeltaMap_toWittVector : IsDeltaMap p (toWittVector p A) := by
  rw [← (FreeDeltaRing.lift p A A id).property.comp_iff_of_surjective
    fun a ↦ ⟨_, freeProj_X p A a⟩, toWittVector_comp_freeProj]
  exact isDeltaMap_freeToWittVector p A

variable {A}

/-- The unit `A → W(A)` of the cofree `δ`-ring lifts the identity: `(w a)₀ = a`. -/
@[simp]
theorem coeff_zero_toWittVector (a : A) : (toWittVector p A a).coeff 0 = a := by
  conv_lhs => rw [← freeProj_X p A a, ← RingHom.comp_apply, toWittVector_comp_freeProj]
  rw [coeff_zero_freeToWittVector, freeProj_X]

/-- The first coordinate of the unit `A → W(A)` of the cofree `δ`-ring is `δ`: `(w a)₁ = δ a`. -/
@[simp]
theorem coeff_one_toWittVector (a : A) : (toWittVector p A a).coeff 1 = delta p a := by
  rw [← _root_.WittVector.coeff_zero_delta, ← (isDeltaMap_toWittVector p A).map_delta,
    coeff_zero_toWittVector]

/-- The zeroth coordinates of the iterates of `δ` on the image of `x` under the canonical `δ`-map
`A → W(A)` are the iterates `δ^[n] x`. -/
@[simp]
theorem coeff_zero_iterate_delta_toWittVector (n : ℕ) (x : A) :
    ((delta p)^[n] (toWittVector p A x)).coeff 0 = (delta p)^[n] x := by
  rw [← Function.Semiconj.iterate_right (isDeltaMap_toWittVector p A).map_delta n x,
    coeff_zero_toWittVector]

/-- The `n`-th ghost component of the unit `A → W(A)` of the cofree `δ`-ring is the `n`-th iterate
of the Frobenius lift: `wₙ(w a) = φⁿ a`. -/
@[simp]
theorem ghostComponent_toWittVector (n : ℕ) (a : A) :
    ghostComponent n (toWittVector p A a) = (frobenius p A)^[n] a := by
  have hφ : Function.Semiconj (toWittVector p A) (frobenius p A) _root_.WittVector.frobenius :=
    fun a ↦ by rw [(isDeltaMap_toWittVector p A).map_frobenius, frobenius_wittVector]
  induction n generalizing a with
  | zero => simp [ghostComponent_apply]
  | succ n ih => rw [← ghostComponent_frobenius, ← hφ, ih, Function.iterate_succ_apply]

variable {p}

/-- The canonical `δ`-map `A → W(A)` sends an element of rank one, that is with `δ x = 0`, to its
Teichmüller representative. -/
theorem toWittVector_eq_teichmuller {x : A} (hx : delta p x = 0) :
    toWittVector p A x = teichmuller p x := by
  refine TauCeti.WittVector.eq_of_forall_coeff_zero_iterate_delta fun n ↦ ?_
  cases n with
  | zero => simp
  | succ n =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, delta_teichmuller_wittVector,
      ← (isDeltaMap_toWittVector p A).map_delta, hx, map_zero]

end DeltaRing

namespace WittVector

open _root_.WittVector

variable (p) (A R : Type*) [CommRing A] [DeltaRing p A] [CommRing R]

/-- **Witt vectors are the cofree `δ`-rings** (Joyal; Bhatt and Scholze, Remark 2.7): for a
`δ`-ring `A` and a commutative ring `R`, possibly with `p`-torsion, the `δ`-maps `A → W(R)`
correspond to the ring homomorphisms `A → R`. A `δ`-map corresponds to its composite with the
zeroth coordinate (`deltaLift_symm_apply`), and `f : A →+* R` to `W(f) ∘ w`, where
`w = DeltaRing.toWittVector p A` (`deltaLift_apply`). -/
noncomputable def deltaLift : (A →+* R) ≃ {g : A →+* 𝕎 R // IsDeltaMap p g} where
  toFun f := ⟨(map f).comp (toWittVector p A),
    (isDeltaMap_map f).comp (isDeltaMap_toWittVector p A)⟩
  invFun g := constantCoeff.comp g.val
  left_inv f := RingHom.ext fun a ↦ by simp
  right_inv g := Subtype.ext <| RingHom.ext fun a ↦ eq_of_forall_coeff_zero_iterate_delta fun n ↦ by
    have hc : IsDeltaMap p ((map (constantCoeff.comp g.val)).comp (toWittVector p A)) :=
      (isDeltaMap_map _).comp (isDeltaMap_toWittVector p A)
    rw [← (hc.map_delta |> Function.Semiconj.iterate_right) n a,
      ← (g.property.map_delta |> Function.Semiconj.iterate_right) n a]
    simp

variable {p A R}

/-- The `δ`-map `A → W(R)` attached to `f : A →+* R` is `W(f) ∘ w`. -/
@[simp]
theorem deltaLift_apply (f : A →+* R) (a : A) :
    (deltaLift p A R f).val a = map f (toWittVector p A a) :=
  (rfl)

/-- The ring homomorphism `A → R` attached to a `δ`-map `g : A → W(R)` is its zeroth coordinate. -/
@[simp]
theorem deltaLift_symm_apply (g : {g : A →+* 𝕎 R // IsDeltaMap p g}) (a : A) :
    (deltaLift p A R).symm g a = (g.val a).coeff 0 :=
  (rfl)

/-- `δ`-maps into `W(R)` with the same zeroth coordinate are equal. -/
theorem isDeltaMap_ext {g₁ g₂ : A →+* 𝕎 R} (h₁ : IsDeltaMap p g₁) (h₂ : IsDeltaMap p g₂)
    (h : ∀ a, (g₁ a).coeff 0 = (g₂ a).coeff 0) : g₁ = g₂ :=
  congrArg Subtype.val ((deltaLift p A R).symm.injective (a₁ := ⟨g₁, h₁⟩) (a₂ := ⟨g₂, h₂⟩)
    (RingHom.ext fun a ↦ by simpa only [deltaLift_symm_apply] using h a))

/-- The counit triangle of the cofree `δ`-ring: `W(x ↦ x₀)` is a left inverse of the unit
`W(R) → W(W(R))`. -/
@[simp]
theorem _root_.WittVector.map_constantCoeff_toWittVector (x : 𝕎 R) :
    map constantCoeff (toWittVector p (𝕎 R) x) = x :=
  RingHom.congr_fun (isDeltaMap_ext ((isDeltaMap_map _).comp (isDeltaMap_toWittVector p _))
    (isDeltaMap_id p _) fun y ↦ by simp) x

/-- Let `q` be an element of a `δ`-ring `A` with `δ q = 0`, such that the ideal `(q - 1, p)` is
proper. Then there is a `δ`-map with `q ↦ 1` from `A` to the Witt vectors of a perfect field of
characteristic `p`. -/
theorem exists_isDeltaMap_apply_eq_one {A : Type u} [CommRing A] [DeltaRing p A] {q : A}
    (hq : delta p q = 0) (hne : Ideal.span {q - 1, (p : A)} ≠ ⊤) :
    ∃ (k : Type u) (_ : Field k) (_ : CharP k p) (_ : PerfectRing k p) (f : A →+* 𝕎 k),
      IsDeltaMap p f ∧ f q = 1 := by
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  let _ := Ideal.Quotient.field m
  let k := AlgebraicClosure (A ⧸ m)
  let g : A →+* k := (algebraMap (A ⧸ m) k).comp (Ideal.Quotient.mk m)
  have hg {a : A} (ha : a ∈ Ideal.span {q - 1, (p : A)}) : g a = 0 := by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (hle ha), map_zero]
  have hk : CharP k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 <| by
    rw [← map_natCast g, hg (Ideal.subset_span (by simp))]
  refine ⟨k, inferInstance, hk, inferInstance, _, (deltaLift p A k g).property, ?_⟩
  have hgq : g q = 1 := by
    rw [← sub_eq_zero, ← map_one g, ← map_sub, hg (Ideal.subset_span (by simp))]
  rw [deltaLift_apply, toWittVector_eq_teichmuller hq, map_teichmuller, hgq, map_one]

end WittVector

namespace DeltaRing

open _root_.WittVector

variable {A B : Type*} [CommRing A] [DeltaRing p A] [CommRing B] [DeltaRing p B]

/-- **The unit of the cofree `δ`-ring is natural**: for a `δ`-map `f : A → B`,
`W(f) (w_A a) = w_B (f a)`. Both sides are `δ`-maps `A → W(B)` with zeroth coordinate `f`. -/
theorem IsDeltaMap.map_toWittVector {f : A →+* B} (hf : IsDeltaMap p f) (a : A) :
    map f (toWittVector p A a) = toWittVector p B (f a) := by
  refine RingHom.congr_fun (f := (map f).comp (toWittVector p A)) (g := (toWittVector p B).comp f)
    ?_ a
  exact WittVector.isDeltaMap_ext
    ((WittVector.isDeltaMap_map f).comp (isDeltaMap_toWittVector p A))
    ((isDeltaMap_toWittVector p B).comp hf) fun a ↦ by simp

end DeltaRing

end General

/-! ### Perfect rings of characteristic `p` -/

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]

/-- `W(k)` is a perfect `δ`-ring. -/
theorem isPerfect_wittVector : IsPerfect p (WittVector p k) := by
  rw [isPerfect_iff, frobenius_wittVector]
  exact WittVector.frobenius_bijective p k

omit [PerfectRing k p] in
/-- **The two notions of distinguished Witt vectors agree.** For a commutative ring `k` of
characteristic `p`, `x ∈ W(k)` has `δ x` a unit exactly when its first Witt coordinate is a unit,
since `(δ x)₀ = x₁` and a Witt vector over `k` is a unit exactly when its zeroth coordinate is. -/
theorem _root_.WittVector.deltaRing_isDistinguished_iff (x : WittVector p k) :
    IsDistinguished p x ↔ x.IsDistinguished := by
  rw [isDistinguished_iff, WittVector.isUnit_iff_isUnit_coeff_zero, WittVector.coeff_zero_delta,
    WittVector.isDistinguished_iff]

/-- **Distinguished elements of `W(k)` via the Teichmüller expansion** (Bhatt and Scholze,
Lemma 2.33): for a perfect ring `k` of characteristic `p`, `x = ∑ᵢ [aᵢ] pⁱ` in `W(k)` is
distinguished exactly when `a₁` is a unit, since `x₁ = a₁ ^ p`. -/
theorem DeltaRing.isDistinguished_iff_isUnit_teichmullerCoeff_one (x : WittVector p k) :
    IsDistinguished p x ↔ IsUnit (x.teichmullerCoeff 1) := by
  rw [WittVector.deltaRing_isDistinguished_iff, WittVector.isDistinguished_iff,
    ← WittVector.teichmullerCoeff_pow, pow_one, isUnit_pow_iff (Fact.out : p.Prime).ne_zero]

/-- **Every Frobenius lift of `W(k)` is the Witt vector Frobenius**, for a perfect ring `k` of
characteristic `p`. -/
theorem WittVector.eq_frobenius_of_isFrobeniusLift {φ : WittVector p k →+* WittVector p k}
    (hφ : IsFrobeniusLift p φ) : φ = WittVector.frobenius :=
  WittVector.eq_of_mk_comp_eq (Ideal.mem_span_singleton_self _) <| RingHom.ext fun x ↦
    Ideal.Quotient.eq.2 <| Ideal.mem_span_singleton.2 <| by
      simpa using
        dvd_sub (hφ.dvd_sub_pow x) ((WittVector.isFrobeniusLift_frobenius p k).dvd_sub_pow x)

/-- The Frobenius lift of any `δ`-structure on `W(k)` is the Witt vector Frobenius. -/
theorem frobenius_wittVector_eq (d : DeltaRing p (WittVector p k)) :
    @frobenius p _ _ _ d = WittVector.frobenius :=
  WittVector.eq_frobenius_of_isFrobeniusLift (@isFrobeniusLift_frobenius p _ _ _ d)

/-- **`W(k)` has exactly one `δ`-structure** for a perfect ring `k` of characteristic `p`
(Bhatt and Scholze, Corollary 2.31). -/
instance instUniqueDeltaRingWittVector : Unique (DeltaRing p (WittVector p k)) where
  default := instDeltaRingWittVector
  uniq d := ext_of_frobenius WittVector.isRegular_natCast fun x ↦ by
    rw [frobenius_wittVector_eq d, ← frobenius_wittVector (p := p)]

end TauCeti
