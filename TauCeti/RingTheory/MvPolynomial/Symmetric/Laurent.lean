/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import TauCeti.Algebra.MvPolynomial.Laurent.Polynomial
public import TauCeti.RingTheory.Invariant.Localization
public import TauCeti.RingTheory.MvPolynomial.Localization.AwayProdX.Basic
public import TauCeti.RingTheory.MvPolynomial.Localization.Rename
public import TauCeti.RingTheory.MvPolynomial.PermInvariant.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
public import TauCeti.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

import TauCeti.GroupTheory.Perm.AdjacentSwap.Closure

/-!
# Symmetric Laurent polynomials

Let `S` be a localization of `R[X_σ]` away from the product `∏ i, X i` of all the variables, for
a finite type `σ`: the ring of Laurent polynomials `R[X_σ^{±1}]`. This product is fixed by every
permutation of the variables, so renaming the variables extends to `S`
(`TauCeti.laurentRenameEquiv`, a case of `TauCeti.localizationRenameEquiv`). On the Laurent ring
`TauCeti.LaurentRing R σ` this is the reindexing `TauCeti.LaurentRing.renameEquiv`
(`TauCeti.laurentRenameEquiv_laurentRing`). The symmetric Laurent polynomials
`TauCeti.symmetricLaurentSubalgebra σ R S` are the elements fixed by every such permutation.

A Laurent polynomial `x` can be written `x = p / (∏ i, X i) ^ n` with `p` a polynomial. Since
the denominator is symmetric and regular, `x` is symmetric exactly when the numerator `p` is.
Consequently the symmetric Laurent polynomials are the localization of the symmetric
polynomials away from the top elementary symmetric polynomial `e_N = ∏ i, X i`, where `N` is the
number of variables. Combined with the fundamental theorem of symmetric polynomials
(`MvPolynomial.esymmAlgEquiv`), this identifies them with `R[e_1, …, e_{N-1}, e_N^{±1}]`: the
polynomial ring in `N` variables with the last variable inverted. Everything works over an
arbitrary commutative (semi)ring `R` of coefficients; the last identification uses the
fundamental theorem, which Mathlib proves over commutative rings.

The Laurent polynomial ring is the group algebra of the cocharacter lattice `ℤ^N` of `GL_N`, and
the symmetric Laurent polynomials are its invariants under the Weyl group `S_N`. By Bernstein's
theorem these invariants form the centre of the affine Hecke algebra of `GL_N` (Macdonald,
(4.2.10)); this file only treats the commutative algebra of the invariant ring.

## Main definitions

* `TauCeti.laurentRenameEquiv`: a permutation of the variables, acting on Laurent polynomials.
* `TauCeti.symmetricLaurentSubalgebra`: the subalgebra of symmetric Laurent polynomials.
* `TauCeti.symmetricLaurentEquiv`: the isomorphism `R[e_1, …, e_{N-1}, e_N^{±1}]` with the
  symmetric Laurent polynomials, sending the `i`-th variable to `e_{i+1}`.

## Main results

* `TauCeti.forall_mem_laurentRenameEquiv_eq_iff_exists`: a Laurent polynomial is fixed by a group
  of permutations exactly when its numerator over a power of `∏ i, X i` is.
* `TauCeti.mem_symmetricLaurentSubalgebra_iff_exists`: a Laurent polynomial is symmetric exactly
  when its numerator over a power of `∏ i, X i` is a symmetric polynomial.
* `TauCeti.mem_symmetricLaurentSubalgebra_iff_rename_adjacent_swap_eq`: symmetry of Laurent
  polynomials in `n` numbered variables can be checked on exchanges of adjacent variables.
* `TauCeti.isLocalization_symmetricLaurentSubalgebra`: the symmetric Laurent polynomials are the
  localization of the symmetric polynomials away from `e_N`.

## References

* I. G. Macdonald, *Affine Hecke Algebras and Orthogonal Polynomials*, Cambridge Tracts in
  Mathematics 157 (2003), (4.2.10).
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed. (1995), Chapter I, (2.4),
  for the fundamental theorem of symmetric polynomials.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti

section Semiring

variable {σ : Type*} [Fintype σ] (R : Type*) [CommSemiring R] (S : Type*) [CommSemiring S]
  [Algebra (MvPolynomial σ R) S] [Algebra R S] [IsScalarTower R (MvPolynomial σ R) S]
  [IsLocalization.Away (∏ i, X i : MvPolynomial σ R) S]

/-- A permutation of the variables, extended to the Laurent polynomial ring `S`: the
localization of `R[X_σ]` away from the product of all the variables. This is
`TauCeti.localizationRenameEquiv` for the powers of `∏ i, X i`. -/
abbrev laurentRenameEquiv (e : Equiv.Perm σ) : S ≃ₐ[R] S :=
  localizationRenameEquiv (Submonoid.powers (∏ i, X i : MvPolynomial σ R)) S
    (map_renameEquiv_powers_prod_X R) e

variable {R S}

/-- Extended permutations fix the product of all the variables. -/
theorem laurentRenameEquiv_algebraMap_prod_X (e : Equiv.Perm σ) :
    laurentRenameEquiv R S e (algebraMap (MvPolynomial σ R) S (∏ i, X i)) =
      algebraMap (MvPolynomial σ R) S (∏ i, X i) := by
  rw [localizationRenameEquiv_algebraMap, isSymmetric_prod_X σ R e]

/-- On the Laurent ring `TauCeti.LaurentRing R σ`, the extended permutation is the reindexing
`TauCeti.LaurentRing.renameEquiv` of the variables. -/
theorem laurentRenameEquiv_laurentRing (e : Equiv.Perm σ) :
    laurentRenameEquiv R (LaurentRing R σ) e = LaurentRing.renameEquiv R e := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply IsLocalization.algHom_ext (Submonoid.powers (∏ i, X i : MvPolynomial σ R))
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  simp only [AlgHom.comp_apply, Algebra.algHom, IsScalarTower.toAlgHom_apply, AlgEquiv.coe_toAlgHom]
  rw [localizationRenameEquiv_algebraMap]
  simp

/-- **Invariant Laurent polynomials have invariant numerators.** A Laurent polynomial is fixed by a
group `G` of permutations of the variables exactly when it is a `G`-invariant polynomial divided by
a power of the product of all the variables. -/
theorem forall_mem_laurentRenameEquiv_eq_iff_exists {G : Subgroup (Equiv.Perm σ)} {x : S} :
    (∀ g ∈ G, laurentRenameEquiv R S g x = x) ↔
      ∃ n : ℕ, ∃ p ∈ TauCeti.MvPolynomial.permInvariants R G,
        x * algebraMap (MvPolynomial σ R) S (∏ i, X i) ^ n =
          algebraMap (MvPolynomial σ R) S p := by
  constructor
  · intro hx
    obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (∏ i, X i : MvPolynomial σ R) x
    refine ⟨n, p, TauCeti.MvPolynomial.mem_permInvariants.2 fun g hg ↦
      algebraMap_injective_of_isLocalizationAway_prod_X S Finset.univ ?_, hp⟩
    rw [← localizationRenameEquiv_algebraMap (map_renameEquiv_powers_prod_X R), ← hp, map_mul,
      map_pow, laurentRenameEquiv_algebraMap_prod_X, hx g hg]
  · rintro ⟨n, p, hp, hx⟩ g hg
    refine ((IsLocalization.Away.algebraMap_isUnit (∏ i, X i : MvPolynomial σ R)
      (S := S)).pow n).mul_left_injective ?_
    have := congrArg (laurentRenameEquiv R S g) hx
    rwa [map_mul, map_pow, laurentRenameEquiv_algebraMap_prod_X, localizationRenameEquiv_algebraMap,
      TauCeti.MvPolynomial.mem_permInvariants.1 hp g hg, ← hx] at this

variable (σ R S) in
/-- The symmetric Laurent polynomials: the elements of the Laurent polynomial ring `S` fixed by
every permutation of the variables. -/
def symmetricLaurentSubalgebra : Subalgebra R S where
  carrier := {x | ∀ e : Equiv.Perm σ, laurentRenameEquiv R S e x = x}
  mul_mem' {x y} hx hy e := by rw [map_mul, hx e, hy e]
  add_mem' {x y} hx hy e := by rw [map_add, hx e, hy e]
  algebraMap_mem' r e := AlgEquiv.commutes _ r

/-- Membership in the symmetric Laurent polynomials. -/
theorem mem_symmetricLaurentSubalgebra {x : S} :
    x ∈ symmetricLaurentSubalgebra σ R S ↔ ∀ e : Equiv.Perm σ, laurentRenameEquiv R S e x = x :=
  Iff.rfl

/-- A polynomial is a symmetric Laurent polynomial exactly when it is a symmetric polynomial. -/
@[simp]
theorem algebraMap_mem_symmetricLaurentSubalgebra_iff {p : MvPolynomial σ R} :
    algebraMap (MvPolynomial σ R) S p ∈ symmetricLaurentSubalgebra σ R S ↔ p.IsSymmetric := by
  simp only [mem_symmetricLaurentSubalgebra, localizationRenameEquiv_algebraMap,
    (algebraMap_injective_of_isLocalizationAway_prod_X S Finset.univ).eq_iff]
  -- `IsSymmetric` is by definition invariance under every renaming by a permutation.
  rfl

/-- **Symmetric Laurent polynomials have symmetric numerators.** A Laurent polynomial is
symmetric exactly when it is a symmetric polynomial divided by a power of the product of all
the variables. -/
theorem mem_symmetricLaurentSubalgebra_iff_exists {x : S} :
    x ∈ symmetricLaurentSubalgebra σ R S ↔
      ∃ (n : ℕ) (p : MvPolynomial σ R), p.IsSymmetric ∧
        x * algebraMap (MvPolynomial σ R) S (∏ i, X i) ^ n =
          algebraMap (MvPolynomial σ R) S p := by
  rw [mem_symmetricLaurentSubalgebra]
  simpa using forall_mem_laurentRenameEquiv_eq_iff_exists (G := ⊤) (x := x)

/-! ### The symmetric Laurent polynomials as a localization -/

/-- Symmetric polynomials are symmetric Laurent polynomials. -/
instance : Algebra (symmetricSubalgebra σ R) (symmetricLaurentSubalgebra σ R S) :=
  (AlgHom.codRestrict
    ((IsScalarTower.toAlgHom R (MvPolynomial σ R) S).comp (symmetricSubalgebra σ R).val)
    (symmetricLaurentSubalgebra σ R S) fun p ↦
      algebraMap_mem_symmetricLaurentSubalgebra_iff.2 p.property).toRingHom.toAlgebra

/-- The inclusion of symmetric polynomials into symmetric Laurent polynomials is the inclusion
of polynomials into Laurent polynomials. -/
@[simp, norm_cast]
theorem coe_algebraMap_symmetricLaurentSubalgebra (p : symmetricSubalgebra σ R) :
    (algebraMap (symmetricSubalgebra σ R) (symmetricLaurentSubalgebra σ R S) p : S) =
      algebraMap (MvPolynomial σ R) S p :=
  (rfl)

instance : IsScalarTower R (symmetricSubalgebra σ R) (symmetricLaurentSubalgebra σ R S) :=
  IsScalarTower.of_algebraMap_eq fun r ↦ Subtype.ext <| by
    simp [IsScalarTower.algebraMap_apply R (MvPolynomial σ R) S]

/-- **The symmetric Laurent polynomials are the localization of the symmetric polynomials away
from the top elementary symmetric polynomial** `e_N = ∏ i, X i`. -/
instance isLocalization_symmetricLaurentSubalgebra :
    IsLocalization.Away (symmetricEsymm σ R (Fintype.card σ))
      (symmetricLaurentSubalgebra σ R S) := by
  have he : algebraMap (symmetricSubalgebra σ R) (MvPolynomial σ R)
      (symmetricEsymm σ R (Fintype.card σ)) = ∏ i, X i := by
    simp [esymm_card]
  have : IsLocalization.Away (algebraMap (symmetricSubalgebra σ R) (MvPolynomial σ R)
      (symmetricEsymm σ R (Fintype.card σ))) S := by
    rw [he]
    infer_instance
  -- Invariants commute with localization at the invariant element `e_N = ∏ i, X i`.
  refine FixedPoints.isLocalization_of_mem_range_iff (A := MvPolynomial σ R) (S := S)
    (fun e : Equiv.Perm σ ↦ (rename e).toRingHom)
    (fun e ↦ (laurentRenameEquiv R S e).toRingHom)
    (fun e p ↦ localizationRenameEquiv_algebraMap _ e p)
    Subtype.val_injective (fun p ↦ ⟨?_, fun hp ↦ ⟨⟨p, hp⟩, rfl⟩⟩) Subtype.val_injective
    (fun x ↦ ⟨?_, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩) fun p ↦ coe_algebraMap_symmetricLaurentSubalgebra p
  · rintro ⟨q, rfl⟩
    exact q.property
  · rintro ⟨y, rfl⟩
    exact y.property

end Semiring

/-- A Laurent polynomial is symmetric if and only if exchanging any two adjacent variables
fixes it. This is the Laurent analogue of `MvPolynomial.isSymmetric_iff_rename_adjacent_swap_eq`. -/
theorem mem_symmetricLaurentSubalgebra_iff_rename_adjacent_swap_eq {n : ℕ} {R S : Type*}
    [CommSemiring R] [CommSemiring S] [Algebra (MvPolynomial (Fin n) R) S] [Algebra R S]
    [IsScalarTower R (MvPolynomial (Fin n) R) S]
    [IsLocalization.Away (∏ i, X i : MvPolynomial (Fin n) R) S] {p : S} :
    p ∈ symmetricLaurentSubalgebra (Fin n) R S ↔
      ∀ i : Fin (n - 1),
        laurentRenameEquiv R S (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩) p = p := by
  rw [mem_symmetricLaurentSubalgebra]
  constructor
  · exact fun hp i ↦ hp _
  · intro hp w
    have hw := (Equiv.Perm.mclosure_swap_adjacent n).ge (Submonoid.mem_top w)
    induction hw using Submonoid.closure_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      exact hp i
    | one => rw [laurentRenameEquiv, localizationRenameEquiv_one, AlgEquiv.coe_refl, id_eq]
    | mul a b _ _ ha hb =>
      unfold laurentRenameEquiv at ha hb ⊢
      rw [localizationRenameEquiv_mul, AlgEquiv.trans_apply, hb, ha]

/-! ### Symmetric Laurent polynomials in the elementary symmetric polynomials -/

section Ring

variable {σ : Type*} [Fintype σ] {R : Type*} [CommRing R] (S : Type*) [CommSemiring S]
  [Algebra (MvPolynomial σ R) S] [Algebra R S] [IsScalarTower R (MvPolynomial σ R) S]
  [IsLocalization.Away (∏ i, X i : MvPolynomial σ R) S] {n : ℕ}

/-- **Symmetric Laurent polynomials in `N = n + 1` variables are `R[e_1, …, e_n, e_N^{±1}]`.**
The localization of the polynomial ring `R[X_0, …, X_n]` away from its last variable is
isomorphic to the symmetric Laurent polynomials, the variable `X_i` going to the elementary
symmetric polynomial `e_{i+1}`. -/
def symmetricLaurentEquiv (hn : Fintype.card σ = n + 1) :
    Localization.Away (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ≃ₐ[R]
      symmetricLaurentSubalgebra σ R S :=
  IsLocalization.algEquivOfAlgEquiv _ _ (esymmAlgEquiv σ R hn)
    (map_esymmAlgEquiv_powers_X_last hn)

/-- The isomorphism `R[e_1, …, e_n, e_N^{±1}] ≃ R[X_σ^{±1}]^{S_N}` evaluates polynomials at the
elementary symmetric polynomials `e_1, …, e_N`. -/
@[simp]
theorem coe_symmetricLaurentEquiv_algebraMap (hn : Fintype.card σ = n + 1)
    (p : MvPolynomial (Fin (n + 1)) R) :
    (symmetricLaurentEquiv S hn (algebraMap (MvPolynomial (Fin (n + 1)) R)
        (Localization.Away (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R)) p) : S) =
      algebraMap (MvPolynomial σ R) S (aeval (fun i : Fin (n + 1) ↦ esymm σ R (i + 1)) p) := by
  rw [symmetricLaurentEquiv, IsLocalization.algEquivOfAlgEquiv_eq,
    coe_algebraMap_symmetricLaurentSubalgebra, esymmAlgEquiv_apply, esymmAlgHom_apply]

/-- The isomorphism `R[e_1, …, e_n, e_N^{±1}] ≃ R[X_σ^{±1}]^{S_N}` sends the variable `X_i` to the
elementary symmetric polynomial `e_{i+1}`. -/
theorem coe_symmetricLaurentEquiv_algebraMap_X (hn : Fintype.card σ = n + 1) (i : Fin (n + 1)) :
    (symmetricLaurentEquiv S hn (algebraMap (MvPolynomial (Fin (n + 1)) R)
        (Localization.Away (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R)) (X i)) : S) =
      algebraMap (MvPolynomial σ R) S (esymm σ R (i + 1)) := by
  simp

end Ring

end TauCeti
