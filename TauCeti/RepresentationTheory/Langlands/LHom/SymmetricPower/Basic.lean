/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SymmetricPower
public import TauCeti.RepresentationTheory.Langlands.LHom.GeneralLinear

/-!
# The symmetric power L-homomorphisms

The `k`-th symmetric power of the standard representation of `GL_n` is a homomorphism
`Sym^k : GL_n → GL_m` for `m = #(Sym (Fin n) k)`. As the Weil or Galois group acts trivially on the
dual group of a general linear group, it defines an L-homomorphism `(t, w) ↦ (Sym^k t, w)` from the
L-group of `GL_n` to the L-group of `GL_m`. It is along these L-homomorphisms, for `n = 2`, that the
symmetric power lifts of automorphic representations of `GL₂` are formed.

A bijection `e : Sym (Fin n) k ≃ Fin m` lists the monomials of degree `k` in `n` variables. For
`n = 2` we fix the order `x ^ k, x ^ (k - 1) y, …, y ^ k`. Then `Sym^k` sends `diag(a, b)` to
`diag(a ^ k, a ^ (k - 1) b, …, b ^ k)`.

## Main definitions

* `TauCeti.Langlands.LHom.symmetricPower`: the L-homomorphism `Sym^k` from `GL_n` to `GL_m`.
* `TauCeti.Langlands.LHom.symmetricPowerFinTwo`: the L-homomorphism `Sym^k` from `GL₂` to
  `GL_{k + 1}`.

## Main results

* `TauCeti.Langlands.LHom.coe_generalLinearHom_symmetricPower_apply`: its matrix part.
* `TauCeti.Langlands.LHom.isAdmissible_symmetricPower`: it is admissible.
* `TauCeti.Langlands.LHom.symmetricPower_oneEquiv_symm`,
  `TauCeti.Langlands.LHom.symmetricPowerFinTwo_one`,
  `TauCeti.Langlands.LHom.symmetricPower_zero`: in degree `1` it is the identity, in degree `0` it
  is trivial.
* `TauCeti.Langlands.LHom.isEigenvalueEnumeration_symmetricPower`,
  `TauCeti.Langlands.LHom.isEigenvalueEnumeration_symmetricPowerFinTwo`: the eigenvalues of
  `Sym^k t`.
* `TauCeti.Langlands.LHom.det_generalLinearHom_symmetricPower_apply`,
  `TauCeti.Langlands.LHom.determinantZPow_comp_symmetricPower`: the determinant of `Sym^k` is
  `det ^ (n + k - 1).choose n`, on points and as an L-homomorphism.

## References

* A. Borel, *Automorphic L-functions*, §§2 and 15.1.
* R. P. Langlands, *Problems in the theory of automorphic forms*.
-/

public section

noncomputable section

open CategoryTheory Matrix
open TauCeti.GeneralLinear (coordinateHopfAlgebra symmetricPowerBialgHom)

namespace TauCeti.Langlands.LHom

universe u

variable {E : Type u} [CommRing E] [TopologicalSpace E] {W : Type*} [Group W] [TopologicalSpace W]
  {k m n : ℕ}

variable (E W) in
/-- **The symmetric power L-homomorphism** `(t, w) ↦ (Sym^k t, w)` from the L-group of `GL_n` to the
L-group of `GL_m`, where `e` lists the monomials of degree `k` in `n` variables. -/
def symmetricPower (e : Sym (Fin n) k ≃ Fin m) :
    LHom (1 : W →* Aut (coordinateHopfAlgebra E n)) (1 : W →* Aut (coordinateHopfAlgebra E m)) :=
  ofEquivariant (CommHopfAlgCat.ofHom (symmetricPowerBialgHom E e)) (by simp)

variable (E W) in
/-- **The symmetric power L-homomorphism of `GL₂`** from the L-group of `GL₂` to the L-group of
`GL_{k + 1}`. The monomials are listed as `x ^ k, x ^ (k - 1) y, …, y ^ k`. -/
abbrev symmetricPowerFinTwo (k : ℕ) :
    LHom (1 : W →* Aut (coordinateHopfAlgebra E 2))
      (1 : W →* Aut (coordinateHopfAlgebra E (k + 1))) :=
  symmetricPower E W ((symFinTwoEquiv k).trans Fin.revPerm)

variable (e : Sym (Fin n) k ≃ Fin m)

@[simp]
theorem symmetricPower_hom :
    (symmetricPower E W e).hom = CommHopfAlgCat.ofHom (symmetricPowerBialgHom E e) :=
  ofEquivariant_hom ..

@[simp]
theorem symmetricPower_cocycle : (symmetricPower E W e).cocycle = 1 :=
  ofEquivariant_cocycle ..

/-- The pull-back of `Sym^k` along `ι : W' → W` is `Sym^k`. -/
@[simp]
theorem symmetricPower_comap {W' : Type*} [Group W'] [TopologicalSpace W'] (ι : W' →ₜ* W) :
    -- The trivial action of `W` pulls back to the trivial action of `W'` by definition.
    (symmetricPower E W e).comap ι = symmetricPower E W' e :=
  ofEquivariant_comap ..

/-- The symmetric power L-homomorphisms are admissible. -/
@[simp]
theorem isAdmissible_symmetricPower {E : Type u} [Field E] [CharZero E] [TopologicalSpace E]
    [IsTopologicalRing E] : (symmetricPower E W e).IsAdmissible :=
  isAdmissible_ofEquivariant ..

/-- The first symmetric power, with the monomials of degree one listed as the coordinates, is the
identity. -/
@[simp]
theorem symmetricPower_oneEquiv_symm :
    symmetricPower E W (Sym.oneEquiv.symm : Sym (Fin n) 1 ≃ Fin n) =
      LHom.id (1 : W →* Aut (coordinateHopfAlgebra E n)) :=
  LHom.ext (by
    rw [symmetricPower_hom, GeneralLinear.symmetricPowerBialgHom_oneEquiv_symm, id_hom]
    exact CommHopfAlgCat.ofHom_id) (by rw [symmetricPower_cocycle, id_cocycle])

/-- The first symmetric power of the standard representation of `GL₂` is the identity. -/
@[simp]
theorem symmetricPowerFinTwo_one :
    symmetricPowerFinTwo E W 1 = LHom.id (1 : W →* Aut (coordinateHopfAlgebra E 2)) := by
  rw [symmetricPowerFinTwo, symFinTwoEquiv_one_trans_revPerm, symmetricPower_oneEquiv_symm]

variable [IsTopologicalRing E]

/-- The zeroth symmetric power is the L-homomorphism of the trivial homomorphism
`W → GL₁(E)`. -/
theorem symmetricPower_zero (e : Sym (Fin n) 0 ≃ Fin m) :
    symmetricPower E W e = ofContinuousMonoidHom n (1 : W →ₜ* GL (Fin m) E) :=
  LHom.ext (by rw [symmetricPower_hom, GeneralLinear.symmetricPowerBialgHom_zero,
    ofContinuousMonoidHom_hom]) <| CrossedCocycle.ext fun w ↦ by simp

/-- **The matrix part of `Sym^k`** is `(t, w) ↦ Sym^k t`. -/
@[simp]
theorem coe_generalLinearHom_symmetricPower_apply (x : GL (Fin n) E × W) :
    ((symmetricPower E W e).generalLinearHom x : Matrix (Fin m) (Fin m) E) =
      reindex e e (x.1.val.symmetricPower k) := by
  rw [generalLinearHom_apply_of_cocycle_eq_one _ (symmetricPower_cocycle e), symmetricPower_hom,
    CommHopfAlgCat.hom_ofHom, GeneralLinear.coe_matrixHom_symmetricPowerBialgHom]

/-- **`Sym^k` on diagonal matrices.** The entry at a monomial `s` of the image of `diag(d)` is the
product of the `d i` over `i ∈ s`. -/
theorem generalLinearHom_symmetricPower_diagonal (d : Fin n → Eˣ) (w : W) :
    (symmetricPower E W e).generalLinearHom (GeneralLinearGroup.diagonal d, w) =
      GeneralLinearGroup.diagonal fun j ↦ ((e.symm j : Multiset (Fin n)).map d).prod := by
  refine Units.ext ?_
  rw [coe_generalLinearHom_symmetricPower_apply, GeneralLinearGroup.coe_diagonal_apply,
    GeneralLinearGroup.coe_diagonal_apply, symmetricPower_diagonal, reindex_apply,
    submatrix_diagonal_equiv]
  refine congrArg _ (funext fun j ↦ ?_)
  simpa [Multiset.map_map, Function.comp_def] using
    (map_multiset_prod (Units.coeHom E) ((e.symm j : Multiset (Fin n)).map d)).symm

/-- **`Sym^k` on diagonal matrices of size two** is
`diag(a, b) ↦ diag(a ^ k, a ^ (k - 1) b, …, b ^ k)`. -/
theorem generalLinearHom_symmetricPowerFinTwo_diagonal (d : Fin 2 → Eˣ) (w : W) :
    (symmetricPowerFinTwo E W k).generalLinearHom (GeneralLinearGroup.diagonal d, w) =
      GeneralLinearGroup.diagonal fun j : Fin (k + 1) ↦ d 0 ^ (k - j : ℕ) * d 1 ^ (j : ℕ) := by
  rw [generalLinearHom_symmetricPower_diagonal]
  exact congrArg _ (funext fun j ↦ prod_map_symFinTwoEquiv_trans_revPerm_symm d j)

/-- **The determinant of `Sym^k` on points** is `det ^ (n + k - 1).choose n`. -/
@[simp]
theorem det_generalLinearHom_symmetricPower_apply (x : GL (Fin n) E × W) :
    GeneralLinearGroup.det ((symmetricPower E W e).generalLinearHom x) =
      GeneralLinearGroup.det x.1 ^ (n + k - 1).choose n :=
  Units.ext <| by simp [GeneralLinearGroup.val_det_apply]

/-- **The determinant of `Sym^k` as an L-homomorphism**: `Sym^k` followed by `det ^ j` is
`det ^ ((n + k - 1).choose n * j)`. For `n = 2` the binomial coefficient is `k (k + 1) / 2`. -/
@[simp]
theorem determinantZPow_comp_symmetricPower (j : ℤ) :
    (determinantZPow E W m j).comp (symmetricPower E W e) =
      determinantZPow E W n ((n + k - 1).choose n * j) := by
  refine LHom.ext ?_ (CrossedCocycle.ext fun w ↦ by simp [-BialgHom.mapDomain_apply])
  rw [comp_hom, determinantZPow_hom, determinantZPow_hom, symmetricPower_hom,
    ← CommHopfAlgCat.ofHom_comp, GeneralLinear.comp_coordinateBialgHomOfGroupLike, map_zpow,
    GeneralLinear.mapGroupLike_symmetricPowerBialgHom_determinantGroupLike, _root_.zpow_mul,
    zpow_natCast]

section IsDomain

variable [IsDomain E]

/-- **The eigenvalues of `Sym^k t`.** If the `α i` are the eigenvalues of `t`, with multiplicity,
then those of `Sym^k t` are the products of the `α i` over the monomials of degree `k`. -/
theorem isEigenvalueEnumeration_symmetricPower {t : GL (Fin n) E} {α : Fin n → E}
    (h : t.val.IsEigenvalueEnumeration α) (w : W) :
    ((symmetricPower E W e).generalLinearHom (t, w)).val.IsEigenvalueEnumeration
      fun j ↦ ((e.symm j : Multiset (Fin n)).map α).prod := by
  rw [coe_generalLinearHom_symmetricPower_apply, isEigenvalueEnumeration_reindex_iff]
  simpa [Function.comp_def] using h.symmetricPower k

/-- **The eigenvalues of `Sym^k t` for `t ∈ GL₂`** with eigenvalues `α 0` and `α 1` are
`α 0 ^ (k - j) * α 1 ^ j` for `0 ≤ j ≤ k`. -/
theorem isEigenvalueEnumeration_symmetricPowerFinTwo {t : GL (Fin 2) E} {α : Fin 2 → E}
    (h : t.val.IsEigenvalueEnumeration α) (w : W) :
    ((symmetricPowerFinTwo E W k).generalLinearHom (t, w)).val.IsEigenvalueEnumeration
      fun j ↦ α 0 ^ (k - j : ℕ) * α 1 ^ (j : ℕ) := by
  have h := isEigenvalueEnumeration_symmetricPower ((symFinTwoEquiv k).trans Fin.revPerm) h w
  rwa [funext fun j ↦ prod_map_symFinTwoEquiv_trans_revPerm_symm α j] at h

end IsDomain

end TauCeti.Langlands.LHom
