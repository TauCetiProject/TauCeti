/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ExteriorPower
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Enumeration
public import TauCeti.RepresentationTheory.Langlands.LHom.Twist
import TauCeti.LinearAlgebra.ExteriorPower.Determinant
import TauCeti.LinearAlgebra.Matrix.Charpoly.Compound

/-!
# The exterior power L-homomorphisms

The `k`-th exterior power of the standard representation of `GL_n` is a homomorphism
`Λ^k : GL_n → GL_m` for `m = n.choose k`. As the Weil or Galois group acts trivially on the dual
group of a general linear group, it defines an L-homomorphism `(t, w) ↦ (Λ^k t, w)` from the L-group
of `GL_n` to the L-group of `GL_m`. The exterior square transfer from `GL₄` to `GL₆` is the lift
along the case `n = 4` and `k = 2`.

A bijection `e : Set.powersetCard (Fin n) k ≃ Fin m` lists the `k`-element subsets of the `n`
coordinates, which index the basis of the exterior power.

## Main definitions

* `TauCeti.Langlands.LHom.exteriorPower`: the L-homomorphism `Λ^k` from `GL_n` to `GL_m`.

## Main results

* `TauCeti.Langlands.LHom.coe_generalLinearHom_exteriorPower_apply`: its matrix part is the compound
  matrix.
* `TauCeti.Langlands.LHom.isAdmissible_exteriorPower`: it is admissible.
* `TauCeti.Langlands.LHom.exteriorPower_ofSingleton_symm`,
  `TauCeti.Langlands.LHom.exteriorPower_zero`, `TauCeti.Langlands.LHom.exteriorPower_self`: in
  degree `1` it is the identity, in degree `0` it is trivial, in degree `n` it is the determinant.
* `TauCeti.Langlands.LHom.hasCentralWeight_exteriorPower`: it has central weight `k`.
* `TauCeti.Langlands.LHom.isEigenvalueEnumeration_exteriorPower`: the eigenvalues of `Λ^k t`.
* `TauCeti.Langlands.LHom.det_generalLinearHom_exteriorPower_apply`,
  `TauCeti.Langlands.LHom.determinantZPow_comp_exteriorPower`: the determinant of `Λ^k` is
  `det ^ (n - 1).choose (k - 1)` for `k ≠ 0`, on points and as an L-homomorphism.

## References

* A. Borel, *Automorphic L-functions*, §§2 and 15.1.
* H. H. Kim, *Functoriality for the exterior square of GL₄ and the symmetric fourth of GL₂*,
  J. Amer. Math. Soc. 16 (2003), for the transfer from `GL₄` to `GL₆`.
-/

public section

noncomputable section

open CategoryTheory Matrix
open TauCeti.GeneralLinear (coordinateHopfAlgebra exteriorPowerBialgHom)

namespace TauCeti.Langlands.LHom

universe u

variable {E : Type u} [CommRing E] [TopologicalSpace E] {W : Type*} [Group W] [TopologicalSpace W]
  {k m n : ℕ}

variable (E W) in
/-- **The exterior power L-homomorphism** `(t, w) ↦ (Λ^k t, w)` from the L-group of `GL_n` to the
L-group of `GL_m`, where `e` lists the `k`-element subsets of the `n` coordinates. -/
def exteriorPower (e : Set.powersetCard (Fin n) k ≃ Fin m) :
    LHom (1 : W →* Aut (coordinateHopfAlgebra E n)) (1 : W →* Aut (coordinateHopfAlgebra E m)) :=
  ofEquivariant (CommHopfAlgCat.ofHom (exteriorPowerBialgHom E e)) (by simp)

variable (e : Set.powersetCard (Fin n) k ≃ Fin m)

@[simp]
theorem exteriorPower_hom :
    (exteriorPower E W e).hom = CommHopfAlgCat.ofHom (exteriorPowerBialgHom E e) :=
  ofEquivariant_hom ..

@[simp]
theorem exteriorPower_cocycle : (exteriorPower E W e).cocycle = 1 :=
  ofEquivariant_cocycle ..

/-- The pull-back of `Λ^k` along `ι : W' → W` is `Λ^k`. -/
@[simp]
theorem exteriorPower_comap {W' : Type*} [Group W'] [TopologicalSpace W'] (ι : W' →ₜ* W) :
    -- The trivial action of `W` pulls back to the trivial action of `W'` by definition.
    (exteriorPower E W e).comap ι = exteriorPower E W' e :=
  ofEquivariant_comap ..

/-- The exterior power L-homomorphisms are admissible. -/
@[simp]
theorem isAdmissible_exteriorPower {E : Type u} [Field E] [CharZero E] [TopologicalSpace E]
    [IsTopologicalRing E] : (exteriorPower E W e).IsAdmissible :=
  isAdmissible_ofEquivariant ..

/-- The first exterior power, with the singletons listed as the coordinates, is the identity. -/
@[simp]
theorem exteriorPower_ofSingleton_symm :
    exteriorPower E W (Set.powersetCard.ofSingleton (α := Fin n)).symm =
      LHom.id (1 : W →* Aut (coordinateHopfAlgebra E n)) :=
  LHom.ext (by
    rw [exteriorPower_hom, GeneralLinear.exteriorPowerBialgHom_ofSingleton_symm, id_hom]
    exact CommHopfAlgCat.ofHom_id) (by rw [exteriorPower_cocycle, id_cocycle])

/-- The top exterior power is the determinant. -/
theorem exteriorPower_self (e : Set.powersetCard (Fin n) n ≃ Fin 1) :
    exteriorPower E W e = determinantZPow E W n 1 :=
  LHom.ext (by rw [exteriorPower_hom, GeneralLinear.exteriorPowerBialgHom_self,
    determinantZPow_hom, zpow_one]) <| CrossedCocycle.ext fun w ↦ by simp

variable [IsTopologicalRing E]

/-- The zeroth exterior power is the L-homomorphism of the trivial homomorphism `W → GL₁(E)`. -/
theorem exteriorPower_zero (e : Set.powersetCard (Fin n) 0 ≃ Fin m) :
    exteriorPower E W e = ofContinuousMonoidHom n (1 : W →ₜ* GL (Fin m) E) :=
  LHom.ext (by rw [exteriorPower_hom, GeneralLinear.exteriorPowerBialgHom_zero,
    ofContinuousMonoidHom_hom]) <| CrossedCocycle.ext fun w ↦ by simp

/-- **The matrix part of `Λ^k`** sends `(t, w)` to the compound matrix `Λ^k t`. -/
@[simp]
theorem coe_generalLinearHom_exteriorPower_apply (x : GL (Fin n) E × W) :
    ((exteriorPower E W e).generalLinearHom x : Matrix (Fin m) (Fin m) E) =
      reindex e e (x.1.val.compound k) := by
  rw [generalLinearHom_apply_of_cocycle_eq_one _ (exteriorPower_cocycle e), exteriorPower_hom,
    CommHopfAlgCat.hom_ofHom, GeneralLinear.coe_matrixHom_exteriorPowerBialgHom]

/-- **`Λ^k` on diagonal matrices.** The entry at a subset `S` of the image of `diag(d)` is the
product of the `d i` over `i ∈ S`. -/
theorem generalLinearHom_exteriorPower_diagonal (d : Fin n → Eˣ) (w : W) :
    (exteriorPower E W e).generalLinearHom (GeneralLinearGroup.diagonal d, w) =
      GeneralLinearGroup.diagonal fun j ↦ ∏ i ∈ (e.symm j : Finset (Fin n)), d i := by
  refine Units.ext ?_
  rw [coe_generalLinearHom_exteriorPower_apply, GeneralLinearGroup.coe_diagonal_apply,
    GeneralLinearGroup.coe_diagonal_apply, compound_diagonal, reindex_apply,
    submatrix_diagonal_equiv]
  simp [Function.comp_def]

/-- The `k`-th exterior power has central weight `k`. -/
theorem hasCentralWeight_exteriorPower : (exteriorPower E W e).HasCentralWeight k := by
  refine hasCentralWeight_iff.2 fun z ↦ ?_
  have h : GeneralLinearGroup.scalar (Fin n) z = GeneralLinearGroup.diagonal fun _ ↦ z :=
    Units.ext (by simp)
  rw [h, generalLinearHom_exteriorPower_diagonal]
  refine Units.ext ?_
  simp [diagonal_pow, Pi.pow_def]

/-- **The determinant of `Λ^k` on points** is `det ^ (n - 1).choose (k - 1)` for `k ≠ 0`. -/
theorem det_generalLinearHom_exteriorPower_apply (hk : k ≠ 0) (x : GL (Fin n) E × W) :
    GeneralLinearGroup.det ((exteriorPower E W e).generalLinearHom x) =
      GeneralLinearGroup.det x.1 ^ (n - 1).choose (k - 1) :=
  Units.ext <| by
    simp [GeneralLinearGroup.val_det_apply, det_compound _ (Nat.pos_of_ne_zero hk)]

/-- **The determinant of `Λ^k` as an L-homomorphism**: for `k ≠ 0`, `Λ^k` followed by `det ^ j` is
`det ^ ((n - 1).choose (k - 1) * j)`. -/
theorem determinantZPow_comp_exteriorPower (hk : k ≠ 0) (j : ℤ) :
    (determinantZPow E W m j).comp (exteriorPower E W e) =
      determinantZPow E W n ((n - 1).choose (k - 1) * j) := by
  refine LHom.ext ?_ (CrossedCocycle.ext fun w ↦ by simp [-BialgHom.mapDomain_apply])
  rw [comp_hom, determinantZPow_hom, determinantZPow_hom, exteriorPower_hom,
    ← CommHopfAlgCat.ofHom_comp, GeneralLinear.comp_coordinateBialgHomOfGroupLike, map_zpow,
    GeneralLinear.mapGroupLike_exteriorPowerBialgHom_determinantGroupLike _ _ hk, _root_.zpow_mul,
    zpow_natCast]

/-- **The eigenvalues of `Λ^k t`.** If the `α i` are the eigenvalues of `t`, with multiplicity, then
those of `Λ^k t` are the products of the `α i` over the `k`-element subsets of the indices. -/
theorem isEigenvalueEnumeration_exteriorPower [IsDomain E] {t : GL (Fin n) E} {α : Fin n → E}
    (h : t.val.IsEigenvalueEnumeration α) (w : W) :
    ((exteriorPower E W e).generalLinearHom (t, w)).val.IsEigenvalueEnumeration
      fun j ↦ ∏ i ∈ (e.symm j : Finset (Fin n)), α i := by
  rw [coe_generalLinearHom_exteriorPower_apply, isEigenvalueEnumeration_reindex_iff]
  simpa [Function.comp_def] using h.compound k

end TauCeti.Langlands.LHom
