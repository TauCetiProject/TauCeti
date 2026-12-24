/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Pi.External
public import TauCeti.RepresentationTheory.SymmetricAlgebra.BasicInvariants.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import TauCeti.Algebra.CharP.Two
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.SymmetricAlgebra.BasicInvariants.Degrees
import TauCeti.RepresentationTheory.SymmetricAlgebra.BasicInvariants.Diagonal

/-!
# Basic invariants of the sign changes of coordinates

Let `σ` be finite and let the group `σ → ℤˣ` act on `K^σ` by changing the signs of the coordinates.
If `2 ≠ 0` in the domain `K`, the squares of the coordinates are basic invariants. The degree `2`
occurs once for each coordinate, and the set of degrees would not remember their number. In
characteristic two, over any commutative ring, the sign changes act trivially and the coordinates
themselves are basic invariants.

## Main results

* `Representation.exists_isBasicInvariants_signChanges_dual`: the squares of the coordinates are
  basic invariants if `2 ≠ 0`.
* `Representation.IsBasicInvariants.map_univ_eq_replicate_signChanges_dual`: the multiset of degrees
  of any system of basic invariants if `2 ≠ 0`.
* `Representation.signChanges_eq_trivial` and
  `Representation.exists_isBasicInvariants_signChanges_dual_of_charP_two`: in characteristic two the
  action is trivial, and the coordinates are basic invariants.
-/

public section

open MvPolynomial TauCeti.SymmetricAlgebra

namespace Representation

variable {K σ : Type*} [CommRing K]

/-- **Sign changes of the coordinates.** Let `2 ≠ 0` in the domain `K`, and let the group `σ → ℤˣ`
act on `K^σ` by `(ε • v) i = ε i • v i`. The squares `(x i) ^ 2` of the coordinates are a system of
basic invariants, all of degree `2`. -/
theorem exists_isBasicInvariants_signChanges_dual [NoZeroDivisors K] [NeZero (2 : K)] [Finite σ] :
    ∃ f : σ → (externalPi fun _ : σ ↦ ofDistribMulAction K ℤˣ K).dual.symmetricAlgebraInvariants,
      (∀ i, (f i : SymmetricAlgebra K (Module.Dual K (σ → K))) =
        SymmetricAlgebra.ι K _ (LinearMap.proj i) ^ 2) ∧
      (externalPi fun _ : σ ↦ ofDistribMulAction K ℤˣ K).dual.IsBasicInvariants f fun _ ↦ 2 := by
  -- The sign character `ℤˣ →* Kˣ` has order two.
  have h : orderOf (Units.map (Int.castRingHom K : ℤ →* K)) = 2 := by
    refine orderOf_eq_prime (MonoidHom.ext fun u ↦ ?_) fun h ↦ two_ne_zero (α := K) ?_
    · rw [pow_apply, ← map_pow, Int.units_sq, map_one, one_apply]
    · exact ((Int.unitsMap_castRingHom_eq_one_iff (-1)).1 (DFunLike.congr_fun h (-1))).resolve_left
        (by decide)
  rw [← ofLinearCharacter_unitsMap_intCastRingHom]
  simpa only [h] using
    exists_isBasicInvariants_externalPi_ofLinearCharacter_dual (σ := σ)
      (χ := fun _ ↦ Units.map (Int.castRingHom K : ℤ →* K)) fun _ ↦
        orderOf_pos_iff.1 (h.symm ▸ two_pos)

/-- **The degrees of the sign changes.** If `2 ≠ 0` in the domain `K`, every system of basic
invariants of the sign changes of the coordinates of `K^σ` has as many members as there are
coordinates, all of degree `2`. -/
theorem IsBasicInvariants.map_univ_eq_replicate_signChanges_dual [NoZeroDivisors K]
    [NeZero (2 : K)] [Fintype σ] {ι : Type*} [Fintype ι]
    {f : ι → (externalPi fun _ : σ ↦ ofDistribMulAction K ℤˣ K).dual.symmetricAlgebraInvariants}
    {d : ι → ℕ}
    (h : (externalPi fun _ : σ ↦ ofDistribMulAction K ℤˣ K).dual.IsBasicInvariants f d) :
    Finset.univ.val.map d = Multiset.replicate (Fintype.card σ) 2 := by
  have := NeZero.nontrivial (2 : K)
  obtain ⟨f', -, h'⟩ := exists_isBasicInvariants_signChanges_dual (K := K) (σ := σ)
  rw [h.map_univ_eq h', Multiset.map_const', Finset.card_val, Finset.card_univ]

/-- In characteristic two the sign changes of the coordinates act trivially. -/
theorem signChanges_eq_trivial [CharP K 2] :
    (externalPi fun _ : σ ↦ ofDistribMulAction K ℤˣ K) = trivial K (σ → ℤˣ) (σ → K) := by
  ext ε v i
  simp [Int.units_smul_eq_cast_mul]

/-- **Sign changes in characteristic two.** The coordinates of `K^σ` themselves are a system of
basic invariants of the sign changes, of degree `1`. -/
theorem exists_isBasicInvariants_signChanges_dual_of_charP_two [CharP K 2] [Finite σ] :
    ∃ f : σ → (externalPi fun _ : σ ↦ ofDistribMulAction K ℤˣ K).dual.symmetricAlgebraInvariants,
      (∀ i, (f i : SymmetricAlgebra K (Module.Dual K (σ → K))) =
        SymmetricAlgebra.ι K _ (LinearMap.proj i)) ∧
      (externalPi fun _ : σ ↦ ofDistribMulAction K ℤˣ K).dual.IsBasicInvariants f fun _ ↦ 1 := by
  classical
  rw [signChanges_eq_trivial]
  -- The action on polynomial functions is trivial too, so every polynomial function is invariant.
  have htop : (⊤ : Subalgebra K (SymmetricAlgebra K (Module.Dual K (σ → K)))) =
      (trivial K (σ → ℤˣ) (σ → K)).dual.symmetricAlgebraInvariants := by
    refine (eq_top_iff.2 fun p _ ↦ (mem_symmetricAlgebraInvariants _ p).2 fun g ↦ ?_).symm
    have hg : (trivial K (σ → ℤˣ) (σ → K)).dual g = LinearMap.id :=
      LinearMap.ext fun ℓ ↦ LinearMap.ext fun v ↦ by
        rw [dual_apply_apply, isTrivial_apply, LinearMap.id_apply]
    rw [symmetricAlgebra_apply, hg, SymmetricAlgebra.map_id, AlgHom.id_apply]
  let e := (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K σ).dualBasis).symm.trans <|
    Subalgebra.topEquiv.symm.trans (Subalgebra.equivOfEq _ _ htop)
  have he (i : σ) : (e (X i) : SymmetricAlgebra K (Module.Dual K (σ → K))) =
      SymmetricAlgebra.ι K _ (LinearMap.proj i) := by
    have hb : (Pi.basisFun K σ).dualBasis i = LinearMap.proj i := by
      ext
      simp
    simp [e, hb]
  exact ⟨fun i ↦ e (X i), he, e.isBasicInvariants fun i ↦ he i ▸ ι_mem_homogeneousSubmodule K _ _⟩

end Representation
