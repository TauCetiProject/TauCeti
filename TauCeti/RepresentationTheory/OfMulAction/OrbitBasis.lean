/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.OfMulAction
import TauCeti.Algebra.Module.NatInt
import TauCeti.Data.Nat.Cast.IsUnit
import TauCeti.GroupTheory.GroupAction.Orbit.Card

/-!
# Orbit-average bases of permutation invariants

For a group action with finite orbits over a commutative ring `R` in which every orbit size is a
unit, normalized orbit sums form a basis of the invariant subspace of the permutation
representation `Representation.ofMulAction R Γ I`. Neither the acting group nor the index type
need be finite.
This basis is the orbit-sum basis `TauCeti.invariantOrbitSumBasis` rescaled by the ring inverses
of the orbit sizes.
The coordinate of an invariant vector is its constant orbit coefficient times the orbit size.
The corresponding linear map `TauCeti.ofMulActionOrbitProjection` scales each orbit sum by the
ring inverse of its orbit size; when all orbit sizes are units, it is the projection onto the
invariant subspace whose coordinates are the orbit sums of the original coefficients, and every
invariant linear map out of `R[I]` factors through it. For a cyclic action, it agrees with
averaging over any period of the permutation representation whose length is a unit in `R`,
including a nonminimal period.

## Main declarations

* `TauCeti.ofMulActionOrbitBasis`: the basis of normalized orbit sums.
* `TauCeti.ofMulActionOrbitBasis_eq_ringInverse_smul_invariantOrbitSumBasis`: the orbit averages
  are the orbit sums scaled by the ring inverses of the orbit sizes.
* `TauCeti.ofMulActionOrbitProjection`: the orbit-average map into the invariant subspace.
* `TauCeti.ofMulActionOrbitBasis_repr_projection`: projection coordinates as native
  finitely supported orbit sums.
* `TauCeti.apply_ofMulActionOrbitProjection_val`: invariant linear maps out of `R[I]` are unchanged
  by orbit projection.
* `TauCeti.ofMulActionOrbitProjection_eq_average`: the cyclic averaging formula.
-/

public noncomputable section

open MonoidAlgebra MulAction Module Representation

namespace TauCeti

variable {R Γ I : Type*} [CommRing R] [Group Γ] [MulAction Γ I]

section FiniteOrbit

variable [∀ i : I, Finite (orbit Γ i)]

variable (R Γ I) in
/-- The normalized orbit sums form a basis of the invariant subspace of the permutation
representation whenever every orbit is finite and its size is a unit in the coefficient ring.
Neither the acting group nor the index type need be finite. -/
def ofMulActionOrbitBasis
    (hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R)) :
    Basis (orbitRel.Quotient Γ I) R (ofMulAction R Γ I).invariants :=
  (invariantOrbitSumBasis R Γ I).unitsSMul fun O ↦ (hcard O).unit⁻¹

/-- The normalized orbit average of an orbit `O` is the orbit sum of `O` scaled by the ring
inverse of the size of `O`. -/
theorem ofMulActionOrbitBasis_eq_ringInverse_smul_invariantOrbitSumBasis
    {hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R)}
    (O : orbitRel.Quotient Γ I) :
    ofMulActionOrbitBasis R Γ I hcard O =
      Ring.inverse (Nat.card O.orbit : R) • invariantOrbitSumBasis R Γ I O := by
  rw [ofMulActionOrbitBasis, Basis.unitsSMul_apply, Units.smul_def,
    Ring.inverse_of_isUnit (hcard O)]

/-- The orbit coordinate of an invariant vector can be computed at any member of the orbit. -/
theorem ofMulActionOrbitBasis_repr_of_mem
    {hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R)}
    (w : (ofMulAction R Γ I).invariants) (O : orbitRel.Quotient Γ I)
    (i : I) (hi : Quotient.mk (orbitRel Γ I) i = O) :
    (ofMulActionOrbitBasis R Γ I hcard).repr w O = (Nat.card O.orbit : R) * w.val.coeff i := by
  subst hi
  simp [ofMulActionOrbitBasis, invariantOrbitSumBasis_repr_mk w i]

/-- The coordinate of an invariant vector is its coefficient at the chosen orbit representative,
multiplied by the size of that orbit. -/
theorem ofMulActionOrbitBasis_repr
    {hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R)}
    (w : (ofMulAction R Γ I).invariants) (O : orbitRel.Quotient Γ I) :
    (ofMulActionOrbitBasis R Γ I hcard).repr w O =
      (Nat.card O.orbit : R) * w.val.coeff O.out :=
  ofMulActionOrbitBasis_repr_of_mem w O O.out (Quotient.out_eq O)

/-- An orbit-average basis vector has constant coefficient equal to the ring inverse of the orbit
size on its orbit, and zero coefficient elsewhere. -/
@[simp]
theorem ofMulActionOrbitBasis_coeff
    {hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R)}
    (O : orbitRel.Quotient Γ I) (i : I) [Decidable (Quotient.mk (orbitRel Γ I) i = O)] :
    ((ofMulActionOrbitBasis R Γ I hcard O).val).coeff i =
      if Quotient.mk (orbitRel Γ I) i = O then Ring.inverse (Nat.card O.orbit : R) else 0 := by
  rw [ofMulActionOrbitBasis_eq_ringInverse_smul_invariantOrbitSumBasis, Submodule.coe_smul,
    coeff_smul_apply, coeff_invariantOrbitSumBasis]
  by_cases h : Quotient.mk (orbitRel Γ I) i = O <;>
    simp [h, orbitRel.Quotient.mem_orbit]

variable (R Γ I) in
/-- The linear map into the invariant subspace sending each standard basis vector to the orbit
sum of its orbit scaled by the ring inverse of the orbit size. When every orbit size is a unit
in `R`, this is the projection onto the invariant subspace sending each basis vector to the
average of its orbit. -/
def ofMulActionOrbitProjection : R[I] →ₗ[R] (ofMulAction R Γ I).invariants :=
  (MonoidAlgebra.basis I R).constr R fun i ↦
    Ring.inverse (Nat.card (orbit Γ i) : R) •
      invariantOrbitSumBasis R Γ I (Quotient.mk (orbitRel Γ I) i)

/-- The orbit-average map sends a single term to the corresponding multiple of its normalized
orbit sum. -/
@[simp]
theorem ofMulActionOrbitProjection_single (i : I) (r : R) :
    ofMulActionOrbitProjection R Γ I (single i r) =
      (r * Ring.inverse (Nat.card (orbit Γ i) : R)) •
        invariantOrbitSumBasis R Γ I (Quotient.mk (orbitRel Γ I) i) := by
  have h : single i r = r • MonoidAlgebra.basis I R i := by simp
  rw [h, map_smul, ofMulActionOrbitProjection, Basis.constr_basis, smul_smul]

/-- When every orbit size is a unit in `R`, the orbit projection sends a single term to the
corresponding multiple of its orbit-average basis vector. -/
theorem ofMulActionOrbitProjection_single_eq_smul_ofMulActionOrbitBasis
    (hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R)) (i : I) (r : R) :
    ofMulActionOrbitProjection R Γ I (single i r) =
      r • ofMulActionOrbitBasis R Γ I hcard (Quotient.mk (orbitRel Γ I) i) := by
  rw [ofMulActionOrbitProjection_single, ← smul_smul,
    ← orbitRel.Quotient.orbit_mk (G := Γ) i,
    ← ofMulActionOrbitBasis_eq_ringInverse_smul_invariantOrbitSumBasis (hcard := hcard)]

/-- Projection coordinates are the native finitely supported orbit sums of the original
coefficients. -/
theorem ofMulActionOrbitBasis_repr_projection
    {hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R)} (x : R[I]) :
    (ofMulActionOrbitBasis R Γ I hcard).repr (ofMulActionOrbitProjection R Γ I x) =
      x.coeff.mapDomain (Quotient.mk (orbitRel Γ I)) := by
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, Finsupp.mapDomain_add]
  | single i r =>
    simp [ofMulActionOrbitProjection_single_eq_smul_ofMulActionOrbitBasis hcard]

omit [∀ i : I, Finite (orbit Γ i)] in
/-- Averaging a constant vector over a finite orbit recovers that vector when the orbit size is a
unit in `R`. -/
private theorem ringInverse_natCard_orbit_smul_sum_const {M : Type*} [AddCommMonoid M]
    [Module R M] (hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R))
    (i : I) [Fintype (orbit Γ i)] (c : M) :
    Ring.inverse (Nat.card (orbit Γ i) : R) • ∑ _y ∈ (orbit Γ i).toFinset, c = c := by
  have hi : IsUnit (Nat.card (orbit Γ i) : R) := by
    simpa only [orbitRel.Quotient.orbit_mk] using hcard ⟦i⟧
  rw [Finset.sum_const, Set.toFinset_card, ← Nat.card_eq_fintype_card]
  exact Ring.inverse_natCast_smul_nsmul hi c

-- Not `@[simp]`: the hypothesis `hcard` is not in simp normal form (`Nat.card_coe_set_eq`
-- simplifies `Nat.card O.orbit` to `O.orbit.ncard`), so `simpNF` rejects `@[simp]` here.
/-- When every orbit size is a unit in `R`, the orbit projection is the identity on the
invariant subspace. -/
theorem ofMulActionOrbitProjection_invariant
    (hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R))
    (w : (ofMulAction R Γ I).invariants) :
    ofMulActionOrbitProjection R Γ I w.val = w := by
  classical
  have hcomp :
      (ofMulActionOrbitProjection R Γ I).comp (ofMulAction R Γ I).invariants.subtype =
        LinearMap.id := by
    apply (invariantOrbitSumBasis R Γ I).ext
    intro O
    induction O using Quotient.inductionOn with | h i =>
    have : Fintype (orbit Γ i) := Fintype.ofFinite _
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.id_apply,
      invariantOrbitSumBasis_mk_eq_sum, map_sum, ofMulActionOrbitProjection_single, one_mul]
    have hterm (y : I) (hy : y ∈ (orbit Γ i).toFinset) :
        Ring.inverse (Nat.card (orbit Γ y) : R) •
            invariantOrbitSumBasis R Γ I (Quotient.mk (orbitRel Γ I) y) =
          Ring.inverse (Nat.card (orbit Γ i) : R) •
            invariantOrbitSumBasis R Γ I (Quotient.mk (orbitRel Γ I) i) := by
      rw [orbit_eq_iff.2 (Set.mem_toFinset.1 hy), Quotient.sound (Set.mem_toFinset.1 hy)]
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum,
      ringInverse_natCard_orbit_smul_sum_const hcard i]
  exact LinearMap.congr_fun hcomp w

/-- Every `Γ`-invariant linear map out of `R[I]` is unchanged by precomposing with the orbit
projection, provided every orbit size is a unit in `R`. -/
theorem apply_ofMulActionOrbitProjection_val {M : Type*} [AddCommMonoid M] [Module R M]
    (hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R))
    (f : R[I] →ₗ[R] M)
    (hf : ∀ (g : Γ) (i : I), f (single (g • i) 1) = f (single i 1))
    (x : R[I]) :
    f (ofMulActionOrbitProjection R Γ I x).val = f x := by
  classical
  have hav (i : I) :
      f (ofMulActionOrbitBasis R Γ I hcard (Quotient.mk (orbitRel Γ I) i)).val =
        f (single i 1) := by
    have : Fintype (orbit Γ i) := Fintype.ofFinite _
    rw [ofMulActionOrbitBasis_eq_ringInverse_smul_invariantOrbitSumBasis,
      Submodule.coe_smul, orbitRel.Quotient.orbit_mk, invariantOrbitSumBasis_mk_eq_sum,
      map_smul, map_sum]
    have hconst (y : I) (hy : y ∈ (orbit Γ i).toFinset) : f (single y 1) = f (single i 1) := by
      obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (Set.mem_toFinset.1 hy)
      exact hf g i
    rw [Finset.sum_congr rfl hconst, ringInverse_natCard_orbit_smul_sum_const hcard i]
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  | single i r =>
    have hs : single i r = r • single i (1 : R) := by simp
    rw [ofMulActionOrbitProjection_single_eq_smul_ofMulActionOrbitBasis hcard,
      Submodule.coe_smul, map_smul, hs, map_smul, hav i]

/-- For a cyclic action, orbit projection is the average over any period of the permutation
representation whose length is a unit in `R`. The period need not be minimal. -/
theorem ofMulActionOrbitProjection_eq_average (g : Γ)
    (hg : ∀ a, a ∈ Subgroup.zpowers g) (k : ℕ) (hk : IsUnit (k : R))
    (hperiod : (ofMulAction R Γ I g) ^ k = 1) (x : R[I]) :
    (ofMulActionOrbitProjection R Γ I x).val =
      Ring.inverse (k : R) • ∑ r ∈ Finset.range k, ofMulAction R Γ I (g ^ r) x := by
  by_cases hR : Subsingleton R
  · exact Subsingleton.elim _ _
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
  have hfix (i : I) : g ^ k • i = i := by
    apply single_left_injective (R := R) one_ne_zero
    dsimp only
    rw [← ofMulAction_single, map_pow, hperiod, one_apply_eq_self]
  have hcard (O : orbitRel.Quotient Γ I) : IsUnit (Nat.card O.orbit : R) := by
    rw [orbitRel.Quotient.orbit_eq_orbit_out O Quotient.out_eq']
    exact hk.natCast_of_dvd (natCard_orbit_dvd_of_pow_smul hg (hfix O.out))
  let ρ := ofMulAction R Γ I
  have hkx : ρ (g ^ k) x = x := by rw [map_pow, hperiod, one_apply_eq_self]
  have hshift : (∑ r ∈ Finset.range k, ρ (g ^ (r + 1)) x) =
      ∑ r ∈ Finset.range k, ρ (g ^ r) x := by
    apply add_right_cancel (b := x)
    calc
      _ = ∑ r ∈ Finset.range (k + 1), ρ (g ^ r) x := by
        simpa using (Finset.sum_range_succ' (fun r ↦ ρ (g ^ r) x) k).symm
      _ = _ := by rw [Finset.sum_range_succ, hkx]
  let y : R[I] := Ring.inverse (k : R) • ∑ r ∈ Finset.range k, ρ (g ^ r) x
  have hy : y ∈ ρ.invariants := by
    apply (ρ.mem_invariants_iff_of_forall_mem_zpowers g hg y).2
    have hstep (r : ℕ) : ρ g (ρ (g ^ r) x) = ρ (g ^ (r + 1)) x := by
      rw [pow_succ', map_mul, mul_apply_eq_comp]
    dsimp [y]
    rw [map_smul, map_sum]
    simp_rw [hstep]
    rw [hshift]
  have hproj : ofMulActionOrbitProjection R Γ I y = ofMulActionOrbitProjection R Γ I x := by
    apply (ofMulActionOrbitBasis R Γ I hcard).repr.injective
    rw [ofMulActionOrbitBasis_repr_projection, ofMulActionOrbitBasis_repr_projection]
    simp only [y, ρ, coeff_smul, coeff_sum, Finsupp.mapDomain_smul,
      Finsupp.mapDomain_finsetSum, TauCeti.mapDomain_orbitRel_mk_coeff_ofMulAction,
      Finset.sum_const, Finset.card_range]
    exact Ring.inverse_natCast_smul_nsmul hk _
  exact congrArg Subtype.val (hproj.symm.trans (ofMulActionOrbitProjection_invariant hcard ⟨y, hy⟩))

end FiniteOrbit

section Fintype

variable [Fintype I]

/-- An orbit-average basis vector is the normalized sum of its ambient basis vectors. -/
theorem ofMulActionOrbitBasis_eq_sum
    {hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R)}
    (O : orbitRel.Quotient Γ I) [DecidablePred fun i ↦ Quotient.mk (orbitRel Γ I) i = O] :
    (ofMulActionOrbitBasis R Γ I hcard O).val =
      Ring.inverse (Nat.card O.orbit : R) •
        ∑ i ∈ Finset.univ.filter (fun i ↦ Quotient.mk (orbitRel Γ I) i = O), single i 1 := by
  classical
  ext i
  rw [ofMulActionOrbitBasis_coeff]
  simp [coeff_sum, Finsupp.single_apply, eq_comm]

/-- Each projection coordinate is the sum of the original coefficients on that orbit. -/
theorem ofMulActionOrbitBasis_repr_projection_apply
    {hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R)}
    (x : R[I]) (O : orbitRel.Quotient Γ I)
    [DecidablePred fun i ↦ Quotient.mk (orbitRel Γ I) i = O] :
    (ofMulActionOrbitBasis R Γ I hcard).repr (ofMulActionOrbitProjection R Γ I x) O =
      ∑ i ∈ Finset.univ.filter (fun i ↦ Quotient.mk (orbitRel Γ I) i = O), x.coeff i := by
  classical
  rw [ofMulActionOrbitBasis_repr_projection, Finsupp.mapDomain_fintype]
  simp [Finsupp.single_apply, Finset.sum_filter, eq_comm]

end Fintype

end TauCeti
