/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.OfMulAction
public import TauCeti.GroupTheory.GroupAction.Orbit.Card

/-!
# Orbit-average bases of permutation invariants

For a group action on a finite type over a commutative ring `R` in which every orbit size is a
unit, normalized orbit sums form a basis of the invariant subspace of the permutation
representation `Representation.ofMulAction R Γ I`. The acting group need not be finite.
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
* `TauCeti.map_ofMulActionOrbitProjection`: invariant linear maps out of `R[I]` are unchanged by
  orbit projection.
* `TauCeti.ofMulActionOrbitProjection_eq_average`: the cyclic averaging formula.
-/

public noncomputable section

open MonoidAlgebra MulAction Module Representation

namespace TauCeti

variable {R Γ I : Type*} [CommRing R] [Group Γ] [MulAction Γ I]

section Finite

variable [Finite I]

variable (R Γ I) in
/-- The normalized orbit sums form a basis of the invariant subspace of the permutation
representation whenever every orbit size is a unit in the coefficient ring. No finiteness
assumption on the acting group is needed. -/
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
theorem ofMulActionOrbitProjection_single_eq_smul_orbitBasis
    {hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R)} (i : I) (r : R) :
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
  | single i r => simp [ofMulActionOrbitProjection_single_eq_smul_orbitBasis (hcard := hcard)]

end Finite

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
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, Finset.sum_add_distrib]
  | single i r =>
    simp [ofMulActionOrbitProjection_single_eq_smul_orbitBasis (hcard := hcard),
      Finsupp.single_apply, eq_comm]

end Fintype

section FiniteProps

variable [Finite I]

/-- When every orbit size is a unit in `R`, the orbit projection is the identity on the
invariant subspace. -/
theorem ofMulActionOrbitProjection_invariant
    (hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R))
    (w : (ofMulAction R Γ I).invariants) :
    ofMulActionOrbitProjection R Γ I w.val = w := by
  classical
  have := Fintype.ofFinite I
  apply (ofMulActionOrbitBasis R Γ I hcard).repr.injective
  ext O
  rw [ofMulActionOrbitBasis_repr_projection_apply, ofMulActionOrbitBasis_repr]
  have hc (i : I) (hi : Quotient.mk (orbitRel Γ I) i = O) :
      w.val.coeff i = w.val.coeff O.out := by
    have h1 := invariantOrbitSumBasis_repr_mk w i
    have h2 := invariantOrbitSumBasis_repr_mk w O.out
    rw [hi] at h1
    rw [Quotient.out_eq] at h2
    exact h1.symm.trans h2
  calc
    _ = ∑ _i ∈ Finset.univ.filter (fun i ↦ Quotient.mk (orbitRel Γ I) i = O),
        w.val.coeff O.out := Finset.sum_congr rfl fun i hi ↦ hc i (Finset.mem_filter.mp hi).2
    _ = _ := by rw [Finset.sum_const, O.card_filter_quotient_mk, nsmul_eq_mul]

/-- Every `Γ`-invariant linear map out of `R[I]` is unchanged by precomposing with the orbit
projection, provided every orbit size is a unit in `R`. -/
theorem map_ofMulActionOrbitProjection {M : Type*} [AddCommMonoid M] [Module R M]
    (hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R))
    (f : R[I] →ₗ[R] M)
    (hf : ∀ (g : Γ) (i : I), f (single (g • i) 1) = f (single i 1))
    (x : R[I]) :
    f (ofMulActionOrbitProjection R Γ I x).val = f x := by
  classical
  have := Fintype.ofFinite I
  have hconst (i j : I) (hij : Quotient.mk (orbitRel Γ I) i = Quotient.mk (orbitRel Γ I) j) :
      f (single i 1) = f (single j 1) := by
    obtain ⟨g, hg⟩ : ∃ g : Γ, g • j = i := Quotient.exact hij
    simpa only [hg] using hf g j
  have hav (i : I) :
      f (ofMulActionOrbitBasis R Γ I hcard (Quotient.mk (orbitRel Γ I) i)).val =
        f (single i 1) := by
    let O : orbitRel.Quotient Γ I := Quotient.mk (orbitRel Γ I) i
    rw [ofMulActionOrbitBasis_eq_sum]
    simp only [map_smul, map_sum]
    calc
      _ = Ring.inverse (Nat.card O.orbit : R) •
          ∑ _j ∈ Finset.univ.filter (fun j ↦ Quotient.mk (orbitRel Γ I) j = O),
            f (single i 1) := by
        congr 1
        exact Finset.sum_congr rfl fun j hj ↦ hconst j i (Finset.mem_filter.mp hj).2
      _ = _ := by
        rw [Finset.sum_const, O.card_filter_quotient_mk, ← Nat.cast_smul_eq_nsmul R,
          smul_smul, Ring.inverse_mul_cancel _ (hcard O), one_smul]
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  | single i r =>
    have hs : single i r = r • single i (1 : R) := by simp
    rw [ofMulActionOrbitProjection_single_eq_smul_orbitBasis (hcard := hcard),
      Submodule.coe_smul, map_smul, hs, map_smul, hav i]

omit [Finite I] in
/-- If `g` generates `Γ` and `(ofMulAction R Γ I g) ^ k = 1` with `k` a unit in `R`, then every
orbit size divides `k` (when `R` is nontrivial) and is therefore a unit in `R`. -/
private theorem isUnit_natCard_orbit_of_pow_eq_one (g : Γ)
    (hg : ∀ a, a ∈ Subgroup.zpowers g) (k : ℕ) (hk : IsUnit (k : R))
    (hperiod : (ofMulAction R Γ I g) ^ k = 1) (O : orbitRel.Quotient Γ I) :
    IsUnit (Nat.card O.orbit : R) := by
  by_cases hR : Subsingleton R
  · exact isUnit_of_subsingleton _
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
  refine isUnit_of_dvd_unit (Nat.cast_dvd_cast ?_) hk
  have horb : O.orbit = orbit (Subgroup.zpowers g) O.out := by
    rw [orbitRel.Quotient.orbit_eq_orbit_out O Quotient.out_eq']
    ext y
    simp only [mem_orbit_iff]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨⟨a, hg a⟩, ha⟩, fun ⟨⟨a, _⟩, ha⟩ ↦ ⟨a, ha⟩⟩
  rw [horb, natCard_orbit_zpowers]
  apply Function.IsPeriodicPt.minimalPeriod_dvd
  rw [Function.IsPeriodicPt, Function.IsFixedPt]
  have hiter (n : ℕ) : (g • ·)^[n] O.out = g ^ n • O.out := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]
  rw [hiter]
  have hact : single (g ^ k • O.out) (1 : R) = single O.out (1 : R) := by
    rw [← ofMulAction_single, map_pow, hperiod, one_apply_eq_self]
  by_contra hne
  have hcoeff := congrArg (fun v : R[I] ↦ v.coeff O.out) hact
  simp [hne] at hcoeff

/-- For a cyclic action, orbit projection is the average over any period of the permutation
representation whose length is a unit in `R`. The period need not be minimal. -/
theorem ofMulActionOrbitProjection_eq_average (g : Γ)
    (hg : ∀ a, a ∈ Subgroup.zpowers g) (k : ℕ) (hk : IsUnit (k : R))
    (hperiod : (ofMulAction R Γ I g) ^ k = 1) (x : R[I]) :
    (ofMulActionOrbitProjection R Γ I x).val =
      Ring.inverse (k : R) • ∑ r ∈ Finset.range k, ofMulAction R Γ I (g ^ r) x := by
  have hcard : ∀ O : orbitRel.Quotient Γ I, IsUnit (Nat.card O.orbit : R) :=
    isUnit_natCard_orbit_of_pow_eq_one g hg k hk hperiod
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
    rw [← Nat.cast_smul_eq_nsmul R, smul_smul, Ring.inverse_mul_cancel _ hk, one_smul]
  exact congrArg Subtype.val (hproj.symm.trans (ofMulActionOrbitProjection_invariant hcard ⟨y, hy⟩))

end FiniteProps

end TauCeti
