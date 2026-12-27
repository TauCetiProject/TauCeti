/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.Kaehler.Basic

/-!
# Derivations dual to a basis of Kähler differentials

Let `A` be a commutative `R`-algebra. A derivation of `A` into an `A`-module is determined by its
values on any family `s` whose differentials `ds_i` span `Ω[A⁄R]`
(`Derivation.ext_of_span_kaehlerD_eq_top`), just as it is determined by its values on generators
of `A` as an algebra (`Derivation.ext_of_adjoin_eq_top`). The second criterion does not apply to
étale coordinates: for the coordinate `x` on `𝔽_p(x)` over `𝔽_p`, the differential `dx` spans
`Ω`, but `x` does not generate `𝔽_p(x)` as an algebra.

For a basis `b` of `Ω[A⁄R]`, the derivation dual to `b i` is the `i`-th coordinate of the
universal differential, `∂_i = b.dualDerivation i`. When the basis consists of exact
differentials `b i = ds_i`, the `∂_i` are the partial derivatives in the coordinates `s_i`:
`∂_i s_j = δ_ij`, they commute pairwise, and every derivation `D` of `A` is the finite
combination `D = ∑ i, D (s i) • ∂_i` when the coordinates are finite in number.

## Main declarations

* `Derivation.ext_of_span_kaehlerD_eq_top`: derivations agreeing on a family whose differentials
  span `Ω[A⁄R]` are equal.
* `Module.Basis.dualDerivation`: the derivation dual to an element of a basis of `Ω[A⁄R]`.
* `Module.Basis.liftKaehlerDifferential_dualDerivation`: the linear form on `Ω[A⁄R]` that
  `b.dualDerivation i` induces is the `i`-th coordinate.
* `KaehlerDifferential.exists_basis_D`: over a field `k`, `Ω[k⁄R]` has a basis of exact
  differentials.
* `Module.Basis.lie_dualDerivation_eq_zero`: the derivations dual to a basis of exact
  differentials commute; `Module.Basis.pairwise_commute_dualDerivation` is the same statement for
  the underlying endomorphisms.
* `Module.Basis.sum_liftKaehlerDifferential_smul_dualDerivation`: a derivation of `A` is a
  combination of the derivations dual to a finite basis.
* `Module.Basis.sum_smul_dualDerivation`, `Module.Basis.sum_dualDerivation_smul`: for a basis of
  exact differentials, the coefficients are the values of the derivation on the coordinates;
  conversely a combination `∑ i, c i • ∂_i` takes the value `c j` at `s_j`
  (`Module.Basis.sum_smul_dualDerivation_apply_of_kaehlerD_eq`).

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem: applications of a result of
  Turrittin*, Publ. Math. IHÉS **39** (1970), 175--232, (5.4.3)--(5.4.4).
-/

public section

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

namespace Derivation

/-- A derivation is determined by its values on a set whose differentials span `Ω[A⁄R]`. -/
theorem ext_of_span_kaehlerD_eq_top {M : Type*} [AddCommGroup M] [Module A M] [Module R M]
    [IsScalarTower R A M] {D₁ D₂ : Derivation R A M} (s : Set A)
    (hs : Submodule.span A (KaehlerDifferential.D R A '' s) = ⊤) (h : Set.EqOn D₁ D₂ s) :
    D₁ = D₂ := by
  have hlift : D₁.liftKaehlerDifferential = D₂.liftKaehlerDifferential := by
    refine LinearMap.ext_on hs ?_
    rintro _ ⟨a, ha, rfl⟩
    rw [liftKaehlerDifferential_comp_D, liftKaehlerDifferential_comp_D, h ha]
  rw [← D₁.liftKaehlerDifferential_comp, ← D₂.liftKaehlerDifferential_comp, hlift]

end Derivation

namespace Module.Basis

variable {ι : Type*}

/-- The derivation dual to the `i`-th element of a basis `b` of `Ω[A⁄R]`: the `i`-th coordinate,
with respect to `b`, of the universal differential. -/
noncomputable def dualDerivation (b : Basis ι A Ω[A⁄R]) (i : ι) : Derivation R A A :=
  (b.coord i).compDer (KaehlerDifferential.D R A)

/-- The derivation dual to `b i` sends `a` to the `i`-th coordinate of `da`. -/
@[simp]
theorem dualDerivation_apply (b : Basis ι A Ω[A⁄R]) (i : ι) (a : A) :
    b.dualDerivation i a = b.repr (KaehlerDifferential.D R A a) i := by
  simp [dualDerivation]

/-- The linear form on `Ω[A⁄R]` induced by the derivation dual to `b i` is the `i`-th
coordinate. -/
@[simp]
theorem liftKaehlerDifferential_dualDerivation (b : Basis ι A Ω[A⁄R]) (i : ι) :
    (b.dualDerivation i).liftKaehlerDifferential = b.coord i :=
  Derivation.liftKaehlerDifferential_unique _ _ (Derivation.liftKaehlerDifferential_comp _)

/-- For a finite basis `b` of `Ω[A⁄R]`, every derivation `D` of `A` is the combination of the dual
derivations whose coefficients are the values at the `b i` of the linear form induced by `D`. -/
theorem sum_liftKaehlerDifferential_smul_dualDerivation [Fintype ι] (b : Basis ι A Ω[A⁄R])
    (D : Derivation R A A) : ∑ i, D.liftKaehlerDifferential (b i) • b.dualDerivation i = D := by
  ext a
  have h : D.liftKaehlerDifferential (∑ i, b.repr (KaehlerDifferential.D R A a) i • b i) = D a := by
    rw [b.sum_repr, Derivation.liftKaehlerDifferential_comp_D]
  simp only [map_sum, map_smul, smul_eq_mul] at h
  simp only [sum_apply, smul_apply, smul_eq_mul, dualDerivation_apply]
  exact (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _).trans h

variable {b : Basis ι A Ω[A⁄R]} {s : ι → A}

/-- If `b` is the basis `ds_i` of exact differentials, `∂_i s_j = δ_ij`. -/
theorem dualDerivation_apply_of_kaehlerD_eq [DecidableEq ι]
    (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i) (i j : ι) :
    b.dualDerivation i (s j) = if j = i then 1 else 0 := by
  simp [hs, Finsupp.single_apply, eq_comm]

/-- If `b` is the basis `ds_i` of exact differentials, `∂_i s_i = 1`. -/
theorem dualDerivation_apply_self_of_kaehlerD_eq
    (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i) (i : ι) : b.dualDerivation i (s i) = 1 := by
  simp [hs]

/-- If `b` is the basis `ds_i` of exact differentials, `∂_i s_j = 0` for `i ≠ j`. -/
theorem pairwise_dualDerivation_apply_eq_zero
    (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i) :
    Pairwise fun i j ↦ b.dualDerivation i (s j) = 0 := fun i j h ↦ by
  simp [hs, h.symm]

/-- If `b` is the basis `ds_i` of exact differentials, a derivation `∂_i` dual to `b` kills the
value at `s_k` of any derivation `∂_j` dual to `b`, which is `0` or `1`. -/
theorem dualDerivation_apply_dualDerivation_apply_of_kaehlerD_eq
    (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i) (i j k : ι) :
    b.dualDerivation i (b.dualDerivation j (s k)) = 0 := by
  classical
  rw [dualDerivation_apply_of_kaehlerD_eq hs]
  split_ifs <;> simp

/-- If `b` is the basis `ds_i` of exact differentials, a derivation into an `A`-module is
determined by its values on the `s_i`. -/
theorem _root_.Derivation.ext_of_kaehlerD_eq_basis {M : Type*} [AddCommGroup M] [Module A M]
    [Module R M] [IsScalarTower R A M] (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i)
    {D₁ D₂ : Derivation R A M} (h : ∀ i, D₁ (s i) = D₂ (s i)) : D₁ = D₂ := by
  refine Derivation.ext_of_span_kaehlerD_eq_top (Set.range s) ?_ ?_
  · rw [← Set.range_comp, Function.comp_def]
    simp only [hs]
    exact b.span_eq
  · rintro _ ⟨i, rfl⟩
    exact h i

/-- **Coordinate derivations commute.** If `b` is the basis `ds_i` of exact differentials, the
dual derivations `∂_i` commute pairwise: `⁅∂_i, ∂_j⁆ = 0`. -/
theorem lie_dualDerivation_eq_zero (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i) (i j : ι) :
    ⁅b.dualDerivation i, b.dualDerivation j⁆ = 0 :=
  Derivation.ext_of_kaehlerD_eq_basis hs fun k ↦ by
    simp only [Derivation.commutator_apply,
      dualDerivation_apply_dualDerivation_apply_of_kaehlerD_eq hs, sub_self,
      zero_apply]

/-- If `b` is the basis `ds_i` of exact differentials, the dual derivations commute pairwise as
endomorphisms. -/
theorem pairwise_commute_dualDerivation (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i) :
    Pairwise fun i j ↦
      Commute (b.dualDerivation i : Module.End R A) (b.dualDerivation j) := fun i j _ ↦
  commute_iff_lie_eq.2 <| by
    rw [← Derivation.commutator_coe_linear_map, lie_dualDerivation_eq_zero hs,
      Derivation.coe_zero_linearMap]

/-- **A derivation in coordinates.** If `b` is a finite basis `ds_i` of exact differentials,
every derivation `D` of `A` into an `A`-module satisfies `D a = ∑ i, ∂_i a • D (s i)`. -/
theorem sum_dualDerivation_smul [Fintype ι] {M : Type*} [AddCommGroup M] [Module A M]
    [Module R M] [IsScalarTower R A M] (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i)
    (D : Derivation R A M) (a : A) : ∑ i, b.dualDerivation i a • D (s i) = D a := by
  have h := congrArg D.liftKaehlerDifferential (b.sum_repr (KaehlerDifferential.D R A a))
  simpa [map_sum, ← hs] using h

/-- If `b` is a finite basis `ds_i` of exact differentials, the combination `∑ i, c i • ∂_i` of
the dual derivations takes the value `c j` at `s_j`. -/
theorem sum_smul_dualDerivation_apply_of_kaehlerD_eq [Fintype ι]
    (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i) (c : ι → A) (j : ι) :
    (∑ i, c i • b.dualDerivation i) (s j) = c j := by
  classical
  simp [dualDerivation_apply_of_kaehlerD_eq hs]

/-- **A derivation in coordinates.** If `b` is a finite basis `ds_i` of exact differentials,
every derivation `D` of `A` is the combination `∑ i, D (s i) • ∂_i` of the dual derivations. -/
theorem sum_smul_dualDerivation [Fintype ι] (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i)
    (D : Derivation R A A) : ∑ i, D (s i) • b.dualDerivation i = D := by
  simpa only [← hs, Derivation.liftKaehlerDifferential_comp_D] using
    b.sum_liftKaehlerDifferential_smul_dualDerivation D

/-- For a field `k` over any base ring `R`, the space `Ω[k⁄R]` has a basis of exact
differentials. -/
theorem _root_.KaehlerDifferential.exists_basis_D (R k : Type*) [CommRing R] [Field k]
    [Algebra R k] : ∃ (t : Set Ω[k⁄R]) (b : Basis t k Ω[k⁄R]) (s : t → k),
      ∀ i, KaehlerDifferential.D R k (s i) = b i := by
  let b := Basis.ofSpan (KaehlerDifferential.span_range_derivation R k).ge
  choose s hs using fun i ↦ Basis.ofSpan_subset
    (KaehlerDifferential.span_range_derivation R k).ge ⟨i, rfl⟩
  exact ⟨_, b, s, hs⟩

end Module.Basis
