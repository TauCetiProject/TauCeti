/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import TauCeti.RingTheory.Isocrystal.DecentBasis
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Algebra.Module.LinearMap.Iterate
import TauCeti.Algebra.Ring.Frobenius.Lift
import TauCeti.GroupTheory.FixedSubgroup.Lang
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.LinearAlgebra.Basis.SpanExtend
import TauCeti.LinearAlgebra.FiniteDimensional.Semilinear
import TauCeti.LinearAlgebra.LinearMap.Semiconj
import TauCeti.RingTheory.DiscreteValuationRing.DifferenceEquation
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.Isocrystal.DecentBasis.Eigenvector
import TauCeti.RingTheory.LocalRing.Frobenius.Lift

/-!
# Existence of Newton slopes

Let `O` be a complete discrete valuation ring with uniformizer `π`, fraction field `L`, and
algebraically closed residue field of characteristic `p`. Let `φ` be an endomorphism of `O` which
fixes `π` and lifts the `p ^ f`-power Frobenius of the residue field, with `f ≠ 0`, and let `σ` be
its extension to `L`. This file proves the existence part of the **Dieudonné–Manin
classification**: every injective `σ`-semilinear endomorphism `Φ` of a finite-dimensional
`L`-vector space `V` has a decent basis, that is, a basis of vectors `e i` with
`Φ ^ r (e i) = π ^ (r * s i) • e i` for a common period `r > 0`. The slopes `s i` are the Newton
slopes of `Φ`. Listed in decreasing order they are unique, and they form a Newton vector. They do
not depend on the uniformizer: if `ϖ = u π` with a unit `u`, then `ϖ` takes the place of `π` after
`e i` is multiplied by a unit `x i` with `φ ^ r (x i) = u ^ (r * s i) x i`.

The vectors `x` with `Φ ^ r x = π ^ c • x` for some `r > 0` and `c ∈ ℤ` span `V`. Indeed, their span
`U` is stable under `Φ`, and `Φ` induces an injective map on `V / U`. If `V / U` were nonzero, it
would contain such a vector `y ≠ 0` (`LinearMap.exists_ne_zero_iterate_eq_zpow_smul`). As
`π ^ (-c) Φ ^ r - 1` is surjective on `U`, because difference polynomials over `L` are
(`TauCeti.IsDiscreteValuationRing.surjective_sum_mul_iterate`), `y` would lift to a vector `x ∉ U`
with `Φ ^ r x = π ^ c • x`.

The Newton slopes also determine `(V, Φ)` up to isomorphism, by
`TauCeti.RingTheory.Isocrystal.DecentBasis.Classification`. The two parts together classify the
twisted conjugacy classes of invertible matrices over `L`, in
`TauCeti.RingTheory.Isocrystal.DecentBasis.GeneralLinearGroup`.

## Main results

* `LinearMap.exists_iterate_eq_zpow_smul_of_mapQ`: eigenvectors of the iterates of `Φ` lift from the
  quotient by a stable finite-dimensional subspace.
* `LinearMap.span_iterate_eq_zpow_smul_eq_top`: the eigenvectors of the iterates of `Φ` span `V`.
* `LinearMap.exists_hasNewtonSlopes`: `Φ` has Newton slopes.
* `LinearMap.existsUnique_isNewtonVector_hasNewtonSlopes`: exactly one Newton vector is a tuple of
  Newton slopes of `Φ`.
* `LinearMap.exists_units_iterate_smul_eq_of_irreducible`: an eigenvector for one uniformizer has a
  unit multiple which is an eigenvector for another.
* `LinearMap.hasNewtonSlopes_iff_of_irreducible`: the Newton slopes do not depend on the
  uniformizer.

The cases of isocrystals over the fraction field of the Witt vectors, and over the completed maximal
unramified extension of a nonarchimedean local field, are in
`TauCeti.RingTheory.Isocrystal.DecentBasis.WittVector` and
`TauCeti.RingTheory.Isocrystal.DecentBasis.LocalField`.

## References

* M. Demazure, *Lectures on p-divisible groups*, Lecture Notes in Math. 302, Springer, 1972,
  Chapter IV.
* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§3–4.
-/

public section

open Finset Function IsLocalRing Module

namespace LinearMap

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p f : ℕ}
  [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] {φ : O →+* O} {π : O}
  {L : Type*} [Field L] [Algebra O L] [IsFractionRing O L] {σ : L →+* L}
  {V : Type*} [AddCommGroup V] [Module L V]

/-- **Eigenvectors lift from quotients.** Let `O` be a complete discrete valuation ring with
algebraically closed residue field of characteristic `p`, let `φ` be an endomorphism of `O` which
fixes a uniformizer `π` and lifts the `p ^ f`-power Frobenius, with `f ≠ 0`, and let `σ` be its
extension to the fraction field `L`. Let `Φ` be a `σ`-semilinear endomorphism of an `L`-vector space
`V`, not necessarily finite-dimensional, which maps the finite-dimensional subspace `U` into itself.
For `r ∈ ℕ` and `c ∈ ℤ`, every `y ∈ V / U` with `Φ ^ r y = π ^ c • y` lifts to some `x ∈ V` with
`Φ ^ r x = π ^ c • x`. -/
theorem exists_iterate_eq_zpow_smul_of_mapQ
    (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
    {Φ : V →ₛₗ[σ] V} {U : Submodule L V} [FiniteDimensional L U] (hU : U ≤ U.comap Φ)
    {r : ℕ} {c : ℤ} {y : V ⧸ U}
    (hy : (U.mapQ U Φ hU)^[r] y = algebraMap O L π ^ c • y) :
    ∃ x, Φ^[r] x = algebraMap O L π ^ c • x ∧ U.mkQ x = y := by
  rcases r.eq_zero_or_pos with rfl | hr
  · -- for `r = 0` the equation says that `π ^ c = 1` or `y = 0`
    by_cases hc : algebraMap O L π ^ c = 1
    · obtain ⟨x, rfl⟩ := U.mkQ_surjective y
      exact ⟨x, by simp [hc], rfl⟩
    · have hy0 : (algebraMap O L π ^ c - 1) • y = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero]
        exact hy.symm
      rw [(smul_eq_zero.1 hy0).resolve_left (sub_ne_zero.2 hc)]
      exact ⟨0, by simp, map_zero _⟩
  have hϖ : algebraMap O L π ^ c ≠ 0 := zpow_ne_zero _ (by simpa using hπ.ne_zero)
  -- `F = π ^ (-c) Φ ^ r` is semilinear along `σ ^ r`, which lifts the `p ^ (f r)`-power Frobenius
  let F : V →ₛₗ[σ ^ r] V :=
    (algebraMap O L π ^ c)⁻¹ • Φ.semilinearIterate (RingHom.coe_pow σ r).symm
  have hF (x : V) : F x = (algebraMap O L π ^ c)⁻¹ • Φ^[r] x := by
    rw [LinearMap.smul_apply, semilinearIterate_apply]
  have hmap : Set.MapsTo Φ U U := fun _ hx => Submodule.mem_comap.1 (hU hx)
  have hFU (x : V) (hx : x ∈ U) : F x ∈ U := hF x ▸ U.smul_mem _ (hmap.iterate r hx)
  have hφσ : Semiconj (algebraMap O L) φ σ := fun x => (hσ x).symm
  have hsurj : Surjective fun x : U => F.restrict hFU x - x :=
    surjective_sub_id_of_surjective_sum_mul_iterate (fun s a ha =>
      TauCeti.IsDiscreteValuationRing.surjective_sum_mul_iterate (φ := φ ^ r) (π := π) (p := p)
        (f := f * r) (fun x => by
          rw [RingHom.coe_pow, RingHom.coe_pow, hφσ.iterate_right r x])
        (mul_ne_zero hf hr.ne') (fun x => by
          rw [(residue O).map_pow_endomorphism_apply hφ, ← pow_mul])
        hπ (by rw [RingHom.coe_pow, iterate_fixed hφπ]) s a ha) _
  let F' : (V ⧸ U) →ₛₗ[σ ^ r] (V ⧸ U) :=
    (algebraMap O L π ^ c)⁻¹ • (U.mapQ U Φ hU).semilinearIterate (RingHom.coe_pow σ r).symm
  have hF' (y : V ⧸ U) : F' y = (algebraMap O L π ^ c)⁻¹ • (U.mapQ U Φ hU)^[r] y := by
    rw [LinearMap.smul_apply, semilinearIterate_apply]
  obtain ⟨x, hx, hxy⟩ := U.mkQ.toAddMonoidHom.exists_fixed_lift_of_surjective_sub_id
    U.subtype.toAddMonoidHom (exact_subtype_mkQ U) (F.restrict hFU).toAddMonoidHom
    F.toAddMonoidHom F'.toAddMonoidHom
    (fun x => by
      simp only [LinearMap.toAddMonoidHom_coe, hF, hF', map_smul,
        (U.semiconj_mkQ_mapQ Φ hU).iterate_right r x])
    (fun x => (coe_restrict_apply hFU x).symm) hsurj (U.mkQ_surjective y)
    (by rw [LinearMap.toAddMonoidHom_coe, hF', hy, inv_smul_smul₀ hϖ])
  exact ⟨x, (inv_smul_eq_iff₀ hϖ).1 ((hF x).symm.trans hx), hxy⟩

/-- **Eigenvectors span.** Let `O` be a complete discrete valuation ring with algebraically closed
residue field of characteristic `p`, let `φ` be an endomorphism of `O` which fixes a uniformizer `π`
and lifts the `p ^ f`-power Frobenius, with `f ≠ 0`, and let `σ` be its extension to the fraction
field `L`. For an injective `σ`-semilinear endomorphism `Φ` of a finite-dimensional `L`-vector
space, the vectors `x` with `Φ ^ r x = π ^ c • x` for some `r > 0` and `c ∈ ℤ` span the space. -/
theorem span_iterate_eq_zpow_smul_eq_top [FiniteDimensional L V]
    (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
    {Φ : V →ₛₗ[σ] V} (hΦ : Injective Φ) :
    Submodule.span L {x | ∃ (r : ℕ) (c : ℤ), 0 < r ∧ Φ^[r] x = algebraMap O L π ^ c • x} = ⊤ := by
  set E := {x | ∃ (r : ℕ) (c : ℤ), 0 < r ∧ Φ^[r] x = algebraMap O L π ^ c • x}
  set U := Submodule.span L E
  have hσπ : σ (algebraMap O L π) = algebraMap O L π := by rw [hσ, hφπ]
  have : RingHomSurjective σ :=
    ⟨(TauCeti.IsDiscreteValuationRing.bijective_of_residue_eq_pow hσ hφ hπ hφπ).surjective⟩
  have hU : U ≤ U.comap Φ := Submodule.mapsTo_span fun x ⟨r, c, hr, hx⟩ => ⟨r, c, hr, by
    rw [← iterate_succ_apply, iterate_succ_apply', hx, map_smulₛₗ, map_zpow₀, hσπ]⟩
  by_contra h
  have : Nontrivial (V ⧸ U) := Submodule.Quotient.nontrivial_iff.2 h
  obtain ⟨w, hw⟩ := exists_ne (0 : V ⧸ U)
  -- an eigenvector of `V / U` lifts to an eigenvector of `V`, which lies in `U`
  obtain ⟨y, hy0, r, c, hr, hy⟩ := exists_ne_zero_iterate_eq_zpow_smul hσ hf hφ hπ hφπ
    (U.mapQ U Φ hU) (w := w) fun m hm => hw <|
      (U.injective_mapQ_of_injectiveₛₗ hU hΦ).iterate m (hm.trans (iterate_map_zero _ m).symm)
  obtain ⟨x, hx, rfl⟩ := exists_iterate_eq_zpow_smul_of_mapQ hσ hf hφ hπ hφπ hU hy
  exact hy0 ((Submodule.Quotient.mk_eq_zero U).2 (Submodule.subset_span ⟨r, c, hr, hx⟩))

/-- **Existence of Newton slopes.** Let `O` be a complete discrete valuation ring with algebraically
closed residue field of characteristic `p`, let `φ` be an endomorphism of `O` which fixes a
uniformizer `π` and lifts the `p ^ f`-power Frobenius, with `f ≠ 0`, and let `σ` be its extension to
the fraction field `L`. Every injective `σ`-semilinear endomorphism of a finite-dimensional
`L`-vector space has a tuple of Newton slopes with respect to `π`. -/
theorem exists_hasNewtonSlopes [FiniteDimensional L V]
    (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
    {Φ : V →ₛₗ[σ] V} (hΦ : Injective Φ) {n : ℕ} (hn : finrank L V = n) :
    ∃ s : Fin n → ℚ, Φ.HasNewtonSlopes (algebraMap O L π) s := by
  obtain ⟨e, he⟩ := (finBasisOfFinrankEq L V hn).exists_forall_mem_of_span_eq_top
    (span_iterate_eq_zpow_smul_eq_top hσ hf hφ hπ hφπ hΦ)
  choose r c hr he using he
  -- the product of the periods is a common period
  refine ⟨fun i => c i / r i, hasNewtonSlopes_iff.2 ⟨e, ∏ i, r i,
    fun i => c i * ∏ j ∈ univ.erase i, r j, prod_pos fun i _ => hr i, fun i => ?_, fun i => ?_⟩⟩
  · have := (hr i).ne'
    rw [← mul_prod_erase univ r (mem_univ i)]
    push_cast
    field_simp
  · rw [← mul_prod_erase univ r (mem_univ i), TauCeti.iterate_mul_apply_eq_pow_smul Φ
      (by rw [map_zpow₀, hσ, hφπ]) (he i), ← zpow_natCast, ← zpow_mul]

/-- **The Newton vector of an isocrystal.** Let `O` be a complete discrete valuation ring with
algebraically closed residue field of characteristic `p`, let `φ` be an endomorphism of `O` which
fixes a uniformizer `π` and lifts the `p ^ f`-power Frobenius, with `f ≠ 0`, and let `σ` be its
extension to the fraction field `L`. For every injective `σ`-semilinear endomorphism `Φ` of a
finite-dimensional `L`-vector space, exactly one Newton vector is a tuple of Newton slopes of `Φ`
with respect to `π`. -/
theorem existsUnique_isNewtonVector_hasNewtonSlopes [FiniteDimensional L V]
    (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
    {Φ : V →ₛₗ[σ] V} (hΦ : Injective Φ) {n : ℕ} (hn : finrank L V = n) :
    ∃! s : Fin n → ℚ, TauCeti.IsNewtonVector s ∧ Φ.HasNewtonSlopes (algebraMap O L π) s := by
  obtain ⟨s, hs⟩ := exists_hasNewtonSlopes hσ hf hφ hπ hφπ hΦ hn
  have hs' := hs.comp_equiv (Tuple.sortDesc s)
  have hv := TauCeti.IsDiscreteValuationRing.valuation_map_eq_of_irreducible hσ
    (hφπ.symm ▸ hπ : Irreducible (φ π))
  have hπv := TauCeti.IsDiscreteValuationRing.isUniformizer_algebraMap_of_irreducible L hπ
  have hσπ : σ (algebraMap O L π) = algebraMap O L π := by rw [hσ, hφπ]
  exact ⟨_, ⟨hs'.isNewtonVector hv hπv (Tuple.antitone_sortDesc s), hs'⟩, fun t ht =>
    ht.2.eq_of_antitone hv hπv.ne_zero hπv.val_lt_one.ne hσπ hs' ht.1.antitone
      (Tuple.antitone_sortDesc s)⟩

omit [IsFractionRing O L] in
/-- **Changing the uniformizer.** Let `O` be a complete discrete valuation ring with algebraically
closed residue field of characteristic `p`, let `φ` be an endomorphism of `O` which lifts the
`p ^ f`-power Frobenius, with `f ≠ 0`, and let `σ` be an extension of `φ` to a field `L` over `O`.
If `Φ ^ r x = π ^ a • x` for a `σ`-semilinear `Φ` and a uniformizer `π`, then for every uniformizer
`ϖ` there is a unit `u` of `O` such that `Φ ^ r (u • x) = ϖ ^ a • u • x`. -/
theorem exists_units_iterate_smul_eq_of_irreducible {V : Type*} [AddCommMonoid V] [Module L V]
    (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) {ϖ : O} (hπ : Irreducible π)
    (hϖ : Irreducible ϖ) {Φ : V →ₛₗ[σ] V} {r : ℕ} (hr : 0 < r) {a : ℤ} {x : V}
    (hx : Φ^[r] x = algebraMap O L π ^ a • x) :
    ∃ u : Oˣ, Φ^[r] (algebraMap O L u • x) = algebraMap O L ϖ ^ a • algebraMap O L u • x := by
  -- If `ϖ = w π`, choose `u` with `φ ^ r u = w ^ a u`.
  obtain ⟨w, rfl⟩ := IsDiscreteValuationRing.associated_of_irreducible O hπ hϖ
  obtain ⟨u, hu⟩ := TauCeti.IsLocalRing.exists_units_map_eq_mul (φ := φ ^ r)
    (f := f * r) (IsNoetherian.noetherian _) (mul_ne_zero hf hr.ne')
    (fun x => by rw [(residue O).map_pow_endomorphism_apply hφ, ← pow_mul]) (w ^ a)
  have hφσ : Semiconj (algebraMap O L) φ σ := fun x => (hσ x).symm
  have hσu : σ^[r] (algebraMap O L u) = algebraMap O L w ^ a * algebraMap O L u := by
    rw [← hφσ.iterate_right r, ← RingHom.coe_pow, hu, map_mul]
    congr 1
    simpa only [Units.val_zpow_eq_zpow_val, Units.coe_map, MonoidHom.coe_ofClass] using
      congrArg Units.val (map_zpow (Units.map (algebraMap O L : O →* L)) w a)
  refine ⟨u, ?_⟩
  simp only [TauCeti.iterate_map_smulₛₗ, hx, hσu, smul_smul, map_mul, mul_zpow]
  ring_nf

omit [IsFractionRing O L] in
/-- **Newton slopes do not depend on the uniformizer.** Let `O` be a complete discrete valuation
ring with algebraically closed residue field of characteristic `p`, let `φ` be an endomorphism of
`O` which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`, and let `σ` be an extension of `φ` to a
field `L` over `O`, for instance the fraction field. A `σ`-semilinear endomorphism of an `L`-vector
space has the same Newton slopes with respect to all uniformizers of `O`. -/
theorem hasNewtonSlopes_iff_of_irreducible (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x))
    (hf : f ≠ 0) (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) {ϖ : O} (hπ : Irreducible π)
    (hϖ : Irreducible ϖ) {Φ : V →ₛₗ[σ] V} {ι : Type*} {s : ι → ℚ} :
    Φ.HasNewtonSlopes (algebraMap O L π) s ↔ Φ.HasNewtonSlopes (algebraMap O L ϖ) s := by
  have key {π ϖ : O} (hπ : Irreducible π) (hϖ : Irreducible ϖ)
      (h : Φ.HasNewtonSlopes (algebraMap O L π) s) :
      Φ.HasNewtonSlopes (algebraMap O L ϖ) s := by
    obtain ⟨e, r, a, hr, ha, he⟩ := hasNewtonSlopes_iff.1 h
    choose u hu using fun i =>
      exists_units_iterate_smul_eq_of_irreducible hσ hf hφ hπ hϖ hr (he i)
    refine hasNewtonSlopes_iff.2 ⟨e.unitsSMul fun i => Units.map (algebraMap O L) (u i), r, a, hr,
      ha, fun i => ?_⟩
    simpa only [Basis.unitsSMul_apply, Units.smul_def, Units.coe_map, MonoidHom.coe_ofClass] using
      hu i
  exact ⟨key hπ hϖ, key hϖ hπ⟩

end LinearMap
