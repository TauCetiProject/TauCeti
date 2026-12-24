/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RingTheory.Isocrystal.DecentBasis
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import TauCeti.Data.Rat.NumDenDvd
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Semilinear

/-!
# Every Newton vector is a tuple of Newton slopes

Let `L` be a field with an automorphism `σ` and let `π ∈ L` be nonzero and fixed by `σ`. This file
shows that every tuple of rationals `s : ι → ℚ` in which each slope `λ`, occurring with
multiplicity `m`, has `m λ ∈ ℤ`, is the tuple of Newton slopes
(`LinearMap.HasNewtonSlopes`) of a bijective `σ`-semilinear map on `L ^ ι`. The map is the
direct sum, over the distinct slopes `λ` with multiplicities `m`, of the standard blocks
`D(m λ, m)` of `TauCeti.standardBlockFrobenius`, each of which has the constant slope
`(m λ) / m = λ`.

When `σ` moreover preserves a rank-one discrete valuation of which `π` is a uniformizer, the
condition `m λ ∈ ℤ` is also necessary (`LinearMap.HasNewtonSlopes.exists_int_card_mul_eq`). So
the decreasing tuples of Newton slopes of isocrystals of height `n` are exactly the Newton vectors
`TauCeti.IsNewtonVector` of height `n`. Over the fraction field `K(p, k)` of the Witt vectors of a
perfect field (`WittVector.isNewtonVector_iff_antitone_and_exists_bijective_hasNewtonSlopes`, in
`TauCeti.RingTheory.Isocrystal.DecentBasis.WittVector`) this says that every Newton vector is the
Newton vector of an isocrystal: the existence half of the classification of isocrystals over an
algebraically closed residue field by their Newton vectors.

For a finite direct sum of standard blocks `D(sᵢ, rᵢ)`, any tuple of Newton slopes of the sum
contains each rational `q` as often as the total rank of the blocks of slope `q`. If each
`sᵢ / rᵢ` is in lowest terms, this is `q.den` times the number of blocks of slope `q`: the multiset
of slopes with block multiplicities is recovered from the Newton slopes.

## Main results

* `LinearMap.HasNewtonSlopes.piMap`: Newton slopes of a coordinatewise map on a finite product
  are the concatenation of the Newton slopes of its components.
* `LinearMap.HasNewtonSlopes.card_filter_eq_sum_of_standardBlockFrobenius`: a tuple of Newton
  slopes of a direct sum of standard blocks `D(sᵢ, rᵢ)` takes the value `q` as often as the total
  rank of the blocks of slope `q`.
* `LinearMap.HasNewtonSlopes.card_filter_eq_den_mul_of_standardBlockFrobenius`: a tuple of Newton
  slopes of a direct sum of standard blocks `D(sᵢ, rᵢ)` with `sᵢ / rᵢ` in lowest terms takes the
  value `q` exactly `q.den` times the number of blocks of slope `q`.
* `TauCeti.exists_bijective_hasNewtonSlopes`: every tuple with `m λ ∈ ℤ` for each slope `λ` of
  multiplicity `m` is the tuple of Newton slopes of a bijective `σ`-semilinear map on `L ^ ι`.
* `TauCeti.exists_hasNewtonSlopes_mulVecSemilinear`: every such tuple, in particular every Newton
  vector, is a tuple of Newton slopes of `x ↦ b σ(x)` for an invertible matrix `b`. Here `σ` may be
  any endomorphism of `L` which fixes `π`.
* `TauCeti.exists_bijective_hasNewtonSlopes_iff`: for a uniformizer `π` of a discrete valuation
  preserved by `σ`, this condition is also necessary.
* `TauCeti.isNewtonVector_iff_antitone_and_exists_bijective_hasNewtonSlopes`: the Newton vectors
  of height `n` are exactly the decreasing tuples of Newton slopes of bijective `σ`-semilinear
  maps on `L ^ n`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.3.
* J. Lurie, *Lecture 26: Isocrystals*, Math 205 notes, Theorem 6.
-/

public section

open Finset Function Module
open scoped MatrixGroups

namespace LinearMap

variable {L : Type*} [Field L] {σ : L →+* L} {π : L} {J : Type*}
  {V : J → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module L (V j)] {κ : J → Type*}

/-- **Newton slopes of a direct sum.** If `σ` fixes `π` and `Ψ` acts on a finite product
`∏ j, V j` coordinatewise by maps `Φ j` with Newton slopes `s j`, then `Ψ` has the Newton slopes
`s j i`, indexed by the pairs `⟨j, i⟩`. -/
theorem HasNewtonSlopes.piMap [Finite J] (hσπ : σ π = π) {Φ : ∀ j, V j →ₛₗ[σ] V j}
    {Ψ : (∀ j, V j) →ₛₗ[σ] (∀ j, V j)} (hΨ : ∀ x j, Ψ x j = Φ j (x j)) {s : ∀ j, κ j → ℚ}
    (hs : ∀ j, (Φ j).HasNewtonSlopes π (s j)) :
    Ψ.HasNewtonSlopes π fun x : Σ j, κ j => s x.1 x.2 := by
  classical
  have := Fintype.ofFinite J
  choose e r a hr ha he using fun j => (hs j).exists_basis_iterate_mul hσπ
  -- The product `N` of the periods is a common period of all the components.
  set N := ∏ j, r j
  choose m hm using fun j => dvd_prod_of_mem r (mem_univ j)
  have hN (j : J) : N = r j * m j := hm j
  refine hasNewtonSlopes_iff.2 ⟨Pi.basis e, N, fun x => a x.1 x.2 * m x.1,
    prod_pos fun j _ => hr j, fun x => ?_, fun x => ?_⟩
  · rw [hN x.1]; push_cast [ha]; ring
  · ext j
    have hj : Semiconj (fun x : ∀ j, V j => x j) Ψ (Φ j) := fun x => hΨ x j
    rw [Pi.basis_apply, (hj.iterate_right N).eq, ← Pi.single_smul,
      Pi.apply_single (fun j => (Φ j)^[N]) (fun j => iterate_map_zero (Φ j) N), hN x.1, he]

end LinearMap

namespace TauCeti

variable {L : Type*} [Field L] {ι : Type*} [Fintype ι]

/-- **Every Newton vector is realized.** If `σ` fixes `π ≠ 0`, then every tuple `s` of rationals
in which each slope `λ`, occurring with multiplicity `m`, has `m λ ∈ ℤ` is the tuple of Newton
slopes of a bijective `σ`-semilinear map on `L ^ ι`: the direct sum of the standard blocks
`D(m λ, m)` over the distinct slopes `λ`. -/
theorem exists_bijective_hasNewtonSlopes {σ : L ≃+* L} {π : L} (hπ : π ≠ 0) (hσπ : σ π = π)
    {s : ι → ℚ} (hs : ∀ i, ∃ z : ℤ, (#{j | s j = s i} : ℚ) * s i = z) :
    ∃ Φ : (ι → L) →ₛₗ[(σ : L →+* L)] (ι → L), Bijective Φ ∧ Φ.HasNewtonSlopes π s := by
  classical
  -- Group the coordinates by their slope: the slope `q` occurs `m q` times.
  let f := Set.rangeFactorization s
  let m (q : Set.range s) : ℕ := Fintype.card {i // f i = q}
  have hm (q : Set.range s) : m q = #{i | s i = q} := by
    simp only [m, Fintype.card_subtype, f, Subtype.ext_iff, Set.subtypeVal_rangeFactorization]
  have hm0 (q : Set.range s) : (m q : ℚ) ≠ 0 := by
    obtain ⟨i, hi⟩ := q.property
    have : Nonempty {i // f i = q} := ⟨⟨i, Subtype.ext hi⟩⟩
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hs' (q : ℚ) : ∃ z : ℤ, (#{j | s j = q} : ℚ) * q = z := by
    simpa [mul_comm] using (Rat.den_dvd_iff_exists_mul_intCast_eq q _).1
      (Int.natCast_dvd_natCast.2 (forall_exists_int_card_mul_eq_iff_forall_den_dvd.1 hs q))
  choose z hz using hs'
  -- The block of slope `q` is the standard block `D(m q * q, m q)`.
  let Φ (q : Set.range s) := standardBlockFrobenius σ π (z q) (m q)
  have hΦ (q : Set.range s) : (Φ q).HasNewtonSlopes π fun _ : Fin (m q) => (q : ℚ) := by
    have h := hasNewtonSlopes_standardBlockFrobenius hσπ (z q) (m q)
    rwa [← hz, ← hm, mul_div_cancel_left₀ _ (hm0 q)] at h
  let Ψ : (∀ q, Fin (m q) → L) →ₛₗ[(σ : L →+* L)] (∀ q, Fin (m q) → L) :=
    { toFun x q := Φ q (x q)
      map_add' x y := funext fun q => map_add _ _ _
      map_smul' c x := funext fun q => map_smulₛₗ (Φ q) c (x q) }
  have hΨ : Bijective Ψ := Bijective.piMap fun q => standardBlockFrobenius_bijective hπ
  -- Transport `Ψ` to `L ^ ι` along an enumeration of the coordinates of each slope.
  let ε : ι ≃ Σ q, Fin (m q) :=
    (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight fun q => Fintype.equivFin _)
  let g : (∀ q, Fin (m q) → L) ≃ₗ[L] (ι → L) :=
    (LinearEquiv.piCurry L fun _ _ => L).symm.trans (LinearEquiv.funCongrLeft L L ε)
  refine ⟨g.toLinearMap ∘ₛₗ Ψ ∘ₛₗ g.symm.toLinearMap,
    g.bijective.comp (hΨ.comp g.symm.bijective), ?_⟩
  have hsε : (fun x : Σ q, Fin (m q) => (x.1 : ℚ)) ∘ ε = s := by
    ext i
    simp [ε, f]
  have h := ((LinearMap.HasNewtonSlopes.piMap (Ψ := Ψ) hσπ (fun _ _ => rfl) hΦ).comp_equiv
    ε).of_linearEquiv (Ψ := g.toLinearMap ∘ₛₗ Ψ ∘ₛₗ g.symm.toLinearMap) g fun x => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rwa [hsε] at h

/-- **Realization by matrices.** If the endomorphism `σ` fixes `π ≠ 0`, then every tuple `s` of
rationals in which each slope `λ`, occurring with multiplicity `m`, has `m λ ∈ ℤ`, for instance a
Newton vector, is a tuple of Newton slopes of `x ↦ b σ(x)` for some invertible matrix `b`. -/
theorem exists_hasNewtonSlopes_mulVecSemilinear [DecidableEq ι] {σ : L →+* L} {π : L} (hπ : π ≠ 0)
    (hσπ : σ π = π) {s : ι → ℚ} (hs : ∀ i, ∃ z : ℤ, (#{j | s j = s i} : ℚ) * s i = z) :
    ∃ b : GL ι L, ((b : Matrix ι ι L).mulVecSemilinear σ).HasNewtonSlopes π s := by
  -- Over the fixed field `F` of `σ` there is a linear automorphism `Φ` with these slopes. Its
  -- matrix has the same slopes over `L`, since `σ` fixes the vectors with coordinates in `F`.
  let F := σ.eqLocusField (RingHom.id L)
  let ϖ : F := ⟨π, hσπ⟩
  obtain ⟨Φ, hΦ, h⟩ := exists_bijective_hasNewtonSlopes
    (σ := RingEquiv.refl F) (π := ϖ) (Subtype.coe_ne_coe.1 hπ) rfl hs
  obtain ⟨e, r, a, hr, ha, he⟩ := LinearMap.hasNewtonSlopes_iff.1 h
  have := RingHomInvPair.of_ringEquiv (RingEquiv.refl F)
  have := RingHomInvPair.of_ringEquiv_symm (RingEquiv.refl F)
  let Φ' := LinearEquiv.ofBijective Φ hΦ
  let b := Φ'.toMatrixGLₛₗ (Pi.basisFun F ι)
  have hbase := IsBaseChange.finitePow ι (IsBaseChange.linearMap F L)
  refine ⟨Matrix.GeneralLinearGroup.map (algebraMap F L) b, LinearMap.hasNewtonSlopes_iff.2
    ⟨hbase.basis e, r, a, hr, ha, fun i ↦ ?_⟩⟩
  have hcoe (y : ι → F) : (Algebra.linearMap F L).compLeft ι y = algebraMap F L ∘ y := by
    ext i
    rw [LinearMap.compLeft_apply, Algebra.coe_linearMap]
  -- `σ` fixes the image of `F`, which is its equalizer with the identity
  have hσF (y : ι → F) : σ ∘ algebraMap F L ∘ y = algebraMap F L ∘ y :=
    funext fun i ↦ RingHom.mem_eqLocusField.1 (y i).property
  have hΦb (y : ι → F) : Φ y = (b : Matrix ι ι F).mulVec y := by
    have hb := LinearEquiv.congr_fun
      (Matrix.GeneralLinearGroup.mulVecSemilinearEquiv_toMatrixGLₛₗ _ Φ') y
    have hid : (RingEquiv.refl F : F →+* F) ∘ y = y := by
      rw [RingEquiv.toRingHom_refl, RingHom.coe_id, id_comp]
    rw [Matrix.GeneralLinearGroup.mulVecSemilinearEquiv_apply, LinearEquiv.ofBijective_apply,
      hid] at hb
    exact hb.symm
  have hsemi : Semiconj ((Algebra.linearMap F L).compLeft ι) Φ
      ((Matrix.GeneralLinearGroup.map (algebraMap F L) b : Matrix ι ι L).mulVecSemilinear σ) := by
    intro x
    rw [Matrix.mulVecSemilinear_apply, hcoe, hcoe, hσF, hΦb,
      Matrix.GeneralLinearGroup.val_map_apply]
    exact funext fun i ↦ RingHom.map_mulVec _ _ _ i
  have hϖ : algebraMap F L ϖ = π := Algebra.algebraMap_ofSubsemiring_apply F ϖ
  rw [hbase.basis_apply, ← hsemi.iterate_right r, he, map_smul, ← algebraMap_smul L, map_zpow₀, hϖ]

/-- **Slope counts of a sum of standard blocks.** Let `σ` fix `π ≠ 0` and preserve a valuation `v`
with `v π ≠ 1`. Let `Ψ` act coordinatewise on `∏ i, L ^ (r i)` by the standard blocks `D(s i, r i)`.
Then every tuple `t` of Newton slopes of `Ψ` takes each rational value `q` as often as the total
rank of the blocks of slope `q`. -/
theorem _root_.LinearMap.HasNewtonSlopes.card_filter_eq_sum_of_standardBlockFrobenius
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀} {σ : L ≃+* L} {π : L}
    (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1) (hσπ : σ π = π) {I : Type*} [Fintype I]
    {s : I → ℤ} {r : I → ℕ}
    {Ψ : (∀ i, Fin (r i) → L) →ₛₗ[(σ : L →+* L)] (∀ i, Fin (r i) → L)}
    (hΨ : ∀ x i, Ψ x i = standardBlockFrobenius σ π (s i) (r i) (x i)) {κ : Type*} [Fintype κ]
    {t : κ → ℚ} (ht : Ψ.HasNewtonSlopes π t) (q : ℚ) :
    #{j | t j = q} = ∑ i with (s i : ℚ) / r i = q, r i := by
  have hΨs : Ψ.HasNewtonSlopes π fun x : Σ i, Fin (r i) => (s x.1 : ℚ) / r x.1 :=
    LinearMap.HasNewtonSlopes.piMap (V := fun i => Fin (r i) → L) (κ := fun i => Fin (r i))
      (s := fun i _ => (s i : ℚ) / r i) (Φ := fun i => standardBlockFrobenius σ π (s i) (r i)) hσπ
      hΨ fun i => hasNewtonSlopes_standardBlockFrobenius hσπ (s i) (r i)
  rw [← hΨs.card_filter_eq hv hπ hvπ ht q, Finset.card_filter, Fintype.sum_sigma,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (s i : ℚ) / r i = q <;> simp [hi]

/-- **Block counts from Newton slopes.** Let `σ` fix `π ≠ 0` and preserve a valuation `v` with
`v π ≠ 1`. Let `Ψ` act coordinatewise on `∏ i, L ^ (r i)` by the standard blocks `D(s i, r i)`,
where each fraction `s i / r i` is in lowest terms. Then every tuple `t` of Newton slopes of `Ψ`
takes each rational value `q` exactly `q.den` times the number of blocks of slope `q`. -/
theorem _root_.LinearMap.HasNewtonSlopes.card_filter_eq_den_mul_of_standardBlockFrobenius
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀} {σ : L ≃+* L} {π : L}
    (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1) (hσπ : σ π = π) {I : Type*} [Fintype I]
    {s : I → ℤ} {r : I → ℕ} (hr : ∀ i, 0 < r i) (hsr : ∀ i, (s i).natAbs.Coprime (r i))
    {Ψ : (∀ i, Fin (r i) → L) →ₛₗ[(σ : L →+* L)] (∀ i, Fin (r i) → L)}
    (hΨ : ∀ x i, Ψ x i = standardBlockFrobenius σ π (s i) (r i) (x i)) {κ : Type*} [Fintype κ]
    {t : κ → ℚ} (ht : Ψ.HasNewtonSlopes π t) (q : ℚ) :
    #{j | t j = q} = q.den * #{i | (s i : ℚ) / r i = q} := by
  -- A block of slope `q` has rank `q.den`, since its slope is in lowest terms.
  have hden (i : I) (hi : (s i : ℚ) / r i = q) : r i = q.den := by
    have h := Rat.den_div_eq_of_coprime (a := s i) (b := (r i : ℤ)) (Int.natCast_pos.2 (hr i))
      (by simpa using hsr i)
    rw [Int.cast_natCast, hi] at h
    exact_mod_cast h.symm
  rw [ht.card_filter_eq_sum_of_standardBlockFrobenius hv hπ hvπ hσπ hΨ q,
    Finset.sum_congr rfl fun i hi => hden i (Finset.mem_filter.1 hi).2, Finset.sum_const,
    smul_eq_mul, mul_comm]

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}
  [v.IsRankOneDiscrete] {σ : L ≃+* L} {π : L}

/-- **The tuples of Newton slopes.** If `σ` fixes a uniformizer `π` of a rank-one discrete
valuation which it preserves, a tuple `s` of rationals is the tuple of Newton slopes of a bijective
`σ`-semilinear map on `L ^ ι` exactly when each slope `λ`, occurring with multiplicity `m`, has
`m λ ∈ ℤ`. -/
theorem exists_bijective_hasNewtonSlopes_iff (hv : ∀ x, v (σ x) = v x) (hπ : v.IsUniformizer π)
    (hσπ : σ π = π) {s : ι → ℚ} :
    (∃ Φ : (ι → L) →ₛₗ[(σ : L →+* L)] (ι → L), Bijective Φ ∧ Φ.HasNewtonSlopes π s) ↔
      ∀ i, ∃ z : ℤ, (#{j | s j = s i} : ℚ) * s i = z :=
  ⟨fun ⟨_, _, h⟩ => h.exists_int_card_mul_eq hv hπ,
    exists_bijective_hasNewtonSlopes hπ.ne_zero hσπ⟩

/-- **Newton vectors are the decreasing tuples of Newton slopes.** If `σ` fixes a uniformizer `π`
of a rank-one discrete valuation which it preserves, a tuple `ν` of rationals of length `n` is a
Newton vector exactly when it is decreasing and is the tuple of Newton slopes of a bijective
`σ`-semilinear map on `L ^ n`. -/
theorem isNewtonVector_iff_antitone_and_exists_bijective_hasNewtonSlopes (hv : ∀ x, v (σ x) = v x)
    (hπ : v.IsUniformizer π) (hσπ : σ π = π) {n : ℕ} {ν : Fin n → ℚ} :
    IsNewtonVector ν ↔ Antitone ν ∧
      ∃ Φ : (Fin n → L) →ₛₗ[(σ : L →+* L)] (Fin n → L), Bijective Φ ∧ Φ.HasNewtonSlopes π ν := by
  rw [exists_bijective_hasNewtonSlopes_iff hv hπ hσπ]
  exact ⟨fun h => ⟨h.antitone, h.exists_int_card_mul_eq⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩⟩

end TauCeti
