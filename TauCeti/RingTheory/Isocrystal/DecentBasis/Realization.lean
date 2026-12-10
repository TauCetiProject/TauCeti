/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Isocrystal.DecentBasis
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.LinearAlgebra.StdBasis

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

## Main results

* `LinearMap.HasNewtonSlopes.piMap`: Newton slopes of a coordinatewise map on a finite product
  are the concatenation of the Newton slopes of its components.
* `TauCeti.exists_bijective_hasNewtonSlopes`: every tuple with `m λ ∈ ℤ` for each slope `λ` of
  multiplicity `m` is the tuple of Newton slopes of a bijective `σ`-semilinear map on `L ^ ι`.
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

namespace LinearMap

variable {L : Type*} [Field L] {σ : L →+* L} {π : L} {J : Type*}
  {V : J → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module L (V j)] {κ : J → Type*}

/-- **Newton slopes of a direct sum.** If `σ` fixes `π ≠ 0` and `Ψ` acts on a finite product
`∏ j, V j` coordinatewise by maps `Φ j` with Newton slopes `s j`, then `Ψ` has the Newton slopes
`s j i`, indexed by the pairs `⟨j, i⟩`. -/
theorem HasNewtonSlopes.piMap [Finite J] (hπ : π ≠ 0) (hσπ : σ π = π) {Φ : ∀ j, V j →ₛₗ[σ] V j}
    {Ψ : (∀ j, V j) →ₛₗ[σ] (∀ j, V j)} (hΨ : ∀ x j, Ψ x j = Φ j (x j)) {s : ∀ j, κ j → ℚ}
    (hs : ∀ j, (Φ j).HasNewtonSlopes π (s j)) :
    Ψ.HasNewtonSlopes π fun x : Σ j, κ j => s x.1 x.2 := by
  classical
  have := Fintype.ofFinite J
  choose e r a hr ha he using fun j => (hs j).exists_basis_iterate_mul hπ hσπ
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

/-- The multiplicity condition `m λ ∈ ℤ` on the slopes of `s`, stated for every rational `q`:
a rational that is not a slope has multiplicity `0`. -/
private theorem exists_int_card_mul_eq_of_forall {s : ι → ℚ}
    (hs : ∀ i, ∃ z : ℤ, (#{j | s j = s i} : ℚ) * s i = z) (q : ℚ) :
    ∃ z : ℤ, (#{j | s j = q} : ℚ) * q = z := by
  by_cases h : ∃ i, s i = q
  · obtain ⟨i, rfl⟩ := h
    exact hs i
  · push Not at h
    exact ⟨0, by simp [filter_false_of_mem fun i _ => h i]⟩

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
  choose z hz using exists_int_card_mul_eq_of_forall hs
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
  have hs' : (fun x : Σ q, Fin (m q) => (x.1 : ℚ)) ∘ ε = s := by
    ext i
    simp [ε, f]
  have h := ((LinearMap.HasNewtonSlopes.piMap (Ψ := Ψ) hπ hσπ (fun _ _ => rfl) hΦ).comp_equiv
    ε).of_linearEquiv (Ψ := g.toLinearMap ∘ₛₗ Ψ ∘ₛₗ g.symm.toLinearMap) g fun x => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rwa [hs'] at h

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
  ⟨fun ⟨_, _, h⟩ => h.exists_int_card_mul_eq hv hπ hσπ,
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
