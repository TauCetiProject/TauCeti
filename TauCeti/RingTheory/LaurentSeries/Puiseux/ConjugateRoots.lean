/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Puiseux.FiniteExtension

/-!
# Conjugate Puiseux roots of an irreducible polynomial

Let `P` be an irreducible polynomial of degree `d` over `K⸨X⸩` and `x` a root of `P` in the
level-`d` subfield `K⸨t ^ (1 / d)⸩` of the Puiseux field. Then `[K⸨X⸩(x) : K⸨X⸩] = d`, so `x`
generates level `d`. If `ζ` is a primitive `d`-th root of unity of `K`, the Kummer automorphisms
`σ_{ζ ^ j}`, `0 ≤ j < d`, of level `d`, which multiply the coefficient of `t ^ (k / d)` by
`ζ ^ (j k)`, permute the roots of `P` in level `d`. Only the identity fixes the generator `x`, so
the `d` series `σ_{ζ ^ j}(x)` are distinct roots of `P`. As `P` has degree `d`, they are all of
the roots of `P` in the Puiseux field, each of multiplicity one.

If `K` contains a primitive `n`-th root of unity for every `n > 0`, then every Puiseux root `η` of
`P` lies in level `n` exactly when `d ∣ n`, so the description above applies to every Puiseux
root of `P`. When `K` is moreover algebraically closed, every root of a polynomial over `K⸨X⸩`
lies in the Puiseux field, so this describes the roots of every irreducible polynomial over
`K⸨X⸩` as one orbit of conjugate Puiseux expansions.

## Main results

* `TauCeti.puiseuxField.adjoin_simple_eq_level_of_aeval_eq_zero`: a root in level `d` of an
  irreducible polynomial of degree `d` generates level `d`.
* `TauCeti.puiseuxField.mem_level_iff_natDegree_dvd`: if `K` contains all roots of unity, a
  Puiseux root of an irreducible polynomial of degree `d` lies in level `n` exactly when `d ∣ n`.
* `TauCeti.puiseuxField.aroots_eq_map_range_levelKummer_pow`: for a primitive `d`-th root of unity
  `ζ`, the Puiseux roots of an irreducible polynomial of degree `d` with a root `x` in level `d`
  are the series `σ_{ζ ^ j}(x)`, `0 ≤ j < d`, with multiplicity.
* `TauCeti.puiseuxField.rootSet_eq_range_levelKummer`: these roots are the images of `x` under all
  Kummer automorphisms of level `d`.
* `TauCeti.puiseuxField.nodup_aroots_of_aeval_eq_zero`: if `d` is nonzero in `K`, an irreducible
  polynomial with a root in level `d` has only simple Puiseux roots.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press, 1999,
  Proposition 6.1.6.
-/

public section

open IntermediateField Polynomial
open scoped LaurentSeries

namespace TauCeti.puiseuxField

variable {K : Type*} [Field K] {P : K⸨X⸩[X]}

/-- A Puiseux root `η` of an irreducible polynomial `P` over `K⸨X⸩` generates an extension of
`K⸨X⸩` of degree `deg P`. -/
theorem finrank_adjoin_simple_eq_natDegree (hP : Irreducible P) {η : puiseuxField K}
    (hη : aeval η P = 0) : Module.finrank K⸨X⸩ K⸨X⸩⟮η⟯ = P.natDegree := by
  rw [adjoin.finrank ((isAlgebraic_laurentSeries K).isAlgebraic η).isIntegral,
    ← minpoly.eq_of_irreducible hP hη,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hP.ne_zero))]

/-- A series `x` of level `d` which is a root of an irreducible polynomial of degree `d` over
`K⸨X⸩` generates the level-`d` subfield `K⸨t ^ (1 / d)⸩` over `K⸨X⸩`. -/
theorem adjoin_simple_eq_level_of_aeval_eq_zero (hP : Irreducible P) {d : ℕ+}
    (hd : P.natDegree = d) {x : level K d} (hx : aeval (x : puiseuxField K) P = 0) :
    K⸨X⸩⟮(x : puiseuxField K)⟯ = level K d := by
  have : FiniteDimensional K⸨X⸩ (level K d) := (levelPowerBasis K d).finite
  refine eq_of_le_of_finrank_eq (adjoin_simple_le_iff.2 x.property) ?_
  rw [finrank_adjoin_simple_eq_natDegree hP hx, hd, level_finrank]

/-- If `K` contains all roots of unity, then a Puiseux root of an irreducible polynomial of degree
`d` over `K⸨X⸩` lies in level `n` exactly when `d ∣ n`. In particular level `d` is the least level
containing it. -/
theorem mem_level_iff_natDegree_dvd [∀ n : ℕ+, HasEnoughRootsOfUnity K n] (hP : Irreducible P)
    {η : puiseuxField K} (hη : aeval η P = 0) {n : ℕ+} :
    η ∈ level K n ↔ P.natDegree ∣ n := by
  rw [mem_level_iff_finrank_adjoin_dvd, finrank_adjoin_simple_eq_natDegree hP hη]

/-- The Kummer automorphisms of level `d` permute the Puiseux roots in level `d` of a polynomial
over `K⸨X⸩`. -/
private theorem aeval_levelKummer_eq_zero {d : ℕ+} {x : level K d}
    (hx : aeval (x : puiseuxField K) P = 0) (ω : rootsOfUnity d K) :
    aeval (levelKummer K d ω x : puiseuxField K) P = 0 := by
  rw [aeval_coe, ZeroMemClass.coe_eq_zero] at hx
  rw [aeval_coe, aeval_algEquiv, AlgHom.comp_apply, hx, map_zero, ZeroMemClass.coe_zero]

/-- Let `ζ` be a primitive `d`-th root of unity in `K` and `x` a series of level `d` which is a
root of an irreducible polynomial of degree `d` over `K⸨X⸩`. Then the `d` series `σ_{ζ ^ j}(x)`,
`0 ≤ j < d`, are pairwise distinct: `x` generates level `d`, and only the identity among the
Kummer automorphisms of level `d` fixes a generator. -/
theorem injOn_levelKummer_pow (hP : Irreducible P) {d : ℕ+} (hd : P.natDegree = d)
    {ζ : rootsOfUnity d K} (hζ : IsPrimitiveRoot ζ d) {x : level K d}
    (hx : aeval (x : puiseuxField K) P = 0) :
    Set.InjOn (fun j ↦ (levelKummer K d (ζ ^ j) x : puiseuxField K)) (Finset.range d) :=
  fun _ hi _ hj h ↦ hζ.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) <|
    levelKummer_apply_injective (adjoin_simple_eq_level_of_aeval_eq_zero hP hd hx)
      (Subtype.val_injective h)

/-- **Conjugate Puiseux roots.** Let `ζ` be a primitive `d`-th root of unity in `K` and `x` a
series of level `d` which is a root of an irreducible polynomial `P` of degree `d` over `K⸨X⸩`.
Then the roots of `P` in the Puiseux field, with multiplicity, are the `d` series `σ_{ζ ^ j}(x)`,
`0 ≤ j < d`. Here the Kummer automorphism `σ_{ζ ^ j}` of level `d` multiplies the coefficient of
`t ^ (k / d)` by `ζ ^ (j k)` (`TauCeti.puiseuxField.coeff_levelKummer`). These series are
pairwise distinct (`TauCeti.puiseuxField.injOn_levelKummer_pow`), so each root of `P` is
simple; `TauCeti.puiseuxField.nodup_aroots_of_aeval_eq_zero` states this, assuming only that `d`
is nonzero in `K`. If `K` contains all roots of unity, every Puiseux root of `P` lies in level `d`
(`TauCeti.puiseuxField.mem_level_iff_natDegree_dvd`). -/
theorem aroots_eq_map_range_levelKummer_pow (hP : Irreducible P) {d : ℕ+}
    (hd : P.natDegree = d) {ζ : rootsOfUnity d K} (hζ : IsPrimitiveRoot ζ d) {x : level K d}
    (hx : aeval (x : puiseuxField K) P = 0) :
    P.aroots (puiseuxField K) =
      (Multiset.range d).map fun j ↦ (levelKummer K d (ζ ^ j) x : puiseuxField K) := by
  classical
  have hf := injOn_levelKummer_pow hP hd hζ hx
  -- The `d` conjugates are `deg P` distinct roots of `P`, hence all of its roots.
  rw [aroots_def, ← Finset.range_val, ← Finset.image_val_of_injOn hf]
  refine roots_eq_of_natDegree_le_card_of_ne_zero ?_ ?_ ?_
  · intro y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    rw [eval_map_algebraMap]
    exact aeval_levelKummer_eq_zero hx _
  · rw [natDegree_map, Finset.card_image_of_injOn hf, Finset.card_range, hd]
  · exact (Polynomial.map_ne_zero_iff (algebraMap K⸨X⸩ (puiseuxField K)).injective).2
      hP.ne_zero

/-- **Conjugate Puiseux roots, as a set.** If `K` has a primitive `d`-th root of unity and `x` is
a series of level `d` which is a root of an irreducible polynomial `P` of degree `d` over `K⸨X⸩`,
then the roots of `P` in the Puiseux field are the images of `x` under the Kummer automorphisms
`t ^ (1 / d) ↦ ω t ^ (1 / d)`, `ω ∈ μ_d(K)`, of level `d`. -/
theorem rootSet_eq_range_levelKummer {d : ℕ+} [HasEnoughRootsOfUnity K d]
    (hP : Irreducible P) (hd : P.natDegree = d) {x : level K d}
    (hx : aeval (x : puiseuxField K) P = 0) :
    P.rootSet (puiseuxField K) =
      Set.range fun ω : rootsOfUnity d K ↦ (levelKummer K d ω x : puiseuxField K) := by
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := rootsOfUnity d K)
  rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity] at hζ
  refine Set.Subset.antisymm (fun y hy ↦ ?_) ?_
  · have hy' : y ∈ P.aroots (puiseuxField K) :=
      mem_aroots.2 ⟨hP.ne_zero, aeval_eq_zero_of_mem_rootSet hy⟩
    rw [aroots_eq_map_range_levelKummer_pow hP hd (IsPrimitiveRoot.iff_orderOf.2 hζ) hx] at hy'
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hy'
    exact ⟨ζ ^ j, rfl⟩
  · rintro _ ⟨ω, rfl⟩
    exact mem_rootSet.2 ⟨hP.ne_zero, aeval_levelKummer_eq_zero hx ω⟩

/-- If `d` is nonzero in `K`, then an irreducible polynomial over `K⸨X⸩` with a root in level `d`
has only simple roots in the Puiseux field, since level `d` is separable over `K⸨X⸩`. -/
theorem nodup_aroots_of_aeval_eq_zero {d : ℕ+} [NeZero ((d : ℕ) : K)] (hP : Irreducible P)
    {x : level K d} (hx : aeval (x : puiseuxField K) P = 0) :
    (P.aroots (puiseuxField K)).Nodup := by
  rw [aeval_coe, ZeroMemClass.coe_eq_zero] at hx
  have hsep := Algebra.IsSeparable.isSeparable K⸨X⸩ x
  rw [IsSeparable, ← minpoly.eq_of_irreducible hP hx] at hsep
  exact nodup_roots (hsep.of_mul_left.map)

end TauCeti.puiseuxField
