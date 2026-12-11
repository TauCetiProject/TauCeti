/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.PowerBasis

/-!
# The constant coordinate of a power basis, and multiplication by the generator

An `R`-algebra `S` with a power basis `1, x, …, x ^ (d - 1)` retracts onto `R`: the coordinate
along `x ^ 0 = 1` is an `R`-linear map `S → R` sending `1` to `1`. So `R · 1` is a direct summand of
`S`, which is what it takes to descend a span over `S` back to a span over `R`
(`TauCeti.mem_of_mem_span_of_mem_span_range`).

Without a power basis, a root `x` of a monic polynomial `p` still has all its powers in the span of
`1, x, …, x ^ (p.natDegree - 1)` (`Polynomial.Monic.aeval_mem_span_pow`).

## Main statements

* `PowerBasis.exists_linearMap_apply_one`: an algebra with a power basis retracts onto its scalars.
* `PowerBasis.smul_mem_range_algebraMap_iff`: the scalars are saturated with respect to
  nonzerodivisors: for a nonzerodivisor `n`, `n • x` is a scalar if and only if `x` is.
* `PowerBasis.charpoly_lmul_gen`: multiplication by the generator of a power basis has
  characteristic polynomial the minimal polynomial of the generator. This is the endomorphism form
  of Mathlib's `charpoly_leftMulMatrix`.
* `PowerBasis.norm_gen_sub_algebraMap`: the norm of `pb.gen - a` for a scalar `a` is
  `(-1) ^ pb.dim` times the minimal polynomial of the generator evaluated at `a`.
* `Polynomial.Monic.aeval_mem_span_pow`: if `x` is a root of a monic polynomial `p`, every
  polynomial expression in `x` is a combination of the powers `x ^ i` with `i < p.natDegree`.
* `PowerBasis.roots_map_minpoly_eq_map_algHom`: in a domain `E`, the roots of the minimal
  polynomial of the generator are the images of the generator under the `R`-algebra embeddings
  `S →ₐ[R] E`, each counted once.
-/

public section

open Polynomial in
/-- If `x` is a root of a monic polynomial `p`, every polynomial expression in `x` is a combination
of the powers `x ^ i` with `i < p.natDegree`. This is Mathlib's `IsIntegral.mem_span_pow` for any
monic polynomial killing `x` instead of the minimal polynomial, over any commutative ring. -/
theorem Polynomial.Monic.aeval_mem_span_pow {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    {p : R[X]} (hp : p.Monic) {x : S} (hx : aeval x p = 0) (f : R[X]) :
    aeval x f ∈ Submodule.span R (Set.range fun i : Fin p.natDegree ↦ x ^ (i : ℕ)) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim f 0, map_zero]
    exact zero_mem _
  refine PowerBasis.mem_span_pow'.2 ⟨f %ₘ p, ?_, (aeval_modByMonic_eq_self_of_root hx).symm⟩
  exact (degree_modByMonic_lt f hp).trans_le degree_le_natDegree

/-- **An algebra with a power basis retracts onto its scalars**: the coordinate along
`pb.gen ^ 0 = 1` is an `R`-linear map `S → R` sending `1` to `1`. -/
theorem PowerBasis.exists_linearMap_apply_one {R S : Type*} [CommRing R] [Ring S] [Nontrivial S]
    [Algebra R S] (pb : PowerBasis R S) : ∃ t : S →ₗ[R] R, t 1 = 1 := by
  refine ⟨pb.basis.coord ⟨0, pb.dim_pos⟩, ?_⟩
  have h : pb.basis ⟨0, pb.dim_pos⟩ = 1 := by rw [pb.basis_eq_pow, pow_zero]
  rw [← h, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- **The scalars are saturated in an algebra with a power basis**: for a nonzerodivisor `n` of `R`,
`n • x` lies in the image of `R` if and only if `x` does. The coordinate of `x` along
`pb.gen ^ 0 = 1` is then a preimage of `x`. -/
theorem PowerBasis.smul_mem_range_algebraMap_iff {R S : Type*} [CommRing R] [Ring S]
    [Algebra R S] (pb : PowerBasis R S) {n : R} (hn : n ∈ nonZeroDivisors R) {x : S} :
    n • x ∈ Set.range (algebraMap R S) ↔ x ∈ Set.range (algebraMap R S) := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ⟨n * a, by rw [map_mul, ha, Algebra.smul_def]⟩⟩
  nontriviality S
  obtain ⟨t, ht⟩ := pb.exists_linearMap_apply_one
  have := Module.Free.of_basis pb.basis
  -- Applying the retraction `t` to `algebraMap R S c = n • x` gives `c = n * t x`.
  have hc' : c = n * t x := by
    simpa [Algebra.algebraMap_eq_smul_one, ht] using congr(t $hc)
  -- `S` is free, so the nonzerodivisor `n` acts injectively on it.
  refine ⟨t x, (isRegular_iff_mem_nonZeroDivisors.mpr hn).isSMulRegular (M := S) ?_⟩
  dsimp only
  rw [Algebra.smul_def, ← map_mul, ← hc', hc]

/-- For a power basis of `S` over `R`, the characteristic polynomial of multiplication by the
generator is the minimal polynomial of the generator. -/
theorem PowerBasis.charpoly_lmul_gen {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    [Module.Free R S] [Module.Finite R S] (pb : PowerBasis R S) :
    (Algebra.lmul R S pb.gen).charpoly = minpoly R pb.gen := by
  rw [← LinearMap.charpoly_toMatrix _ pb.basis, ← Algebra.leftMulMatrix_apply,
    charpoly_leftMulMatrix]

open Polynomial in
/-- For a power basis of `S` over `R` and `a : R`, the norm of `pb.gen - algebraMap R S a` is
`(-1) ^ pb.dim` times the minimal polynomial of the generator evaluated at `a`. -/
theorem PowerBasis.norm_gen_sub_algebraMap {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (pb : PowerBasis R S) (a : R) :
    Algebra.norm R (pb.gen - algebraMap R S a) = (-1) ^ pb.dim * (minpoly R pb.gen).eval a := by
  nontriviality R
  have := Module.Free.of_basis pb.basis
  have := Module.Finite.of_basis pb.basis
  have h : Algebra.lmul R S (pb.gen - algebraMap R S a) =
      (-1 : R) • (algebraMap R (Module.End R S) a - Algebra.lmul R S pb.gen) := by
    ext; simp [Algebra.algebraMap_eq_smul_one]
  rw [← pb.charpoly_lmul_gen, LinearMap.eval_charpoly, Algebra.norm_apply, h, LinearMap.det_smul,
    pb.finrank]

open Polynomial in
/-- The roots in a domain `E` of the minimal polynomial of the generator of a power basis are the
images of the generator under the `R`-algebra embeddings `S →ₐ[R] E`, each counted once, for any
numbering `e` of the embeddings by `Fin pb.dim`. -/
theorem PowerBasis.roots_map_minpoly_eq_map_algHom {R S E : Type*} [CommRing R] [Ring S]
    [CommRing E] [IsDomain E] [Algebra R S] [Algebra R E] (pb : PowerBasis R S)
    (e : Fin pb.dim ≃ (S →ₐ[R] E)) :
    ((minpoly R pb.gen).map (algebraMap R E)).roots =
      Finset.univ.val.map fun i ↦ e i pb.gen := by
  have := (algebraMap R E).domain_nontrivial
  have hrnodup : (Finset.univ.val.map fun i ↦ e i pb.gen).Nodup := by
    rw [Multiset.nodup_map_iff_of_injective]
    · exact Finset.univ.nodup
    · intro i j hij
      exact e.injective (pb.algHom_ext hij)
  have hle : Finset.univ.val.map (fun i ↦ e i pb.gen) ≤
      ((minpoly R pb.gen).map (algebraMap R E)).roots :=
    (Multiset.le_iff_subset hrnodup).2 (by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
      exact (pb.liftEquiv' (e i)).property)
  refine (Multiset.eq_of_le_of_card_le hle ?_).symm
  rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  exact (card_roots' _).trans (by
    rw [(minpoly.monic pb.isIntegral_gen).natDegree_map (algebraMap R E), pb.natDegree_minpoly])
