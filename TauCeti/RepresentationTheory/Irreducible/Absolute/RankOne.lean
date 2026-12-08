/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import TauCeti.RepresentationTheory.Irreducible

/-!
# Absolute irreducibility from an operator of rank one

Let `ρ` be an irreducible finite-dimensional representation of a monoid over a field `k`. If the
`k`-span of the operators `ρ g` contains an operator `T` of rank one, then `ρ` is absolutely
irreducible: an operator `f` commuting with `ρ` commutes with `T`, so it preserves the line
`range T` and acts on it by a scalar `a`; then `f - a` is an equivariant map with a nonzero
kernel, which vanishes by Schur's lemma. The commutant of `ρ` is therefore `k`, and the density
theorem gives that the operators `ρ g` span `End_k(V)`. No hypothesis on `k` is needed.

In dimension two this gives the criterion that irreducibility and absolute irreducibility agree
as soon as some operator `ρ g` is not a scalar but has an eigenvalue in `k`: then `ρ g - a` has
rank one. In particular an involution `ρ g` other than `± 1` has the eigenvalue `1`. This is how
complex conjugation makes odd irreducible two-dimensional Galois representations absolutely
irreducible.

## Main results

* `Representation.isAbsolutelyIrreducible_of_mem_span_of_finrank_range_eq_one`: an irreducible
  finite-dimensional representation whose image spans an operator of rank one is absolutely
  irreducible.
* `Representation.isAbsolutelyIrreducible_of_hasEigenvalue_of_finrank_eq_two`: in dimension two,
  an irreducible representation with a nonscalar operator `ρ g` having an eigenvalue in `k` is
  absolutely irreducible.
* `Representation.isAbsolutelyIrreducible_of_mul_self_eq_one_of_finrank_eq_two`: in dimension two,
  an irreducible representation with an involution `ρ g ≠ ± 1` is absolutely irreducible.

## References

* J.-P. Serre, *Sur les représentations modulaires de degré 2 de Gal(ℚ-bar/ℚ)*,
  Duke Math. J. 54 (1987), 179–230, §1.1 and §3.3.
-/

public section

open Module

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

/-- **An operator of rank one forces absolute irreducibility.** An irreducible finite-dimensional
representation over any field is absolutely irreducible as soon as the `k`-span of its operators
contains an operator `T` of rank one. -/
theorem isAbsolutelyIrreducible_of_mem_span_of_finrank_range_eq_one [FiniteDimensional k V]
    (hρ : ρ.IsIrreducible) {T : Module.End k V} (hT : T ∈ Submodule.span k (Set.range ρ))
    (hT1 : finrank k (LinearMap.range T) = 1) : ρ.IsAbsolutelyIrreducible := by
  refine ⟨hρ.finrank_pos, span_range_eq_top_of_algebraMap_intertwiningMap_surjective hρ
    fun f ↦ ?_⟩
  -- `f` commutes with every operator in the span of the image, in particular with `T`.
  have hcomm : ∀ S ∈ Submodule.span k (Set.range ρ), f.toLinearMap * S = S * f.toLinearMap := by
    intro S hS
    induction hS using Submodule.span_induction with
    | mem S hS =>
      obtain ⟨g, rfl⟩ := hS
      exact f.isIntertwining' g
    | zero => simp
    | add S S' _ _ hS hS' => rw [mul_add, add_mul, hS, hS']
    | smul a S _ hS => rw [mul_smul_comm, smul_mul_assoc, hS]
  -- `f` preserves the line `range T`, so it acts on a nonzero vector `u` of it by a scalar `a`.
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp hT1.ge)
  have hfu : f u ∈ LinearMap.range T := by
    obtain ⟨x, rfl⟩ := hu
    exact ⟨f x, (LinearMap.congr_fun (hcomm T hT) x).symm⟩
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨u, hu⟩ : LinearMap.range T)
    (by simpa using hu0)).mp hT1 ⟨f u, hfu⟩
  refine ⟨a, ?_⟩
  -- `f - a` is an equivariant map killing `u ≠ 0`, so it vanishes by Schur's lemma.
  have := hρ
  have hker : (f - algebraMap k (IntertwiningMap ρ ρ) a) u = 0 := by
    have hau := congrArg Subtype.val ha
    simp only [SetLike.val_smul] at hau
    simp [hau]
  rcases IsIrreducible.bijective_or_eq_zero (f - algebraMap k (IntertwiningMap ρ ρ) a) with h | h
  · exact absurd (h.injective (hker.trans (map_zero _).symm)) hu0
  · exact (sub_eq_zero.mp h).symm

/-- **A nonscalar operator with an eigenvalue in dimension two.** A two-dimensional irreducible
representation over any field is absolutely irreducible as soon as some operator `ρ g` has an
eigenvalue `a ∈ k` without being the scalar `a`: then `ρ g - a` has rank one. -/
theorem isAbsolutelyIrreducible_of_hasEigenvalue_of_finrank_eq_two (hρ : ρ.IsIrreducible)
    (hdim : finrank k V = 2) {g : G} {a : k} (ha : Module.End.HasEigenvalue (ρ g) a)
    (hne : ρ g ≠ algebraMap k (Module.End k V) a) : ρ.IsAbsolutelyIrreducible := by
  have : FiniteDimensional k V := Module.finite_of_finrank_eq_succ hdim
  let T : Module.End k V := ρ g - algebraMap k (Module.End k V) a
  have hT : T ∈ Submodule.span k (Set.range ρ) := by
    refine Submodule.sub_mem _ (Submodule.subset_span ⟨g, rfl⟩) ?_
    rw [Algebra.algebraMap_eq_smul_one, ← map_one ρ]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨1, rfl⟩)
  -- `T ≠ 0` has a nonzero kernel, the `a`-eigenspace, so in dimension two its range is a line.
  have hker : 0 < finrank k (LinearMap.ker T) := Submodule.one_le_finrank_iff.mpr <| by
    rw [show T = ρ g - a • 1 from congrArg (ρ g - ·) (Algebra.algebraMap_eq_smul_one a),
      ← Module.End.eigenspace_def]
    exact Module.End.hasEigenvalue_iff.mp ha
  have hrange : 0 < finrank k (LinearMap.range T) :=
    Submodule.one_le_finrank_iff.mpr fun h ↦ hne (sub_eq_zero.mp (LinearMap.range_eq_bot.mp h))
  have hsum := LinearMap.finrank_range_add_finrank_ker T
  exact isAbsolutelyIrreducible_of_mem_span_of_finrank_range_eq_one hρ hT (by omega)

/-- **An involution other than `± 1` in dimension two.** A two-dimensional irreducible
representation over any field is absolutely irreducible as soon as some operator `ρ g` is an
involution different from `1` and `-1`: it then has the eigenvalue `1`, since
`(ρ g - 1)(ρ g + 1) = 0` with `ρ g + 1 ≠ 0`. -/
theorem isAbsolutelyIrreducible_of_mul_self_eq_one_of_finrank_eq_two (hρ : ρ.IsIrreducible)
    (hdim : finrank k V = 2) {g : G} (hg : ρ g * ρ g = 1) (hg₁ : ρ g ≠ 1) (hg₂ : ρ g ≠ -1) :
    ρ.IsAbsolutelyIrreducible := by
  refine isAbsolutelyIrreducible_of_hasEigenvalue_of_finrank_eq_two hρ hdim (a := 1) ?_
    (by simpa using hg₁)
  -- A vector `(ρ g + 1) x ≠ 0` is fixed by `ρ g`.
  obtain ⟨x, hx⟩ : ∃ x, (ρ g + 1) x ≠ 0 := by
    by_contra! h
    exact hg₂ (eq_neg_of_add_eq_zero_left (LinearMap.ext h))
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := (ρ g + 1) x)
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, hx⟩
  have := LinearMap.congr_fun hg x
  simp only [mul_apply_eq_comp, one_apply_eq_self] at this
  simp [this, add_comm]

end Representation
