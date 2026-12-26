/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import TauCeti.LinearAlgebra.Eigenspace.Involution
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Irreducible

/-!
# Absolute irreducibility from an operator of rank one

Let `ρ` be an irreducible finite-dimensional representation of a monoid over a field `k`. If the
`k`-span of the operators `ρ g` contains an operator `T` of rank one, then `ρ` is absolutely
irreducible: an operator `f` commuting with `ρ` commutes with `T`, so it preserves the line
`range T` and acts on it by a scalar `a`; this eigenvalue `a` of `f` makes `f = a` by
Schur's lemma (`Representation.IsIrreducible.forall_apply_eq_smul_of_hasEigenvalue`). The
commutant of `ρ` is therefore `k`, and the density theorem gives that the operators `ρ g` span
`End_k(V)`. No hypothesis on `k` is needed.

The same argument applies without a bound on the dimension of `ρ` when the operator is the action of
an element of the monoid algebra with values in a line: the equivariant endomorphisms of `ρ` are
then the scalars
(`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_asAlgebraHom_eq_smul`).

In dimension two this gives the criterion that irreducibility and absolute irreducibility agree
as soon as some operator `ρ g` is not a scalar but has an eigenvalue in `k`: then `ρ g - a` has
rank one. In particular an involution `ρ g` other than `± 1` has the eigenvalue `1`. This is how
complex conjugation makes odd irreducible two-dimensional Galois representations absolutely
irreducible.

## Main results

* `Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_asAlgebraHom_eq_smul`: an
  irreducible representation on which some element of the monoid algebra acts by a nonzero operator
  with values in a line has only the scalars as equivariant endomorphisms.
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

open scoped MonoidAlgebra in
/-- **A rank-one element of the monoid algebra forces scalar equivariant endomorphisms.** Let `ρ` be
an irreducible representation over any field. If some `a : k[G]` maps every vector into the line of
a vector `e` and does not act by zero, then `algebraMap k (IntertwiningMap ρ ρ)` is bijective. -/
theorem IsIrreducible.algebraMap_intertwiningMap_bijective_of_asAlgebraHom_eq_smul
    (hρ : ρ.IsIrreducible) {a : k[G]} {e : V}
    (ha : ∀ v, ∃ c : k, ρ.asAlgebraHom a v = c • e) (ha0 : ρ.asAlgebraHom a ≠ 0) :
    Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)) := by
  obtain ⟨v, hv⟩ : ∃ v, ρ.asAlgebraHom a v ≠ 0 := by
    by_contra! h
    exact ha0 (LinearMap.ext h)
  obtain ⟨c, hc⟩ := ha v
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hv (by rw [hc, zero_smul])
  refine ⟨fun x y hxy ↦ ?_, fun f ↦ ?_⟩
  · have h := DFunLike.congr_fun hxy (ρ.asAlgebraHom a v)
    simp only [IntertwiningMap.algebraMap_apply, IntertwiningMap.smul_apply,
      IntertwiningMap.coe_one, id_eq] at h
    exact smul_left_injective k hv h
  · -- `f` commutes with `a`, so it multiplies the nonzero vector `a v` of the line of `e` by a
    -- scalar. This scalar is an eigenvalue of `f`, and `f` is equal to it by Schur's lemma.
    obtain ⟨d, hd⟩ := ha (f v)
    have hf : f (ρ.asAlgebraHom a v) = (d * c⁻¹) • ρ.asAlgebraHom a v := by
      rw [f.apply_asAlgebraHom, hd, hc, mul_smul, inv_smul_smul₀ hc0]
    have hev : Module.End.HasEigenvalue f.toLinearMap (d * c⁻¹) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hf, hv⟩
    refine ⟨d * c⁻¹, IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)⟩
    simpa [IntertwiningMap.algebraMap_apply] using
      (hρ.forall_apply_eq_smul_of_hasEigenvalue f.toLinearMap f.isIntertwining hev x).symm

/-- **An operator of rank one forces absolute irreducibility.** An irreducible finite-dimensional
representation over any field is absolutely irreducible as soon as the `k`-span of its operators
contains an operator `T` of rank one. -/
theorem isAbsolutelyIrreducible_of_mem_span_of_finrank_range_eq_one [FiniteDimensional k V]
    (hρ : ρ.IsIrreducible) {T : Module.End k V} (hT : T ∈ Submodule.span k (Set.range ρ))
    (hT1 : finrank k (LinearMap.range T) = 1) : ρ.IsAbsolutelyIrreducible := by
  refine hρ.isAbsolutelyIrreducible_of_algebraMap_intertwiningMap_surjective
    fun f ↦ ?_
  -- `f` commutes with every operator in the span of the image, in particular with `T`.
  have hcomm := Commute.span_right (R := k) (x := f.toLinearMap) (s := Set.range ρ)
    (by rintro _ ⟨g, rfl⟩; exact f.isIntertwining' g)
  -- `f` preserves the line `range T`, so it acts on a nonzero vector `u` of it by a scalar `a`.
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp hT1.ge)
  have hfu : f u ∈ LinearMap.range T := by
    obtain ⟨x, rfl⟩ := hu
    exact ⟨f x, (LinearMap.congr_fun (hcomm T hT).eq x).symm⟩
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨u, hu⟩ : LinearMap.range T)
    (by simpa using hu0)).mp hT1 ⟨f u, hfu⟩
  -- So `a` is an eigenvalue of `f`, and `f = a` by Schur's lemma through an eigenvalue.
  have hev : Module.End.HasEigenvalue f.toLinearMap a :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using (congrArg Subtype.val ha).symm), hu0⟩
  refine ⟨a, IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_)⟩
  simpa [IntertwiningMap.algebraMap_apply] using
    (hρ.forall_apply_eq_smul_of_hasEigenvalue f.toLinearMap f.isIntertwining hev x).symm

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
involution different from `1` and `-1`: it then has the eigenvalue `1`, since an involution whose
`1`-eigenspace is trivial is `-1` (`Module.End.eq_neg_smul_one_of_eigenspace_eq_bot`). -/
theorem isAbsolutelyIrreducible_of_mul_self_eq_one_of_finrank_eq_two (hρ : ρ.IsIrreducible)
    (hdim : finrank k V = 2) {g : G} (hg : ρ g * ρ g = 1) (hg₁ : ρ g ≠ 1) (hg₂ : ρ g ≠ -1) :
    ρ.IsAbsolutelyIrreducible := by
  have hinv : Function.Involutive (ρ g) := LinearMap.congr_fun hg
  refine isAbsolutelyIrreducible_of_hasEigenvalue_of_finrank_eq_two hρ hdim (a := 1)
    (Module.End.hasEigenvalue_iff.mpr fun hb ↦ hg₂ ?_) (by simpa using hg₁)
  simpa using Module.End.eq_neg_smul_one_of_eigenspace_eq_bot hinv (one_mul 1) hb

end Representation
