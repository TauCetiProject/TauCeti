/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.RepresentationTheory.Irreducible.Absolute
public import TauCeti.RepresentationTheory.Subrepresentation
import Mathlib.Algebra.Module.Submodule.EqLocus
import TauCeti.LinearAlgebra.Eigenspace.Involution
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Irreducible

/-!
# Absolute irreducibility from an operator of rank one

Let `k` be a commutative semiring in which nonzero factors cancel, for instance `ℕ` or an integral
domain. Let `ρ` be a representation of a monoid `G` on a free `k`-module, generated as a
representation by a vector `e`. If some `a : k[G]` acts by a nonzero operator with image contained
in the span of `e`, then the only equivariant endomorphisms of `ρ` are the scalars
(`Representation.algebraMap_intertwiningMap_bijective_of_asAlgebraHom_eq_smul`).

Indeed, for an equivariant endomorphism `f`, write `a · v = c • e ≠ 0` and `a · f v = d • e`.
Commuting `f` with `a` gives `c • f e = d • e`, hence `c • f x = d • x` for every `x` by cyclicity.
Taking the `i`-th coordinate at the `i`-th basis vector shows that `c` divides `d`. Writing
`d = c * r` and cancelling `c` gives `f x = r • x`, with no finiteness or irreducibility assumption.

Over a field, if `ρ` is irreducible, then every nonzero vector generates it, so an element of
`k[G]` that acts by a nonzero operator with values in any line is enough
(`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_asAlgebraHom_eq_smul`).

If `ρ` is irreducible and finite-dimensional and the `k`-span of the operators `ρ g` contains an
operator of rank one, then `ρ` is absolutely irreducible: this span is the image of `k[G]`, so by
the criterion for irreducible representations the equivariant endomorphisms of `ρ` are the scalars,
and the density theorem gives that the operators `ρ g` span `End_k(V)`.

In dimension two this gives the criterion that irreducibility and absolute irreducibility agree
as soon as some operator `ρ g` is not a scalar but has an eigenvalue `a ∈ k`: then `ρ g - a` has
rank one. In particular an involution `ρ g` other than `± 1` has the eigenvalue `1`. This is how
complex conjugation makes odd irreducible two-dimensional Galois representations absolutely
irreducible in characteristic other than two.

## Main results

* `Representation.algebraMap_intertwiningMap_bijective_of_asAlgebraHom_eq_smul`: on a free module
  over a commutative semiring with cancellation by nonzero factors, a nonzero operator from the
  monoid algebra with image in the span of a cyclic vector forces every equivariant endomorphism
  to be scalar.
* `Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_asAlgebraHom_eq_smul`: the
  same for an irreducible representation over a field and an operator with values in any line.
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
open scoped MonoidAlgebra

namespace Representation

/-- **A rank-one operator from the monoid algebra forces scalar equivariant endomorphisms.**
Let `ρ` be a representation on a free module over a commutative semiring in which nonzero factors
cancel. If `e` is cyclic and some `a : k[G]` acts nontrivially with image contained in the span
of `e`, then `algebraMap k (IntertwiningMap ρ ρ)` is bijective. -/
theorem algebraMap_intertwiningMap_bijective_of_asAlgebraHom_eq_smul
    {k G V : Type*} [CommSemiring k] [IsCancelMulZero k] [Monoid G] [AddCommMonoid V] [Module k V]
    [Module.Free k V] {ρ : Representation k G V} {a : k[G]} {e : V}
    (he : cyclicSubrepresentation ρ e = ⊤) (ha : ∀ v, ∃ c : k, ρ.asAlgebraHom a v = c • e)
    (ha0 : ρ.asAlgebraHom a ≠ 0) :
    Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)) := by
  obtain ⟨v, hv⟩ := DFunLike.exists_ne ha0
  obtain ⟨c, hc⟩ := ha v
  rw [hc, LinearMap.zero_apply, smul_ne_zero_iff] at hv
  have : Nontrivial V := nontrivial_of_ne e 0 hv.2
  have hscalar (r : k) (x : V) : algebraMap k (IntertwiningMap ρ ρ) r x = r • x := by
    simp only [IntertwiningMap.algebraMap_apply, IntertwiningMap.smul_apply,
      IntertwiningMap.coe_one, id_eq]
  refine ⟨fun r s hrs ↦ eq_of_smul_eq_smul fun x : V ↦ ?_, fun f ↦ ?_⟩
  · simpa only [hscalar] using DFunLike.congr_fun hrs x
  · obtain ⟨d, hd⟩ := ha (f v)
    have hfe : c • f e = d • e := by rw [← hd, ← f.apply_asAlgebraHom, hc, map_smul]
    have hfx (x : V) : c • f x = d • x := by
      have hmem (y : V) :
          y ∈ (c • f.toLinearMap).eqLocus (d • LinearMap.id) ↔ c • f y = d • y := by
        simp only [LinearMap.mem_eqLocus, LinearMap.smul_apply, LinearMap.id_apply,
          IntertwiningMap.toLinearMap_apply]
      refine (hmem x).mp <| mem_of_mem_cyclicSubrepresentation (ρ := ρ) (v := e)
        (fun g ↦ (hmem _).mpr ?_) (he ▸ Subrepresentation.mem_top)
      simpa only [f.isIntertwining, map_smul] using congrArg (ρ g) hfe
    -- A diagonal coordinate recovers the scalar even when `c` is not a unit.
    obtain ⟨r, rfl⟩ : c ∣ d := by
      let b := Module.Free.chooseBasis k V
      obtain ⟨i⟩ := b.index_nonempty
      have h := b.dvd_coord_smul i (f (b i)) c
      rw [hfx, map_smul] at h
      simpa using h
    refine ⟨r, DFunLike.ext _ _ fun x ↦ ?_⟩
    rw [hscalar]
    exact smul_right_injective V hv.1 ((hfx x).trans (mul_smul c r x)).symm

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

/-- **A rank-one element of the monoid algebra, for an irreducible representation.** Let `ρ` be an
irreducible representation over any field. If some `a : k[G]` maps every vector into the line of a
vector `e` and does not act by zero, then `algebraMap k (IntertwiningMap ρ ρ)` is bijective. -/
theorem IsIrreducible.algebraMap_intertwiningMap_bijective_of_asAlgebraHom_eq_smul
    (hρ : ρ.IsIrreducible) {a : k[G]} {e : V}
    (ha : ∀ v, ∃ c : k, ρ.asAlgebraHom a v = c • e) (ha0 : ρ.asAlgebraHom a ≠ 0) :
    Function.Bijective (algebraMap k (IntertwiningMap ρ ρ)) := by
  have he : e ≠ 0 := by
    rintro rfl
    refine ha0 (LinearMap.ext fun v ↦ ?_)
    obtain ⟨c, hc⟩ := ha v
    rw [hc, smul_zero, LinearMap.zero_apply]
  refine _root_.Representation.algebraMap_intertwiningMap_bijective_of_asAlgebraHom_eq_smul
    (Subrepresentation.toSubmodule_injective ?_) ha ha0
  rw [toSubmodule_cyclicSubrepresentation, IsIrreducible.span_range_apply_eq_top he,
    Subrepresentation.toSubmodule_top]

/-- **An operator of rank one forces absolute irreducibility.** An irreducible finite-dimensional
representation over any field is absolutely irreducible as soon as the `k`-span of its operators
contains an operator `T` of rank one. -/
theorem isAbsolutelyIrreducible_of_mem_span_of_finrank_range_eq_one [FiniteDimensional k V]
    (hρ : ρ.IsIrreducible) {T : Module.End k V} (hT : T ∈ Submodule.span k (Set.range ρ))
    (hT1 : finrank k (LinearMap.range T) = 1) : ρ.IsAbsolutelyIrreducible := by
  -- `T` is the action of an element `a` of the monoid algebra, and its range is the line of `e`.
  rw [← toSubmodule_range_asAlgebraHom, Subalgebra.mem_toSubmodule, AlgHom.mem_range] at hT
  obtain ⟨a, rfl⟩ := hT
  obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp hT1.ge)
  have hrange := eq_span_singleton_of_mem_of_finrank_eq_one hT1 he he0
  refine hρ.isAbsolutelyIrreducible_of_algebraMap_intertwiningMap_surjective
    (hρ.algebraMap_intertwiningMap_bijective_of_asAlgebraHom_eq_smul (a := a) (e := e)
      (fun v ↦ ?_) fun h0 ↦ ?_).surjective
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hrange.le (LinearMap.mem_range_self _ v))
    exact ⟨c, hc.symm⟩
  · rw [h0, LinearMap.range_zero, finrank_bot] at hT1
    exact zero_ne_one hT1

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
