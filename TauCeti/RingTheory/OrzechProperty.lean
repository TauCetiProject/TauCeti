/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.OrzechProperty
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Kernels and bijectivity over rings with the Orzech property

Over a ring with the Orzech property, a surjective endomorphism of a finitely generated module is
injective. This file records the form of that fact used to identify kernels: if a surjection
`φ : X ↠ P` onto a finitely generated module kills a submodule `L`, and `P` is abstractly isomorphic
to `X ⧸ L`, then the kernel of `φ` is exactly `L`.

If a surjective endomorphism `f` of `M` maps a submodule `N` into itself and `M ⧸ N` is finitely
generated, then `f` induces an injective endomorphism of `M ⧸ N`, so `f` maps `N` onto itself.

It also records that an endomorphism that is multiplication by a unit on each member of a spanning
family of submodules is bijective. There the module need not be finitely generated, and the
submodules need not be independent.

A surjection from a finite free module onto any module whose rank is not smaller is bijective.
Mathlib's `OrzechProperty.bijective_of_surjective_of_finrank_le` asks for a free target.

## Main results

* `OrzechProperty.ker_eq_of_surjective`: a surjection `X ↠ P ≅ X ⧸ L` whose kernel contains `L`
  has kernel `L`.
* `OrzechProperty.linearIndependent_of_span_eq_top`: over a ring with the Orzech property, in a
  finitely generated module containing a linearly independent family indexed by `ι`, every
  spanning family indexed by `ι` is linearly independent.
* `Submodule.map_eq_iff_mapsTo_of_surjective`: a surjective endomorphism that maps a submodule
  with finitely generated quotient into itself maps it onto itself.
* `Submodule.isUnit_restrict_and_mapQ`: over a ring with the Orzech property, an automorphism
  preserving a submodule with finitely generated quotient induces automorphisms on both pieces.
* `LinearMap.bijective_of_forall_mem_eq_units_smul`: an endomorphism that is multiplication by a
  unit on each member of a spanning family of submodules is bijective.
* `Function.Surjective.bijective_of_finrank_le`: a surjection `M ↠ N` from a finite free module
  with `finrank M ≤ finrank N` is bijective.

## References

* [Stacks Project, Tag 05G8](https://stacks.math.columbia.edu/tag/05G8)
-/

public section

/-- A surjection `φ : X ↠ P` onto a finite module over a ring with the Orzech property, whose
kernel contains `L` and whose target is isomorphic to `X ⧸ L`, has kernel exactly `L`. -/
theorem OrzechProperty.ker_eq_of_surjective {R : Type*} [Ring R] [OrzechProperty R]
    {X P : Type*} [AddCommGroup X] [Module R X] [AddCommGroup P] [Module R P] [Module.Finite R P]
    {L : Submodule R X} {φ : X →ₗ[R] P} (hφ : Function.Surjective φ) (hL : L ≤ LinearMap.ker φ)
    (e : P ≃ₗ[R] X ⧸ L) : LinearMap.ker φ = L := by
  refine le_antisymm (fun x hx ↦ ?_) hL
  have hinj : Function.Injective (L.liftQ φ hL) :=
    injective_of_surjective_of_injective e.symm.toLinearMap _ e.symm.injective
      (by rw [← LinearMap.range_eq_top, Submodule.range_liftQ, LinearMap.range_eq_top]; exact hφ)
  rw [← Submodule.Quotient.mk_eq_zero]
  exact hinj (by simpa using hx)

/-- If `v` is a linearly independent family in a finite module over a ring with the Orzech
property, then any spanning family `d` indexed by the same type is linearly independent. -/
theorem OrzechProperty.linearIndependent_of_span_eq_top {R M ι : Type*} [Semiring R]
    [OrzechProperty R] [AddCommMonoid M] [Module R M] [Module.Finite R M]
    {v d : ι → M} (hv : LinearIndependent R v)
    (hd : Submodule.span R (Set.range d) = ⊤) : LinearIndependent R d := by
  rw [← Finsupp.range_linearCombination, LinearMap.range_eq_top] at hd
  exact OrzechProperty.injective_of_surjective_of_injective (Finsupp.linearCombination R v) _ hv hd

/-- Over a ring with the Orzech property, let `f` be a surjective endomorphism of `M` and `N` a
submodule with finitely generated quotient. Then `f` maps `N` onto itself as soon as it maps `N`
into itself. -/
theorem Submodule.map_eq_iff_mapsTo_of_surjective {R M : Type*} [Ring R] [OrzechProperty R]
    [AddCommGroup M] [Module R M] {N : Submodule R M} [Module.Finite R (M ⧸ N)] {f : M →ₗ[R] M}
    (hf : Function.Surjective f) : N.map f = N ↔ Set.MapsTo f N N := by
  refine ⟨fun h x hx ↦ h ▸ mem_map_of_mem hx, fun h ↦ ?_⟩
  have hinj := OrzechProperty.injective_of_surjective_endomorphism _ (mapQ_surjective _ _ f h hf)
  conv_lhs => rw [← le_antisymm ((mapQ_injective_iff _ _ _ h).mp hinj) h]
  exact map_comap_eq_of_surjective hf N

/-- Over a semiring with the Orzech property, a surjection from a finite free module onto a module
of at least the same rank is bijective. Freeness of the target is not assumed: it follows from the
bijectivity. -/
theorem Function.Surjective.bijective_of_finrank_le {R M N : Type*} [Semiring R]
    [OrzechProperty R] [AddCommMonoid M] [Module R M] [Module.Free R M] [Module.Finite R M]
    [AddCommMonoid N] [Module R N] {f : M →ₗ[R] N} (hf : Function.Surjective f)
    (h : Module.finrank R M ≤ Module.finrank R N) : Function.Bijective f := by
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R M
    exact ⟨Function.injective_of_subsingleton f, hf⟩
  have : Module.Finite R N := .of_surjective f hf
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank h
  exact OrzechProperty.bijective_of_surjective_of_injective _ f
    ((Module.finBasis R M).injective_constr_of_linearIndependent (R₂ := ℕ) hv) hf

/-- Over a ring with the Orzech property, an invertible endomorphism induces invertible maps
on a stable submodule and its quotient whenever the quotient is finitely generated. -/
theorem Submodule.isUnit_restrict_and_mapQ {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [OrzechProperty R] (p : Submodule R M) [Module.Finite R (M ⧸ p)]
    {f : M →ₗ[R] M} (hp : p ≤ p.comap f) (hf : IsUnit f) :
    IsUnit (f.restrict hp) ∧ IsUnit (p.mapQ p f hp) := by
  rw [Module.End.isUnit_iff] at hf ⊢
  have hq := OrzechProperty.bijective_of_surjective_endomorphism _
    (p.mapQ_surjective p f hp hf.surjective)
  have hpre := (p.mapQ_injective_iff p f hp).mp hq.injective
  have hb : Set.BijOn f (p.comap f) p := hf.bijOn_preimage
  rw [le_antisymm hpre hp] at hb
  exact ⟨(LinearMap.bijective_restrict_iff _).2 hb, (Module.End.isUnit_iff _).mpr hq⟩

namespace LinearMap

variable {k M ι : Type*} [Semiring k] [OrzechProperty k] [AddCommMonoid M] [Module k M]

/-- Over a semiring with the Orzech property, an endomorphism that is multiplication by a unit on
each member of a spanning family of submodules is bijective. -/
theorem bijective_of_forall_mem_eq_units_smul {V : ι → Submodule k M} (hspan : ⨆ i, V i = ⊤)
    {φ : M →ₗ[k] M} {c : ι → kˣ} (hφ : ∀ i, ∀ v ∈ V i, φ v = (c i : k) • v) :
    Function.Bijective φ := by
  -- The map `φ` sends the span of elements of the submodules `V i` onto itself.
  have hmap (s : Set M) (hs : ∀ v ∈ s, ∃ i, v ∈ V i) :
      (Submodule.span k s).map φ = Submodule.span k s := by
    rw [Submodule.map_span]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 fun v hv ↦ ?_)
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨i, hi⟩ := hs v hv
      rw [hφ i v hi]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hv)
    · obtain ⟨i, hi⟩ := hs v hv
      have hv' : (((c i)⁻¹ : kˣ) : k) • φ v = v := by
        rw [hφ i v hi, smul_smul, Units.inv_mul, one_smul]
      exact hv' ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, hv, rfl⟩)
  refine ⟨fun w w' hw ↦ ?_, ?_⟩
  · -- Both elements are in a finitely generated submodule of this form.
    obtain ⟨f, hf, hfw⟩ :=
      (Submodule.mem_iSup_iff_exists_finsupp V w).1 (hspan ▸ Submodule.mem_top)
    obtain ⟨f', hf', hfw'⟩ :=
      (Submodule.mem_iSup_iff_exists_finsupp V w').1 (hspan ▸ Submodule.mem_top)
    let N := Submodule.span k (Set.range f ∪ Set.range f')
    have : Module.Finite k N :=
      Module.Finite.span_of_finite k (f.finite_range.union f'.finite_range)
    have hN : N.map φ = N := hmap _ <| by
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      exacts [⟨i, hf i⟩, ⟨i, hf' i⟩]
    have hsurj : Function.Surjective (φ.restrict fun v hv ↦ hN.le ⟨v, hv, rfl⟩) := by
      rintro ⟨y, hy⟩
      obtain ⟨v, hv, hvy⟩ := hN.ge hy
      exact ⟨⟨v, hv⟩, Subtype.ext hvy⟩
    have hwN : w ∈ N := hfw ▸ N.sum_mem fun i _ ↦ Submodule.subset_span (.inl ⟨i, rfl⟩)
    have hwN' : w' ∈ N := hfw' ▸ N.sum_mem fun i _ ↦ Submodule.subset_span (.inr ⟨i, rfl⟩)
    exact congrArg Subtype.val <| OrzechProperty.injective_of_surjective_endomorphism _ hsurj
      (a₁ := ⟨w, hwN⟩) (a₂ := ⟨w', hwN'⟩) (Subtype.ext hw)
  · have htop : Submodule.span k (⋃ i, (V i : Set M)) = ⊤ := by
      rw [← Submodule.iSup_eq_span, hspan]
    rw [← range_eq_top, ← Submodule.map_top, ← htop]
    exact hmap _ fun v hv ↦ Set.mem_iUnion.1 hv

end LinearMap
