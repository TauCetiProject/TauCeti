/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.RepresentationTheory.GaloisDescent.Discrete
import TauCeti.RepresentationTheory.GaloisDescent.Span

/-!
# Galois descent for submodules of semilinear representations

For a semilinear representation `ρ` of a Galois group on an `L`-vector space `V` over `k`,
every Galois-stable `L`-submodule `S ≤ V` is spanned over `L` by `S ∩ ρ.invariants`, both for a
finite group `G` acting faithfully on `L` and for an arbitrary Galois extension `L / k` when `ρ`
is smooth. Conversely, any `k`-subspace `W ≤ ρ.invariants` is recovered as the invariant part of
its `L`-span, with no smoothness or dimension assumption.

## Main results

* `TauCeti.GaloisDescent.span_restrictScalars_inf_invariants_eq`: a `G`-stable `L`-submodule is
  spanned over `L` by its `G`-invariants (finite faithful action).
* `TauCeti.GaloisDescent.span_restrictScalars_inf_invariants_eq_of_isGalois`: a `Gal(L/k)`-stable
  `L`-submodule of a smooth representation is spanned over `L` by its invariants.
* `TauCeti.GaloisDescent.span_restrictScalars_inf_invariants_eq_self_of_isGalois`: the
  `Gal(L/k)`-invariants in the `L`-span of `W ≤ ρ.invariants` equal `W` (any Galois extension).
* `TauCeti.GaloisDescent.mem_span_iff_mem_of_le_invariants_of_isGalois`: an invariant vector lies
  in the `L`-span of `W ≤ ρ.invariants` iff it lies in `W`.

## Provenance

Motivated by Galois descent of invariant subspaces and fixed-point spans in the `grh-lean`
reference formalization (Apache 2.0).

## References

* J. S. Milne, *Algebraic Groups* (2017), Appendix A.64 (Galois descent).
-/

public section

namespace TauCeti.GaloisDescent

section FiniteSpan

variable {k G L V : Type*} [CommRing k] [Group G] [Field L] [SMul k L]
variable [MulSemiringAction G L] [FaithfulSMul G L] [Finite G]
variable [AddCommGroup V] [Module k V] [Module L V] [IsScalarTower k L V]

/-- Every `G`-stable `L`-submodule of a semilinear representation of a finite group `G` acting
faithfully on `L` is spanned over `L` by its `G`-invariant vectors. -/
theorem span_restrictScalars_inf_invariants_eq {ρ : Representation k G V}
    (hsemi : ∀ (g : G) (a : L) (v : V), ρ g (a • v) = (g • a) • ρ g v)
    {S : Submodule L V} (hS : ∀ (g : G) {v : V}, v ∈ S → ρ g v ∈ S) :
    Submodule.span L ((S.restrictScalars k ⊓ ρ.invariants : Submodule k V) : Set V) = S := by
  let ρS : Representation k G S :=
    { toFun g := ⟨⟨fun v ↦ ⟨ρ g v.val, hS g v.property⟩, fun _ _ ↦ Subtype.ext (map_add ..)⟩,
        fun _ _ ↦ Subtype.ext (map_smul ..)⟩
      map_one' := by ext v; simp
      map_mul' g h := by ext v; simp }
  have hmap := congrArg (Submodule.map S.subtype)
    (span_invariants_eq_top (ρ := ρS) fun g a v ↦ Subtype.ext (hsemi g a v.val))
  rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span] at hmap
  refine Eq.trans (congrArg (Submodule.span L) ?_) hmap
  ext v
  refine ⟨fun ⟨hvS, hv⟩ ↦ ⟨⟨v, hvS⟩,
    (ρS.mem_invariants _).mpr fun g ↦ Subtype.ext ((ρ.mem_invariants v).mp hv g), rfl⟩,
    fun ⟨w, hw, h⟩ ↦ h ▸ ⟨w.property,
      (ρ.mem_invariants w.val).mpr fun g ↦ congrArg Subtype.val ((ρS.mem_invariants w).mp hw g)⟩⟩

end FiniteSpan

section Galois

variable {k L V : Type*} [Field k] [Field L] [Algebra k L] [IsGalois k L]
variable [AddCommGroup V] [Module k V] [Module L V] [IsScalarTower k L V]

/-- Every `Gal(L/k)`-stable `L`-submodule of a smooth semilinear representation is spanned over
`L` by its `Gal(L/k)`-invariant vectors. -/
theorem span_restrictScalars_inf_invariants_eq_of_isGalois {ρ : Representation k Gal(L/k) V}
    [ρ.IsSmooth] (hsemi : ∀ (g : Gal(L/k)) (a : L) (v : V), ρ g (a • v) = g a • ρ g v)
    {S : Submodule L V} (hS : ∀ (g : Gal(L/k)) {v : V}, v ∈ S → ρ g v ∈ S) :
    Submodule.span L ((S.restrictScalars k ⊓ ρ.invariants : Submodule k V) : Set V) = S := by
  let ρS : Representation k Gal(L/k) S :=
    { toFun g := ⟨⟨fun v ↦ ⟨ρ g v.val, hS g v.property⟩, fun _ _ ↦ Subtype.ext (map_add ..)⟩,
        fun _ _ ↦ Subtype.ext (map_smul ..)⟩
      map_one' := by ext v; simp
      map_mul' g h := by ext v; simp }
  have : ρS.IsSmooth := ⟨fun v ↦ by
    have hstab : (ρS.stabilizer v : Set Gal(L/k)) = ρ.stabilizer v.val := by
      ext g
      rw [SetLike.mem_coe, SetLike.mem_coe, Representation.mem_stabilizer,
        Representation.mem_stabilizer, Subtype.ext_iff]
      rfl
    exact hstab ▸ Representation.IsSmooth.isOpen_stabilizer v.val⟩
  have hmap := congrArg (Submodule.map S.subtype)
    (span_invariants_eq_top_of_isSmooth (ρ := ρS) fun g a v ↦ Subtype.ext (hsemi g a v.val))
  rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span] at hmap
  refine Eq.trans (congrArg (Submodule.span L) ?_) hmap
  ext v
  refine ⟨fun ⟨hvS, hv⟩ ↦ ⟨⟨v, hvS⟩,
    (ρS.mem_invariants _).mpr fun g ↦ Subtype.ext ((ρ.mem_invariants v).mp hv g), rfl⟩,
    fun ⟨w, hw, h⟩ ↦ h ▸ ⟨w.property,
      (ρ.mem_invariants w.val).mpr fun g ↦ congrArg Subtype.val ((ρS.mem_invariants w).mp hw g)⟩⟩

/-- For any Galois extension `L / k`, the `Gal(L/k)`-invariant vectors in the `L`-span of a
`k`-subspace `W ≤ ρ.invariants` recover `W`. No smoothness assumption on `ρ` is required. -/
theorem span_restrictScalars_inf_invariants_eq_self_of_isGalois {ρ : Representation k Gal(L/k) V}
    (hsemi : ∀ (g : Gal(L/k)) (a : L) (v : V), ρ g (a • v) = g a • ρ g v)
    {W : Submodule k V} (hW : W ≤ ρ.invariants) :
    (Submodule.span L (W : Set V)).restrictScalars k ⊓ ρ.invariants = W := by
  set S : Submodule L V := Submodule.span L (W : Set V)
  have hS : ∀ (g : Gal(L/k)) {v : V}, v ∈ S → ρ g v ∈ S := fun g v hv ↦ by
    induction hv using Submodule.span_induction with
    | mem w hw => rw [(ρ.mem_invariants w).mp (hW hw) g]; exact Submodule.subset_span hw
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a _ _ hx => rw [hsemi]; exact Submodule.smul_mem S (g a) hx
  let ρS : Representation k Gal(L/k) S :=
    { toFun g := ⟨⟨fun v ↦ ⟨ρ g v.val, hS g v.property⟩, fun _ _ ↦ Subtype.ext (map_add ..)⟩,
        fun _ _ ↦ Subtype.ext (map_smul ..)⟩
      map_one' := by ext v; simp
      map_mul' g h := by ext v; simp }
  let f : W →ₗ[k] S := LinearMap.codRestrict (S.restrictScalars k) W.subtype
    fun w ↦ Submodule.subset_span w.property
  have hsurj : Function.Surjective (f.liftBaseChange L) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange, eq_top_iff]
    rintro ⟨v, hv⟩ -
    induction hv using Submodule.span_induction with
    | mem w hw => exact Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩
    | zero => exact zero_mem _
    | add _ _ _ _ hx hy => exact add_mem hx hy
    | smul a _ _ hx => exact Submodule.smul_mem _ a hx
  have hrange := range_eq_invariants_of_liftBaseChange_surjective_of_isGalois (ρ := ρS) (f := f)
    (fun g a v ↦ Subtype.ext (hsemi g a v.val))
    (fun g w ↦ Subtype.ext ((ρ.mem_invariants w.val).mp (hW w.property) g)) hsurj
  refine le_antisymm (fun v ⟨hvS, hv⟩ ↦ ?_) (fun v hv ↦ ⟨Submodule.subset_span hv, hW hv⟩)
  obtain ⟨w, hw⟩ : (⟨v, hvS⟩ : S) ∈ LinearMap.range f :=
    hrange.symm ▸ (ρS.mem_invariants _).mpr fun g ↦ Subtype.ext ((ρ.mem_invariants v).mp hv g)
  have hvw : (w : V) = v := congrArg Subtype.val hw
  exact hvw ▸ w.property

/-- For any Galois extension `L / k`, an invariant vector lies in the `L`-span of
`W ≤ ρ.invariants` iff it lies in `W`. -/
theorem mem_span_iff_mem_of_le_invariants_of_isGalois {ρ : Representation k Gal(L/k) V}
    (hsemi : ∀ (g : Gal(L/k)) (a : L) (v : V), ρ g (a • v) = g a • ρ g v)
    {W : Submodule k V} (hW : W ≤ ρ.invariants) {v : V} (hv : v ∈ ρ.invariants) :
    v ∈ Submodule.span L (W : Set V) ↔ v ∈ W := by
  have h := SetLike.ext_iff.mp (span_restrictScalars_inf_invariants_eq_self_of_isGalois hsemi hW) v
  exact ⟨fun hvS ↦ h.mp ⟨hvS, hv⟩, fun hvW ↦ Submodule.subset_span hvW⟩

end Galois

end TauCeti.GaloisDescent
