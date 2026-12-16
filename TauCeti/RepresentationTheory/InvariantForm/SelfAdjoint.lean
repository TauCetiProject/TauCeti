/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.LinearAlgebra.BilinearForm.TracelessSelfAdjoint
public import TauCeti.RepresentationTheory.InvariantForm
public import TauCeti.RepresentationTheory.Irreducible.InvariantSubmodule

/-!
# The representation on the self-adjoint endomorphisms

Let `ρ` be a representation of a group `G` on a module `V` and let `B` be a bilinear form on `V`
that is invariant for `ρ`. The group acts on the endomorphisms of `V` by conjugation,
`g • A = ρ g ∘ A ∘ ρ g⁻¹` (Mathlib's `Representation.linHom ρ ρ`), and this action preserves the
endomorphisms that are self-adjoint for `B`. This file defines the resulting representation
`TauCeti.Representation.IsInvariantForm.selfAdjointRepresentation` of `G` on the self-adjoint
endomorphisms and decomposes it at a vector fixed by `G`.

When `B` is symmetric and nondegenerate on a finite-dimensional space, `A ↦ B(A ·, ·)`
identifies the self-adjoint endomorphisms with the symmetric bilinear forms on `V`, compatibly
with the action of `G`, which sends a form `C` to `C(ρ g⁻¹ ·, ρ g⁻¹ ·)`. This holds in every
characteristic. Over a field of characteristic different from two the symmetric bilinear forms
on `V` are the symmetric square of the dual of `ρ`, so this representation is then the symmetric
square of the dual of `ρ`, and of `ρ` itself because `B` identifies `ρ` with its dual. In
characteristic two this last step fails: the natural map from the symmetric square of the dual
to the symmetric bilinear forms, `f g ↦ f ⊗ g + g ⊗ f`, kills the squares `f f`, and the
symmetric bilinear forms are the dual of the symmetric square of `ρ` instead. No declaration
of this file involves the symmetric square.

## The decomposition at a fixed vector

Let `v` be a vector fixed by every `ρ g`. Then `G` acts on the orthogonal complement of `v` and,
by conjugation, on the traceless self-adjoint endomorphisms annihilating `v`
(`LinearMap.BilinForm.tracelessSelfAdjointSubmodule`). Suppose that `V` is a vector space of
finite dimension `n` over a field `K`, with `n ≠ 1` in `K`, that `B` is symmetric and that
`B(v, v) ≠ 0`. The linear equivalence `LinearMap.BilinForm.prodEquivSelfAdjointSubmodule`,

```text
(a, b, w, T) ↦ a + b B(v, ·) v + (B(v, ·) w + B(w, ·) v) + T,
```

is then an equivalence of representations: the representation on the self-adjoint endomorphisms
is the direct sum of two copies of the trivial representation on `K`, of the representation on
the orthogonal complement of `v` and of the representation on the traceless self-adjoint
endomorphisms annihilating `v`.

This is the first step in the proof of Lemma 2.1 of Höhn and Seysen: for the stabilizer of a
minimal vector `v` of the Leech lattice in the automorphism group of the lattice, it decomposes
the symmetric square of dimension `300` into constituents of dimensions `1`, `1`, `23` and
`275`.

## Implementation notes

The representation on the orthogonal complement of a fixed vector `v` is defined on the
submodule `B.orthogonal (K ∙ v)`, the factor of
`LinearMap.BilinForm.prodEquivSelfAdjointSubmodule`, so that the decomposition can be stated as
an equivalence of representations. `Subrepresentation.leftOrthogonal` is the complement on the
other side of the form, with carrier `Submodule.orthogonalBilin` of the flipped form, and does
not have this carrier.

## Main declarations

* `Representation.linHom_self_apply_eq_conj`: the action of `g` on the endomorphisms is
  conjugation by the linear equivalence `ρ g`.
* `TauCeti.Representation.IsInvariantForm.selfAdjointRepresentation`: the representation on the
  endomorphisms self-adjoint for an invariant form.
* `TauCeti.Representation.IsInvariantForm.mem_invariants_selfAdjointRepresentation_iff`: its
  fixed vectors are the self-adjoint endomorphisms commuting with every `ρ g`.
* `TauCeti.Representation.IsInvariantForm.orthogonalRepresentation`: the representation on the
  orthogonal complement of a fixed vector.
* `TauCeti.Representation.IsInvariantForm.tracelessSelfAdjointRepresentation`: the
  representation on the traceless self-adjoint endomorphisms annihilating a fixed vector.
* `TauCeti.Representation.IsInvariantForm.prodEquivSelfAdjointRepresentation`: the decomposition
  of the representation on the self-adjoint endomorphisms at a fixed vector.
* `TauCeti.Representation.IsInvariantForm.isIrreducible_orthogonalRepresentation` and
  `TauCeti.Representation.IsInvariantForm.isIrreducible_tracelessSelfAdjointRepresentation`:
  criteria for the last two constituents to be irreducible, in terms of the submodules that
  are stable under `G`.

## References

* G. Höhn and M. Seysen, *The Monster group and Majorana involutions*, arXiv:2508.01037,
  Lemma 2.1.
-/

public section

open Module
open LinearMap (BilinForm)
open LinearMap.GeneralLinearGroup (generalLinearEquiv)

namespace Representation

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]

/-- The action of `g` on the endomorphisms of a representation `ρ` of a group, in Mathlib's
representation `Representation.linHom ρ ρ`, is conjugation by `ρ g` as a linear equivalence. -/
theorem linHom_self_apply_eq_conj (ρ : Representation k G V) (g : G) (A : Module.End k V) :
    ρ.linHom ρ g A = (generalLinearEquiv k V (ρ.asGroupHom g)).conj A := by
  ext x
  have h : (generalLinearEquiv k V (ρ.asGroupHom g)).symm x = ρ g⁻¹ x := by
    simp [LinearEquiv.symm_apply_eq, asGroupHom_apply]
  simp [linHom_apply, LinearEquiv.conj_apply_apply, h, asGroupHom_apply]

end Representation

namespace TauCeti.Representation.IsInvariantForm

open _root_.Representation

section CommRing

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {B : BilinForm k V} {v : V}

/-- Every `ρ g`, as a linear equivalence, preserves an invariant form. -/
theorem isOrthogonal_generalLinearEquiv (hB : IsInvariantForm ρ B) (g : G) :
    B.IsOrthogonal (generalLinearEquiv k V (ρ.asGroupHom g)) :=
  fun x y ↦ by simpa [asGroupHom_apply] using hB.apply g x y

/-! ### The self-adjoint endomorphisms -/

/-- The conjugate `ρ g ∘ A ∘ ρ g⁻¹` of an endomorphism `A` is self-adjoint for an invariant form
exactly when `A` is. -/
theorem linHom_apply_mem_selfAdjointSubmodule_iff (hB : IsInvariantForm ρ B) (g : G)
    {A : Module.End k V} :
    ρ.linHom ρ g A ∈ B.selfAdjointSubmodule ↔ A ∈ B.selfAdjointSubmodule := by
  rw [linHom_self_apply_eq_conj, LinearMap.mem_selfAdjointSubmodule,
    LinearMap.mem_selfAdjointSubmodule]
  exact (hB.isOrthogonal_generalLinearEquiv g).isSelfAdjoint_conj_iff

/-- **The representation on the self-adjoint endomorphisms.** For a form `B` invariant for a
representation `ρ` of a group `G`, the representation of `G` on the endomorphisms self-adjoint
for `B` by conjugation, `g • A = ρ g ∘ A ∘ ρ g⁻¹`: the restriction of `Representation.linHom ρ ρ`
to the self-adjoint endomorphisms. -/
noncomputable def selfAdjointRepresentation (hB : IsInvariantForm ρ B) :
    Representation k G B.selfAdjointSubmodule :=
  (ρ.linHom ρ).subrepresentation B.selfAdjointSubmodule fun g _ hA ↦
    (hB.linHom_apply_mem_selfAdjointSubmodule_iff g).mpr hA

/-- The representation on the self-adjoint endomorphisms acts by conjugation. -/
@[simp]
theorem coe_selfAdjointRepresentation_apply (hB : IsInvariantForm ρ B) (g : G)
    (A : B.selfAdjointSubmodule) :
    (hB.selfAdjointRepresentation g A : Module.End k V) = ρ.linHom ρ g A :=
  (rfl)

/-- **The fixed vectors of the representation on the self-adjoint endomorphisms** are the
self-adjoint endomorphisms that commute with every `ρ g`. -/
theorem mem_invariants_selfAdjointRepresentation_iff (hB : IsInvariantForm ρ B)
    {A : B.selfAdjointSubmodule} :
    A ∈ hB.selfAdjointRepresentation.invariants ↔
      ∀ g x, (A : Module.End k V) (ρ g x) = ρ g ((A : Module.End k V) x) := by
  simp only [mem_invariants, Subtype.ext_iff, coe_selfAdjointRepresentation_apply,
    LinearMap.ext_iff, linHom_apply, LinearMap.comp_apply]
  refine forall_congr' fun g ↦ ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · rw [← h (ρ g x), ρ.inv_self_apply]
  · rw [← h, ρ.self_inv_apply]

/-! ### The orthogonal complement of a fixed vector -/

/-- Every `ρ g` maps the orthogonal complement of a fixed vector `v`, for an invariant form, into
itself. -/
theorem apply_mem_orthogonal_span_singleton (hB : IsInvariantForm ρ B) (hv : v ∈ ρ.invariants)
    (g : G) {x : V} (hx : x ∈ B.orthogonal (k ∙ v)) : ρ g x ∈ B.orthogonal (k ∙ v) := by
  rw [BilinForm.mem_orthogonal_iff] at hx ⊢
  intro n hn
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hn
  have h := hx v (Submodule.mem_span_singleton_self v)
  rw [map_smul, LinearMap.smul_apply, ← hv g, hB.apply, h, smul_zero]

/-- **The representation on the orthogonal complement of a fixed vector.** For a form `B`
invariant for a representation `ρ` and a vector `v` fixed by every `ρ g`, the restriction of `ρ`
to the orthogonal complement of `v`. -/
noncomputable def orthogonalRepresentation (hB : IsInvariantForm ρ B) (hv : v ∈ ρ.invariants) :
    Representation k G (B.orthogonal (k ∙ v)) :=
  ρ.subrepresentation (B.orthogonal (k ∙ v)) fun g _ hx ↦
    hB.apply_mem_orthogonal_span_singleton hv g hx

/-- The representation on the orthogonal complement of a fixed vector is the restriction of
`ρ`. -/
@[simp]
theorem coe_orthogonalRepresentation_apply (hB : IsInvariantForm ρ B) (hv : v ∈ ρ.invariants)
    (g : G) (x : B.orthogonal (k ∙ v)) : (hB.orthogonalRepresentation hv g x : V) = ρ g x :=
  (rfl)

/-! ### The traceless self-adjoint endomorphisms annihilating a fixed vector -/

/-- The conjugate `ρ g ∘ A ∘ ρ g⁻¹` of an endomorphism `A` is a traceless self-adjoint
endomorphism annihilating a fixed vector `v`, for an invariant form, exactly when `A` is. -/
theorem linHom_apply_mem_tracelessSelfAdjointSubmodule_iff (hB : IsInvariantForm ρ B)
    (hv : v ∈ ρ.invariants) (g : G) {A : Module.End k V} :
    ρ.linHom ρ g A ∈ B.tracelessSelfAdjointSubmodule v ↔
      A ∈ B.tracelessSelfAdjointSubmodule v := by
  have hev : generalLinearEquiv k V (ρ.asGroupHom g) v = v := by
    simpa [asGroupHom_apply] using hv g
  have h := (hB.isOrthogonal_generalLinearEquiv g).conj_mem_tracelessSelfAdjointSubmodule_iff
    (A := A) (v := v)
  rwa [← linHom_self_apply_eq_conj, hev] at h

/-- **The representation on the traceless self-adjoint endomorphisms annihilating a fixed
vector.** For a form `B` invariant for a representation `ρ` of a group `G` and a vector `v`
fixed by every `ρ g`, the representation of `G` by conjugation, `g • A = ρ g ∘ A ∘ ρ g⁻¹`, on
the endomorphisms that are self-adjoint for `B`, have trace zero and annihilate `v`: the
restriction of `Representation.linHom ρ ρ` to these endomorphisms. -/
noncomputable def tracelessSelfAdjointRepresentation (hB : IsInvariantForm ρ B)
    (hv : v ∈ ρ.invariants) : Representation k G (B.tracelessSelfAdjointSubmodule v) :=
  (ρ.linHom ρ).subrepresentation (B.tracelessSelfAdjointSubmodule v) fun g _ hA ↦
    (hB.linHom_apply_mem_tracelessSelfAdjointSubmodule_iff hv g).mpr hA

/-- The representation on the traceless self-adjoint endomorphisms annihilating a fixed vector
acts by conjugation. -/
@[simp]
theorem coe_tracelessSelfAdjointRepresentation_apply (hB : IsInvariantForm ρ B)
    (hv : v ∈ ρ.invariants) (g : G) (A : B.tracelessSelfAdjointSubmodule v) :
    (hB.tracelessSelfAdjointRepresentation hv g A : Module.End k V) = ρ.linHom ρ g A :=
  (rfl)

end CommRing

/-! ### Irreducibility of the two constituents -/

section Irreducible

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  {ρ : Representation K G V} {B : BilinForm K V} {v : V}

/-- **Irreducibility of the orthogonal complement of a fixed vector.** Let `B` be a form
invariant for `ρ` and let `v` be a vector fixed by every `ρ g` whose orthogonal complement is
not zero. If every submodule of this complement that every `ρ g` maps into itself is zero or the
whole complement, then the representation on the complement is irreducible. -/
theorem isIrreducible_orthogonalRepresentation (hB : IsInvariantForm ρ B)
    (hv : v ∈ ρ.invariants) (hne : B.orthogonal (K ∙ v) ≠ ⊥)
    (h : ∀ U : Submodule K V, U ≤ B.orthogonal (K ∙ v) → (∀ g, ∀ x ∈ U, ρ g x ∈ U) →
      U = ⊥ ∨ U = B.orthogonal (K ∙ v)) :
    (hB.orthogonalRepresentation hv).IsIrreducible :=
  isIrreducible_subrepresentation_of_forall_eq_bot_or_eq _ hne fun U hU hg ↦
    h U hU fun g _ hx ↦ hg g hx

/-- **Irreducibility of the traceless self-adjoint endomorphisms annihilating a fixed vector.**
Let `B` be a form invariant for `ρ` and let `v` be a vector fixed by every `ρ g`, such that some
nonzero endomorphism is self-adjoint for `B`, has trace zero and annihilates `v`. If every
submodule of these endomorphisms that is stable under conjugation by every `ρ g` is zero or
consists of all of them, then the representation on them is irreducible. -/
theorem isIrreducible_tracelessSelfAdjointRepresentation (hB : IsInvariantForm ρ B)
    (hv : v ∈ ρ.invariants) (hne : B.tracelessSelfAdjointSubmodule v ≠ ⊥)
    (h : ∀ U : Submodule K (Module.End K V), U ≤ B.tracelessSelfAdjointSubmodule v →
      (∀ g, ∀ A ∈ U, ρ.linHom ρ g A ∈ U) → U = ⊥ ∨ U = B.tracelessSelfAdjointSubmodule v) :
    (hB.tracelessSelfAdjointRepresentation hv).IsIrreducible :=
  isIrreducible_subrepresentation_of_forall_eq_bot_or_eq _ hne fun U hU hg ↦
    h U hU fun g _ hA ↦ hg g hA

end Irreducible

/-! ### The decomposition at a fixed vector -/

section Field

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {ρ : Representation K G V} {B : BilinForm K V} {v : V}

/-- The representation on the self-adjoint endomorphisms acts on the terms of the decomposition
`LinearMap.BilinForm.prodEquivSelfAdjointSubmodule` at a fixed vector `v`: an element `g` maps
`a + b B(v, ·) v + (B(v, ·) w + B(w, ·) v) + T` to the sum with the same `a` and `b`, with
`ρ g w` in place of `w` and with the conjugate `ρ g ∘ T ∘ ρ g⁻¹` in place of `T`. -/
theorem selfAdjointRepresentation_apply_prodEquivSelfAdjointSubmodule
    (hB : IsInvariantForm ρ B) (hv : v ∈ ρ.invariants) (hs : B.IsSymm) (hvv : B v v ≠ 0)
    (hn : (finrank K V : K) ≠ 1) (g : G)
    (p : K × K × B.orthogonal (K ∙ v) × B.tracelessSelfAdjointSubmodule v) :
    hB.selfAdjointRepresentation g (BilinForm.prodEquivSelfAdjointSubmodule hs hvv hn p) =
      BilinForm.prodEquivSelfAdjointSubmodule hs hvv hn
        (p.1, p.2.1, hB.orthogonalRepresentation hv g p.2.2.1,
          hB.tracelessSelfAdjointRepresentation hv g p.2.2.2) := by
  have hev : generalLinearEquiv K V (ρ.asGroupHom g) v = v := by
    simpa [asGroupHom_apply] using hv g
  refine Subtype.ext ?_
  rw [coe_selfAdjointRepresentation_apply, linHom_self_apply_eq_conj,
    (hB.isOrthogonal_generalLinearEquiv g).conj_coe_prodEquivSelfAdjointSubmodule_apply hev]
  simp [← linHom_self_apply_eq_conj, asGroupHom_apply]

/-- **The decomposition of the representation on the self-adjoint endomorphisms at a fixed
vector.** Let `B` be a symmetric form invariant for a representation `ρ` of a group `G` on a
vector space of finite dimension `n` over a field `K`, with `n ≠ 1` in `K`, and let `v` be a
vector fixed by every `ρ g` with `B(v, v) ≠ 0`. The linear equivalence
`LinearMap.BilinForm.prodEquivSelfAdjointSubmodule` is an equivalence of representations from
the direct sum of two copies of the trivial representation on `K`, of the representation on the
orthogonal complement of `v` and of the representation on the traceless self-adjoint
endomorphisms annihilating `v` onto the representation on the endomorphisms self-adjoint for
`B`. -/
noncomputable def prodEquivSelfAdjointRepresentation (hB : IsInvariantForm ρ B)
    (hv : v ∈ ρ.invariants) (hs : B.IsSymm) (hvv : B v v ≠ 0) (hn : (finrank K V : K) ≠ 1) :
    ((trivial K G K).prod ((trivial K G K).prod ((hB.orthogonalRepresentation hv).prod
      (hB.tracelessSelfAdjointRepresentation hv)))).Equiv hB.selfAdjointRepresentation :=
  .mk (BilinForm.prodEquivSelfAdjointSubmodule hs hvv hn) fun g ↦ LinearMap.ext fun p ↦
    (hB.selfAdjointRepresentation_apply_prodEquivSelfAdjointSubmodule hv hs hvv hn g p).symm

/-- The decomposition of the representation on the self-adjoint endomorphisms at a fixed vector
is, as a linear equivalence, `LinearMap.BilinForm.prodEquivSelfAdjointSubmodule`. -/
@[simp]
theorem toLinearEquiv_prodEquivSelfAdjointRepresentation (hB : IsInvariantForm ρ B)
    (hv : v ∈ ρ.invariants) (hs : B.IsSymm) (hvv : B v v ≠ 0) (hn : (finrank K V : K) ≠ 1) :
    (hB.prodEquivSelfAdjointRepresentation hv hs hvv hn).toLinearEquiv =
      BilinForm.prodEquivSelfAdjointSubmodule hs hvv hn :=
  (rfl)

end Field

end TauCeti.Representation.IsInvariantForm
