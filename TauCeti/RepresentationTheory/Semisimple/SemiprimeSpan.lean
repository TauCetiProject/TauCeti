/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.RepresentationTheory.AsAlgebraHom
public import TauCeti.RepresentationTheory.OfGL
public import TauCeti.RepresentationTheory.Semisimple
import Mathlib.RingTheory.Jacobson.Semiprimary
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Semisimple.Semiprime

/-!
# Semisimple representations through the semiprimeness of their span

Let `k` be a field and `G` a monoid. A family of elements of a `k`-algebra has *semiprime span*
when no nonzero `x` in its `k`-span has `x * s * x = 0` for every member `s` of the family. For a
representation `ρ` on a finite-dimensional space this characterizes semisimplicity
(`Representation.isSemisimpleRepresentation_iff_forall_eq_zero_of_forall_mul_mul_eq_zero`): the
span of `ρ` is the image `A` of `k[G]` in `End_k(V)`, which is a semisimple ring exactly when `ρ` is
semisimple (`Representation.isSemisimpleRing_range_asAlgebraHom_iff`), and a finite-dimensional
algebra is semisimple exactly when it is semiprime.

The point of the semiprime formulation is that it makes sense for a homomorphism `ρ : G →* B` into
any finite-dimensional `k`-algebra `B`, and that it passes to every representation through which
`ρ` factors: if the span of `ρ` is semiprime, then `g ↦ φ (ρ g)` is semisimple for every algebra
map `φ : B → End_k(W)`, without any condition on `φ` or `W`
(`MonoidHom.isSemisimpleRepresentation_comp_of_forall_eq_zero_of_forall_mul_mul_eq_zero`). With
the character theory of semisimple representations this gives the conjugacy statement: over a
field of characteristic zero, a finite-dimensional semisimple representation `r` with
`tr r(g) = tr φ(ρ(g))` for all `g` is equivalent to `g ↦ φ (ρ g)`
(`Representation.nonempty_equiv_of_trace_eq_of_forall_eq_zero_of_forall_mul_mul_eq_zero`), and in
matrix form some `Q ∈ GL_n(k)` has `r(g) Q = Q φ(ρ(g))` for all `g`
(`MonoidHom.exists_mul_eq_mul_of_trace_eq_of_forall_eq_zero_of_forall_mul_mul_eq_zero`). Neither
statement needs `k` to be algebraically closed.

Finite-dimensionality of `B` cannot be dropped: the homomorphism `n ↦ X ^ n` from
`Multiplicative ℕ` to `k[X]` has semiprime span, since `k[X]` is reduced, but composed with
`X ↦ N` for a nonzero nilpotent `N ∈ End_k(k²)` it is not semisimple.

The semiprime-span formulation of the conjugacy statement is the one of the formalization in
grh-lean (<https://github.com/lsernau/grh-lean>, file
`grh/src/Lib/GaloisRep/Pseudocharacter/SemisimpleRepresentations.lean`, declarations
`New.HasSemiprimeSpan` and `New.IsTraceNondeg.exists_conj_of_trace_eq`), where it is proved
through a Wedderburn decomposition of the span; here it goes through the semisimplicity of the
span and the character theory of semisimple modules instead.

## Main results

* `Representation.eq_zero_of_mem_span_of_forall_mul_mul_eq_zero`: **a semisimple representation
  has semiprime span.**
* `MonoidHom.isSemisimpleRepresentation_comp_of_forall_eq_zero_of_forall_mul_mul_eq_zero`: **a
  homomorphism into a finite-dimensional algebra with semiprime span gives semisimple
  representations.**
* `MonoidHom.eq_zero_of_mem_span_prod_of_forall_mul_mul_eq_zero`: the direct sum
  `g ↦ (ρ₁ g, ρ₂ g)` of two homomorphisms with semiprime span has semiprime span.
* `Representation.isSemisimpleRepresentation_iff_forall_eq_zero_of_forall_mul_mul_eq_zero`: in
  finite dimension, a representation is semisimple exactly when its span is semiprime.
* `Representation.nonempty_equiv_of_trace_eq_of_forall_eq_zero_of_forall_mul_mul_eq_zero`: **a
  semisimple representation with the traces of `g ↦ φ (ρ g)`, for `ρ` with semiprime span, is
  equivalent to it.**
* `MonoidHom.exists_mul_eq_mul_of_trace_eq_of_forall_eq_zero_of_forall_mul_mul_eq_zero`: the same
  for matrices, `r(g) Q = Q φ(ρ(g))` with `Q ∈ GL_n(k)`.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, second edition, §10 (semiprime rings).
* S. Lang, *Algebra*, revised third edition, Chapter XVII, Corollary 3.8.
-/

public section

open scoped MonoidAlgebra

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

/-- **A semisimple representation has semiprime span.** If `x` is a `k`-combination of the
operators `ρ g` with `x * ρ g * x = 0` for every `g`, then `x = 0`. -/
theorem eq_zero_of_mem_span_of_forall_mul_mul_eq_zero (ρ : Representation k G V)
    [ρ.IsSemisimpleRepresentation] {x : Module.End k V}
    (hx : x ∈ Submodule.span k (Set.range ρ)) (h : ∀ g, x * ρ g * x = 0) : x = 0 := by
  have := (isSemisimpleModule_asModule_iff_isSemisimpleModule_range_asAlgebraHom ρ).mp <|
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp ‹_›
  -- `y ↦ x * y * x` is linear, so it vanishes on the span of the `ρ g`.
  have hspan (y) (hy : y ∈ Submodule.span k (Set.range ρ)) : x * y * x = 0 := by
    induction hy using Submodule.span_induction with
    | mem _ hy => obtain ⟨g, rfl⟩ := hy; exact h g
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂, add_zero]
    | smul c _ _ h₁ => rw [mul_smul_comm, smul_mul_assoc, h₁, smul_zero]
  rw [← toSubmodule_range_asAlgebraHom] at hx hspan
  set a : ρ.asAlgebraHom.range := ⟨x, hx⟩
  have ha (y : ρ.asAlgebraHom.range) : a * y * a = 0 := Subtype.ext (hspan y y.property)
  -- `a` is in the Jacobson radical of the image `A` of `k[G]`: each `y * a` is nilpotent,
  -- since `(y * a) ^ 2 = y * (a * y * a) = 0`. So `a` annihilates the semisimple `A`-module `V`.
  have hJ : a ∈ Ring.jacobson ρ.asAlgebraHom.range :=
    TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦
      ⟨2, by rw [pow_two, mul_assoc, ← mul_assoc a, ha, mul_zero]⟩
  exact LinearMap.ext fun v ↦
    Module.mem_annihilator.mp (IsSemisimpleModule.jacobson_le_annihilator _ V hJ) v

end Representation

namespace MonoidHom

variable {k G B W : Type*} [Field k] [Monoid G] [Ring B] [Algebra k B]
  [AddCommGroup W] [Module k W]

/-- **A homomorphism with semiprime span into a finite-dimensional algebra gives semisimple
representations.** Let `ρ : G →* B` be such that no nonzero `x` in the span of the `ρ g` has
`x * ρ g * x = 0` for every `g`. Then for every algebra map `φ : B → End_k(W)` the representation
`g ↦ φ (ρ g)` is semisimple. The span of `ρ` is a semiprime, hence semisimple, finite-dimensional
algebra, and the image of `k[G]` in `End_k(W)` is its image under `φ`. -/
theorem isSemisimpleRepresentation_comp_of_forall_eq_zero_of_forall_mul_mul_eq_zero
    [FiniteDimensional k B] (ρ : G →* B)
    (hρ : ∀ x ∈ Submodule.span k (Set.range ρ), (∀ g, x * ρ g * x = 0) → x = 0)
    (φ : B →ₐ[k] Module.End k W) :
    Representation.IsSemisimpleRepresentation ((φ : B →* Module.End k W).comp ρ) := by
  set σ : Representation k G W := (φ : B →* Module.End k W).comp ρ
  set A := (MonoidAlgebra.lift k B G ρ).range
  have hA : Subalgebra.toSubmodule A = Submodule.span k (Set.range ρ) :=
    MonoidAlgebra.toSubmodule_range_lift ρ
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have hmem (g : G) : ρ g ∈ A := ⟨MonoidAlgebra.of k G g, by simp⟩
  have : IsSemisimpleRing A :=
    IsSemiprimaryRing.isSemisimpleRing_of_forall_eq_zero_of_forall_mul_mul_eq_zero fun x hx ↦
      Subtype.ext <| hρ x (by rw [← hA]; exact x.property) fun g ↦
        congrArg Subtype.val <| hx ⟨ρ g, hmem g⟩
  -- The image of `k[G]` in `End_k(W)` is the image of `A` under `φ`.
  have hσ : σ.asAlgebraHom = φ.comp (MonoidAlgebra.lift k B G ρ) :=
    MonoidAlgebra.algHom_ext' (MonoidHom.ext fun g ↦ by simp [σ]) (by ext)
  have : IsSemisimpleRing σ.asAlgebraHom.range := by
    rw [hσ, AlgHom.range_comp]
    exact RingHom.isSemisimpleRing_of_surjective (φ.subalgebraMap A).toRingHom
      (AlgHom.subalgebraMap_surjective A φ)
  exact Representation.isSemisimpleRepresentation_of_isSemisimpleRing_range_asAlgebraHom σ

end MonoidHom

namespace MonoidHom

variable {k G B₁ B₂ : Type*} [CommSemiring k] [Monoid G] [Semiring B₁] [Module k B₁]
  [Semiring B₂] [Module k B₂]

/-- **The direct sum of two homomorphisms with semiprime span has semiprime span.** Let
`ρ₁ : G →* B₁` and `ρ₂ : G →* B₂` be such that, for `i = 1, 2`, no nonzero `x` in the `k`-span of
the `ρᵢ g` has `x * ρᵢ g * x = 0` for every `g`. Then the same holds for `g ↦ (ρ₁ g, ρ₂ g)` in
`B₁ × B₂`: the two components of an element of its span lie in the spans of `ρ₁` and `ρ₂`. -/
theorem eq_zero_of_mem_span_prod_of_forall_mul_mul_eq_zero (ρ₁ : G →* B₁) (ρ₂ : G →* B₂)
    (h₁ : ∀ x ∈ Submodule.span k (Set.range ρ₁), (∀ g, x * ρ₁ g * x = 0) → x = 0)
    (h₂ : ∀ x ∈ Submodule.span k (Set.range ρ₂), (∀ g, x * ρ₂ g * x = 0) → x = 0)
    {x : B₁ × B₂} (hx : x ∈ Submodule.span k (Set.range (ρ₁.prod ρ₂)))
    (h : ∀ g, x * ρ₁.prod ρ₂ g * x = 0) : x = 0 := by
  -- the projections carry the span of `ρ₁.prod ρ₂` into the spans of `ρ₁` and `ρ₂`
  have hfst := Submodule.apply_mem_span_image_of_mem_span (LinearMap.fst k B₁ B₂) hx
  have hsnd := Submodule.apply_mem_span_image_of_mem_span (LinearMap.snd k B₁ B₂) hx
  rw [← Set.range_comp] at hfst hsnd
  refine Prod.ext (h₁ x.1 hfst fun g ↦ ?_) (h₂ x.2 hsnd fun g ↦ ?_)
  · simpa using congrArg Prod.fst (h g)
  · simpa using congrArg Prod.snd (h g)

end MonoidHom

namespace Representation

variable {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- **Semisimplicity is semiprimeness of the span.** A finite-dimensional representation is
semisimple exactly when no nonzero `k`-combination `x` of the operators `ρ g` has
`x * ρ g * x = 0` for every `g`. -/
theorem isSemisimpleRepresentation_iff_forall_eq_zero_of_forall_mul_mul_eq_zero
    (ρ : Representation k G V) [FiniteDimensional k V] :
    ρ.IsSemisimpleRepresentation ↔
      ∀ x ∈ Submodule.span k (Set.range ρ), (∀ g, x * ρ g * x = 0) → x = 0 := by
  refine ⟨fun _ _ hx ↦ eq_zero_of_mem_span_of_forall_mul_mul_eq_zero ρ hx, fun h ↦ ?_⟩
  have hid : ((AlgHom.id k (Module.End k V) : Module.End k V →* Module.End k V).comp ρ) = ρ := by
    ext
    simp
  rw [← hid]
  exact ρ.isSemisimpleRepresentation_comp_of_forall_eq_zero_of_forall_mul_mul_eq_zero h
    (AlgHom.id k _)

/-- **Conjugacy from a semiprime span.** Let `k` have characteristic zero, let `r` be a
finite-dimensional semisimple representation of `G` on `V`, let `ρ : G →* B` take values in a
finite-dimensional `k`-algebra with semiprime span, and let `φ : B → End_k(W)` be an algebra map,
`W` finite-dimensional, with `tr r(g) = tr φ(ρ(g))` for every `g`. Then `r` is equivalent to
`g ↦ φ (ρ g)`: some isomorphism `V ≃ W` carries each `r g` to `φ (ρ g)`. -/
theorem nonempty_equiv_of_trace_eq_of_forall_eq_zero_of_forall_mul_mul_eq_zero {B : Type*} [Ring B]
    [Algebra k B] [CharZero k] [FiniteDimensional k V] [FiniteDimensional k W]
    [FiniteDimensional k B]
    (r : Representation k G V) [r.IsSemisimpleRepresentation] (ρ : G →* B)
    (hρ : ∀ x ∈ Submodule.span k (Set.range ρ), (∀ g, x * ρ g * x = 0) → x = 0)
    (φ : B →ₐ[k] Module.End k W)
    (htr : ∀ g, LinearMap.trace k V (r g) = LinearMap.trace k W (φ (ρ g))) :
    Nonempty (r.Equiv ((φ : B →* Module.End k W).comp ρ)) := by
  have := ρ.isSemisimpleRepresentation_comp_of_forall_eq_zero_of_forall_mul_mul_eq_zero hρ φ
  exact nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation _ _
    (funext fun g ↦ by simp [character, htr g])

end Representation

namespace MonoidHom

variable {k G B : Type*} [Field k] [Monoid G] [Ring B] [Algebra k B] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- **Conjugacy from a semiprime span, for matrices.** Let `k` have characteristic zero, let
`r : G →* GL_n(k)` be semisimple, let `ρ : G →* B` take values in a finite-dimensional `k`-algebra
with semiprime span, and let `φ : B → M_n(k)` be an algebra map with `tr r(g) = tr φ(ρ(g))` for
every `g`. Then some `Q ∈ GL_n(k)` has `r(g) Q = Q φ(ρ(g))` for every `g`. -/
theorem exists_mul_eq_mul_of_trace_eq_of_forall_eq_zero_of_forall_mul_mul_eq_zero [CharZero k]
    [FiniteDimensional k B] (r : G →* GL n k) [(Representation.ofGL r).IsSemisimpleRepresentation]
    (ρ : G →* B) (hρ : ∀ x ∈ Submodule.span k (Set.range ρ), (∀ g, x * ρ g * x = 0) → x = 0)
    (φ : B →ₐ[k] Matrix n n k) (htr : ∀ g, (r g : Matrix n n k).trace = (φ (ρ g)).trace) :
    ∃ Q : GL n k, ∀ g, (r g : Matrix n n k) * Q = Q * φ (ρ g) := by
  have hlin (M : Matrix n n k) : Matrix.toLinAlgEquiv' M = Matrix.toLin' M :=
    LinearMap.ext fun v ↦ by simp [Matrix.toLinAlgEquiv'_apply]
  obtain ⟨e⟩ :=
    (Representation.ofGL r).nonempty_equiv_of_trace_eq_of_forall_eq_zero_of_forall_mul_mul_eq_zero
      ρ hρ (Matrix.toLinAlgEquiv'.toAlgHom.comp φ) fun g ↦ by simp [hlin, htr g]
  -- `Q` is the matrix of the inverse of the equivalence `e`.
  set Q := Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv e.symm.toLinearEquiv)
  have hQ : Matrix.toLinAlgEquiv' (Q : Matrix n n k) = e.symm.toLinearEquiv :=
    congrArg Units.val (Matrix.GeneralLinearGroup.toLin.apply_symm_apply _)
  refine ⟨Q, fun g ↦ Matrix.toLinAlgEquiv'.injective ?_⟩
  rw [map_mul, map_mul, hQ]
  simpa [hlin, Module.End.mul_eq_comp] using (e.symm.toIntertwiningMap.isIntertwining' g).symm

end MonoidHom
