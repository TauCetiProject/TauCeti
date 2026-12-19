/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Semisimple
-- Non-public: used only inside proofs.
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Semisimple.Range
import TauCeti.RingTheory.Semisimple.Trace.Form
import TauCeti.RingTheory.SimpleModule.Subalgebra

/-!
# The trace pairing on the span of a semisimple representation

Let `ρ` be a finite-dimensional semisimple representation of a monoid `G` over a field `k` of
characteristic zero. The trace pairing `(x, y) ↦ tr(x y)` of `End_k(V)` is nondegenerate on the
span of the operators `ρ g`: an element `f` of that span with `tr(f ρ(g)) = 0` for every `g` is
zero (`Representation.eq_zero_of_mem_span_of_forall_trace_mul_eq_zero`).

The span is the image `B` of the monoid algebra `k[G]` in `End_k(V)`, and `V` is a semisimple
`B`-module, so this is `Subalgebra.eq_zero_of_forall_trace_mul_eq_zero`. Consequently every linear
functional on that span is a linear combination of the functionals `x ↦ tr(x ρ(g))`, which is how
the character of `ρ` controls all its matrix coefficients.

Both hypotheses are needed. In characteristic `p` the trivial representation on `k ^ p` is
semisimple, and the identity pairs to zero with every `ρ g`. In characteristic zero the
representation of `ℕ` on `k ^ 2` sending `1` to a unipotent `2 × 2` matrix `1 + N` has span
`k + k N`, and `N` pairs to zero with all of it.
The first example is `Representation.not_forall_eq_zero_of_forall_trace_mul_eq_zero_trivial`.

Conversely, in every characteristic, a representation whose trace pairing is nondegenerate on the
span of the `ρ g` is semisimple, and that span is a semisimple ring: an element of the Jacobson
radical of the span pairs to zero with everything
(`TauCeti.isSemisimpleRing_of_forall_trace_lsmul_mul_eq_zero_imp_eq_zero`). So over a field of
characteristic zero a finite-dimensional representation is semisimple exactly when its trace
pairing is nondegenerate on its span, while in characteristic `p` the converse fails by the
example above.

## Main results

* `Representation.finiteDimensional_of_nondegenerate`: a representation with nondegenerate trace
  pairing on its span is finite-dimensional, in any characteristic.
* `Representation.eq_zero_of_mem_span_of_forall_trace_mul_eq_zero`: the trace pairing is
  nondegenerate on the span of a semisimple representation in characteristic zero.
* `Matrix.eq_zero_of_mem_span_of_forall_trace_mul_eq_zero`: matrix-representation version via
  `Matrix.toLinAlgEquiv'`.
* `Representation.isSemisimpleRing_range_asAlgebraHom_of_nondegenerate` and
  `Representation.isSemisimpleRepresentation_of_nondegenerate`: **a nondegenerate trace pairing
  on the span makes the span a semisimple ring and the representation semisimple**, in any
  characteristic; `Matrix.isSemisimpleRepresentation_of_nondegenerate` for matrices, through
  `Matrix.forall_eq_zero_of_forall_trace_mul_eq_zero_toLinAlgEquiv'_comp_iff`.
* `Representation.isSemisimpleRepresentation_iff_forall_eq_zero_of_forall_trace_mul_eq_zero` and
  `Matrix.isSemisimpleRepresentation_iff_forall_eq_zero_of_forall_trace_mul_eq_zero`: **in
  characteristic zero, a finite-dimensional representation is semisimple exactly when its trace
  pairing is nondegenerate on its span.**
* `Representation.not_forall_eq_zero_of_forall_trace_mul_eq_zero_trivial`: the trace pairing of
  a nonzero trivial representation whose dimension vanishes in `k` is degenerate.

## References

* C. W. Curtis and I. Reiner, *Representation theory of finite groups and associative algebras*,
  Interscience (1962), §26.
* The trace-form notion of semisimplicity compared here is the one of the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

/-- A representation whose trace pairing is nondegenerate on its span is finite-dimensional: on an
infinite-dimensional space the trace vanishes identically, so the identity would pair to zero with
everything. -/
theorem finiteDimensional_of_nondegenerate (ρ : Representation k G V)
    (hρ : ∀ f ∈ Submodule.span k (Set.range ρ), (∀ g, LinearMap.trace k V (f * ρ g) = 0) → f = 0) :
    FiniteDimensional k V := by
  by_contra hV
  have htr := TauCeti.LinearMap.trace_eq_zero_of_not_finite hV
  have h1 : (1 : Module.End k V) = 0 :=
    hρ 1 (Submodule.subset_span ⟨1, map_one ρ⟩) fun g ↦ by rw [htr, LinearMap.zero_apply]
  have : Subsingleton V := ⟨fun v w ↦ by
    simpa using congr($h1 v).trans congr($h1 w).symm⟩
  exact hV inferInstance

/-- **The trace pairing is nondegenerate on the span of a semisimple representation.** Over a field
of characteristic zero, if `ρ` is a finite-dimensional semisimple representation and `f` is a linear
combination of the operators `ρ g` with `tr(f ρ(g)) = 0` for every `g`, then `f = 0`. -/
theorem eq_zero_of_mem_span_of_forall_trace_mul_eq_zero [CharZero k] [FiniteDimensional k V]
    (ρ : Representation k G V) [ρ.IsSemisimpleRepresentation] {f : Module.End k V}
    (hf : f ∈ Submodule.span k (Set.range ρ)) (h : ∀ g, LinearMap.trace k V (f * ρ g) = 0) :
    f = 0 := by
  have := ρ.isSemisimpleModule_range_asAlgebraHom
  have hspan : ∀ b ∈ Submodule.span k (Set.range ρ), LinearMap.trace k V (f * b) = 0 := by
    apply LinearMap.eqOn_span (f := LinearMap.trace k V ∘ₗ LinearMap.mulLeft k f) (g := 0)
    rintro _ ⟨g, rfl⟩
    exact h g
  rw [← toSubmodule_range_asAlgebraHom] at hf hspan
  exact ρ.asAlgebraHom.range.eq_zero_of_forall_trace_mul_eq_zero hf hspan

/-- **A nondegenerate trace pairing puts every functional of `ρ` into any space of functions on
`G` that contains the right translates of the character.** Suppose the only `f` in the span of the
operators `ρ g` with `tr(f ρ(g)) = 0` for every `g` is `0`, and let `U` be a subspace of `G → k`
containing `g ↦ χ_ρ (g * h)` for every `h`. Then `g ↦ φ (ρ g)` lies in `U` for every linear
functional `φ` on `End_k(V)`.

By nondegeneracy, `φ` restricted to the span is a finite combination of the functionals
`x ↦ tr(x ρ(h))`, and evaluating such a functional along `ρ` gives exactly the translate
`g ↦ χ_ρ (g * h)`. No finite-dimensionality, continuity or characteristic hypothesis is needed:
finite dimension follows from the nondegeneracy hypothesis itself. -/
theorem dual_apply_mem_of_forall_character_mul_mem (ρ : Representation k G V)
    (hρ : ∀ f ∈ Submodule.span k (Set.range ρ), (∀ g, LinearMap.trace k V (f * ρ g) = 0) → f = 0)
    (U : Submodule k (G → k)) (hU : ∀ h, (fun g ↦ ρ.character (g * h)) ∈ U)
    (φ : Module.End k V →ₗ[k] k) : (fun g ↦ φ (ρ g)) ∈ U := by
  have := finiteDimensional_of_nondegenerate ρ hρ
  set S := Submodule.span k (Set.range ρ) with hS
  -- The functionals `x ↦ tr(x ρ(h))` on `S` span its dual, by nondegeneracy.
  let L (h : G) : S →ₗ[k] k :=
    (LinearMap.trace k V ∘ₗ LinearMap.mulRight k (ρ h)).domRestrict S
  have hφ : φ.domRestrict S ∈ Submodule.span k (Set.range L) :=
    FiniteDimensional.mem_span_of_iInf_ker_le_ker fun x hx ↦ by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx
      simp [hρ x x.property fun g ↦ by simpa [L] using hx g]
  -- Evaluation of functionals on `S` along `ρ`; it sends `L h` to the translate of the character.
  let ev : (S →ₗ[k] k) →ₗ[k] G → k :=
    LinearMap.pi fun g ↦ LinearMap.applyₗ ⟨ρ g, Submodule.subset_span ⟨g, rfl⟩⟩
  have hev (ψ : S →ₗ[k] k) (g : G) :
      ev ψ g = ψ ⟨ρ g, Submodule.subset_span ⟨g, rfl⟩⟩ := by simp [ev]
  have hLU (h : G) : ev (L h) ∈ U := by
    have : ev (L h) = fun g ↦ ρ.character (g * h) := by
      funext g
      rw [hev]
      simp [L, character, map_mul]
    rw [this]
    exact hU h
  have hmem := Submodule.mem_span.1 hφ (U.comap ev) (Set.range_subset_iff.2 hLU)
  rw [Submodule.mem_comap] at hmem
  have hcongr : (fun g ↦ φ (ρ g)) = ev (φ.domRestrict S) := by
    funext g
    rw [hev, LinearMap.domRestrict_apply]
  rw [hcongr]
  exact hmem

/-- **A nondegenerate trace pairing makes the image algebra semisimple**, in every characteristic.
If no nonzero `k`-combination `f` of the operators `ρ g` has `tr(f ρ(g)) = 0` for every `g`, then
the image of `k[G]` in `End_k(V)`, which is that span, is a semisimple ring. -/
theorem isSemisimpleRing_range_asAlgebraHom_of_nondegenerate (ρ : Representation k G V)
    (hρ : ∀ f ∈ Submodule.span k (Set.range ρ), (∀ g, LinearMap.trace k V (f * ρ g) = 0) → f = 0) :
    IsSemisimpleRing ρ.asAlgebraHom.range := by
  refine TauCeti.isSemisimpleRing_of_forall_trace_lsmul_mul_eq_zero_imp_eq_zero (K := k) V
    fun x hx ↦ Subtype.ext <| hρ x ?_ fun g ↦ ?_
  · rw [← toSubmodule_range_asAlgebraHom]
    exact x.property
  · -- pair `x` with the element `ρ g` of the image algebra, then commute the trace
    have hg : ρ g ∈ ρ.asAlgebraHom.range := ⟨MonoidAlgebra.of k G g, asAlgebraHom_of ρ g⟩
    have hlsmul : Algebra.lsmul k k V (⟨ρ g, hg⟩ * x) = ρ g * x :=
      LinearMap.ext fun v ↦ by simp [Subalgebra.smul_def]
    rw [LinearMap.trace_mul_comm, ← hlsmul]
    exact hx _

/-- **A nondegenerate trace pairing makes a representation semisimple**, in every characteristic:
if no nonzero `k`-combination `f` of the operators `ρ g` has `tr(f ρ(g)) = 0` for every `g`, then
`ρ` is semisimple. The converse needs characteristic zero
(`Representation.eq_zero_of_mem_span_of_forall_trace_mul_eq_zero`); see
`Representation.not_forall_eq_zero_of_forall_trace_mul_eq_zero_trivial`. -/
theorem isSemisimpleRepresentation_of_nondegenerate (ρ : Representation k G V)
    (hρ : ∀ f ∈ Submodule.span k (Set.range ρ), (∀ g, LinearMap.trace k V (f * ρ g) = 0) → f = 0) :
    ρ.IsSemisimpleRepresentation :=
  have := ρ.isSemisimpleRing_range_asAlgebraHom_of_nondegenerate hρ
  isSemisimpleRepresentation_of_isSemisimpleRing_range_asAlgebraHom ρ

/-- **Semisimplicity is the nondegeneracy of the trace pairing in characteristic zero.** Over a
field of characteristic zero, a finite-dimensional representation `ρ` is semisimple exactly when no
nonzero `k`-combination `f` of the operators `ρ g` has `tr(f ρ(g)) = 0` for every `g`. -/
theorem isSemisimpleRepresentation_iff_forall_eq_zero_of_forall_trace_mul_eq_zero [CharZero k]
    [FiniteDimensional k V] (ρ : Representation k G V) :
    ρ.IsSemisimpleRepresentation ↔
      ∀ f ∈ Submodule.span k (Set.range ρ), (∀ g, LinearMap.trace k V (f * ρ g) = 0) → f = 0 :=
  ⟨fun _ _ hf ↦ eq_zero_of_mem_span_of_forall_trace_mul_eq_zero ρ hf,
    isSemisimpleRepresentation_of_nondegenerate ρ⟩

/-- **The trace pairing of a trivial representation of dimension zero in `k` is degenerate.** If
`V` is nonzero and `dim V = 0` in `k`, for instance `V = k ^ p` over a field of characteristic `p`,
then the identity is a nonzero element of the span of the trivial representation that pairs to zero
with every `ρ g`. The trivial representation is semisimple
(`Representation.isSemisimpleRepresentation_trivial`), so in characteristic `p` the converse of
`Representation.isSemisimpleRepresentation_of_nondegenerate` fails. -/
theorem not_forall_eq_zero_of_forall_trace_mul_eq_zero_trivial [Nontrivial V]
    (h : (Module.finrank k V : k) = 0) :
    ¬ ∀ f ∈ Submodule.span k (Set.range (trivial k G V)),
      (∀ g, LinearMap.trace k V (f * trivial k G V g) = 0) → f = 0 := by
  have htr : LinearMap.trace k V 1 = 0 := by
    by_cases hV : FiniteDimensional k V
    · rw [LinearMap.trace_one, h]
    · rw [TauCeti.LinearMap.trace_eq_zero_of_not_finite hV, LinearMap.zero_apply]
  refine fun hρ ↦ one_ne_zero (hρ 1 (Submodule.subset_span ⟨1, map_one _⟩) fun g ↦ ?_)
  rw [isTrivial_def, ← Module.End.one_eq_id, mul_one, htr]

end Representation

namespace Matrix

/-- The trace pairing on the span of a matrix representation `r : G →* Matrix m m K` is
nondegenerate exactly when it is so for the corresponding representation on `m → K`, obtained
through `Matrix.toLinAlgEquiv'`. -/
theorem forall_eq_zero_of_forall_trace_mul_eq_zero_toLinAlgEquiv'_comp_iff {K G m : Type*}
    [Field K] [Monoid G] [Fintype m] [DecidableEq m] (r : G →* Matrix m m K) :
    (∀ f ∈ Submodule.span K
        (Set.range ((Matrix.toLinAlgEquiv' (R := K) (n := m)).toMonoidHom.comp r)),
      (∀ g, LinearMap.trace K (m → K)
        (f * (Matrix.toLinAlgEquiv' (R := K) (n := m)).toMonoidHom.comp r g) = 0) → f = 0) ↔
      ∀ M ∈ Submodule.span K (Set.range r), (∀ g, (M * r g).trace = 0) → M = 0 := by
  set e := Matrix.toLinAlgEquiv' (R := K) (n := m)
  -- the span and the traces correspond under the algebra isomorphism `e`
  have hcomp (g : G) : (e.toMonoidHom.comp r) g = e (r g) := by simp
  have hspan (M : Matrix m m K) :
      e M ∈ Submodule.span K (Set.range (e.toMonoidHom.comp r)) ↔
        M ∈ Submodule.span K (Set.range r) := by
    have hrange : Set.range (e.toMonoidHom.comp r) = e.toLinearMap '' Set.range r := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext hcomp)
    rw [hrange]
    exact Submodule.apply_mem_span_image_iff_mem_span e.injective
  have htr (M : Matrix m m K) (g : G) :
      LinearMap.trace K (m → K) (e M * (e.toMonoidHom.comp r) g) = (M * r g).trace := by
    rw [hcomp, ← map_mul]
    exact Matrix.trace_mulVecLin_eq (M * r g)
  refine ⟨fun h M hM hM0 ↦ e.injective ?_, fun h f hf hf0 ↦ ?_⟩
  · rw [map_zero]
    exact h (e M) ((hspan M).mpr hM) fun g ↦ (htr M g).trans (hM0 g)
  · obtain ⟨M, rfl⟩ := e.surjective f
    rw [h M ((hspan M).mp hf) fun g ↦ (htr M g).symm.trans (hf0 g), map_zero]

/-- Over a field of characteristic zero, the trace pairing on `Submodule.span K (Set.range r)` is
nondegenerate for any semisimple matrix representation `r : G →* Matrix m m K`. -/
theorem eq_zero_of_mem_span_of_forall_trace_mul_eq_zero {K G m : Type*} [Field K] [CharZero K]
    [Monoid G] [Fintype m] [DecidableEq m] (r : G →* Matrix m m K)
    [Representation.IsSemisimpleRepresentation
      ((Matrix.toLinAlgEquiv' (R := K) (n := m)).toMonoidHom.comp r)]
    {M : Matrix m m K} (hM : M ∈ Submodule.span K (Set.range r))
    (htr : ∀ g : G, (M * r g).trace = 0) : M = 0 :=
  (forall_eq_zero_of_forall_trace_mul_eq_zero_toLinAlgEquiv'_comp_iff r).mp
    (fun _ hf ↦ Representation.eq_zero_of_mem_span_of_forall_trace_mul_eq_zero _ hf) M hM htr

variable {K G m : Type*} [Field K] [Monoid G] [Fintype m] [DecidableEq m]

/-- **A nondegenerate trace pairing makes a matrix representation semisimple**, in every
characteristic: if no nonzero `M` in `Submodule.span K (Set.range r)` has `tr(M r(g)) = 0` for
every `g`, then `r : G →* Matrix m m K` is semisimple. -/
theorem isSemisimpleRepresentation_of_nondegenerate (r : G →* Matrix m m K)
    (hr : ∀ M ∈ Submodule.span K (Set.range r), (∀ g, (M * r g).trace = 0) → M = 0) :
    Representation.IsSemisimpleRepresentation
      ((Matrix.toLinAlgEquiv' (R := K) (n := m)).toMonoidHom.comp r) :=
  Representation.isSemisimpleRepresentation_of_nondegenerate _
    ((forall_eq_zero_of_forall_trace_mul_eq_zero_toLinAlgEquiv'_comp_iff r).mpr hr)

/-- **Semisimplicity is the nondegeneracy of the trace pairing in characteristic zero**, for
matrices: over a field of characteristic zero, `r : G →* Matrix m m K` is semisimple exactly when no
nonzero `M` in `Submodule.span K (Set.range r)` has `tr(M r(g)) = 0` for every `g`. -/
theorem isSemisimpleRepresentation_iff_forall_eq_zero_of_forall_trace_mul_eq_zero [CharZero K]
    (r : G →* Matrix m m K) :
    Representation.IsSemisimpleRepresentation
        ((Matrix.toLinAlgEquiv' (R := K) (n := m)).toMonoidHom.comp r) ↔
      ∀ M ∈ Submodule.span K (Set.range r), (∀ g, (M * r g).trace = 0) → M = 0 :=
  ⟨fun _ _ hM ↦ eq_zero_of_mem_span_of_forall_trace_mul_eq_zero r hM,
    isSemisimpleRepresentation_of_nondegenerate r⟩

end Matrix
