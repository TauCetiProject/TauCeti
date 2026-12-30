/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Semisimple
-- Non-public: used only inside proofs.
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Algebra.Lie.GeneralLinear.Borel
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

Over a commutative ring, a representation by upper triangular matrices whose trace pairing is
nondegenerate on its span has commutative image: the commutator of two of its values is strictly
upper triangular, so it pairs to zero with the whole span.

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
* `Matrix.eq_zero_of_mem_span_of_forall_mul_mul_eq_zero`: over a reduced commutative ring, a family
  of matrices with nondegenerate trace pairing on its span has semiprime span.
* `Matrix.forall_eq_zero_of_forall_trace_mul_eq_zero_smul_transpose`: the trace pairing stays
  nondegenerate on the span of a twisted contragredient `g ↦ χ(g)^k • ᵀr(g⁻¹)`.
* `Representation.isSemisimpleRepresentation_iff_forall_eq_zero_of_forall_trace_mul_eq_zero` and
  `Matrix.isSemisimpleRepresentation_iff_forall_eq_zero_of_forall_trace_mul_eq_zero`: **in
  characteristic zero, a finite-dimensional representation is semisimple exactly when its trace
  pairing is nondegenerate on its span.**
* `Representation.isSemisimpleRepresentation_of_det_trace_mul_ne_zero` and
  `Representation.det_trace_mul_ne_zero`: a representation is semisimple if finitely many operators
  with the same span as the `ρ g` have an invertible Gram matrix; conversely, in characteristic
  zero, the Gram matrix of a basis of that span is invertible for a finite-dimensional semisimple
  representation.
* `Matrix.isSemisimpleRepresentation_of_span_range_eq_top`: a matrix representation whose image
  spans the matrix algebra is semisimple, in any characteristic.
* `MonoidHom.commute_of_isUpperTriangular`: a representation by upper triangular matrices with
  nondegenerate trace pairing on its span has commutative image.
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
    rw [LinearMap.trace_mul_comm]
    -- `Algebra.lsmul k k V ⟨ρ g, hg⟩ * x` is the subalgebra action of the image element, which
    -- unfolds definitionally to the endomorphism product `ρ g * ↑x`, so `hx` applies directly.
    exact hx ⟨ρ g, hg⟩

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

/-- The `m`-th entry of `a ᵥ* X`, for the Gram matrix `X` of the trace pairing on operators `v l`,
is the trace of the product of `∑ l, a l • v l` and `v m`. -/
private theorem vecMul_trace_mul {κ : Type*} [Fintype κ] (v : κ → Module.End k V) (a : κ → k)
    (m : κ) : Matrix.vecMul a (Matrix.of fun l m ↦ LinearMap.trace k V (v l * v m)) m =
      LinearMap.trace k V ((∑ l, a l • v l) * v m) := by
  simp [Matrix.vecMul, dotProduct, Finset.sum_mul]

/-- **An invertible Gram matrix makes a representation semisimple**, in every characteristic: if
finitely many operators `v l` have the same span as the operators `ρ g`, and the matrix of the
traces `tr(v l * v m)` is invertible, then `ρ` is semisimple. -/
theorem isSemisimpleRepresentation_of_det_trace_mul_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : Representation k G V) {v : κ → Module.End k V}
    (hspan : Submodule.span k (Set.range v) = Submodule.span k (Set.range ρ))
    (hdet : (Matrix.of fun l m ↦ LinearMap.trace k V (v l * v m)).det ≠ 0) :
    ρ.IsSemisimpleRepresentation := by
  refine isSemisimpleRepresentation_of_nondegenerate ρ fun f hf h ↦ ?_
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (hspan.ge hf)
  suffices a = 0 by simp [this]
  refine Matrix.eq_zero_of_vecMul_eq_zero hdet (funext fun m ↦ ?_)
  rw [vecMul_trace_mul, Pi.zero_apply]
  exact LinearMap.eqOn_span (f := LinearMap.trace k V ∘ₗ LinearMap.mulLeft k _) (g := 0)
    (by rintro _ ⟨g, rfl⟩; exact h g) (hspan.le (Submodule.subset_span ⟨m, rfl⟩))

/-- **The Gram matrix of a semisimple representation is invertible in characteristic zero**: if
finitely many linearly independent operators `v l` have the same span as the operators `ρ g` of a
finite-dimensional semisimple representation, then the matrix of the traces `tr(v l * v m)` is
invertible. -/
theorem det_trace_mul_ne_zero [CharZero k] [FiniteDimensional k V] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (ρ : Representation k G V) [ρ.IsSemisimpleRepresentation]
    {v : κ → Module.End k V} (hli : LinearIndependent k v)
    (hspan : Submodule.span k (Set.range v) = Submodule.span k (Set.range ρ)) :
    (Matrix.of fun l m ↦ LinearMap.trace k V (v l * v m)).det ≠ 0 := by
  intro hdet
  obtain ⟨a, ha, h0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  refine ha (funext (Fintype.linearIndependent_iff.mp hli a
    (ρ.eq_zero_of_mem_span_of_forall_trace_mul_eq_zero (hspan.le ?_) fun g ↦ ?_)))
  · exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · -- The combination pairs to zero with the spanning operators `v m`, hence with `ρ g`.
    refine LinearMap.eqOn_span (f := LinearMap.trace k V ∘ₗ LinearMap.mulLeft k _) (g := 0) ?_
      (hspan.ge (Submodule.subset_span ⟨g, rfl⟩))
    rintro _ ⟨m, rfl⟩
    exact (vecMul_trace_mul v a m).symm.trans (congrFun h0 m)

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

/-- **A nondegenerate trace pairing makes the span semiprime**, over any reduced commutative ring:
if no nonzero `M` in the span of a family `v` of matrices has `tr(M v(i)) = 0` for every `i`, then
an element `x` of that span with `x * v i * x = 0` for every `i` is zero, since each `x * v i` is
then nilpotent and so has trace zero. -/
theorem eq_zero_of_mem_span_of_forall_mul_mul_eq_zero {R ι m : Type*} [CommRing R] [IsReduced R]
    [Fintype m] {v : ι → Matrix m m R}
    (hv : ∀ M ∈ Submodule.span R (Set.range v), (∀ i, (M * v i).trace = 0) → M = 0)
    {x : Matrix m m R} (hx : x ∈ Submodule.span R (Set.range v)) (h : ∀ i, x * v i * x = 0) :
    x = 0 := by
  classical
  exact hv x hx fun i ↦ (isNilpotent_trace_of_isNilpotent
    ⟨2, by rw [pow_two, ← mul_assoc, h i, zero_mul]⟩).eq_zero

/-- **The trace pairing on the span of a twisted contragredient.** Let `χ : G →* R` be a character
of a group and `k ∈ ℕ`. If no nonzero `M` in the span of a family `r : G → Matrix m m R` has
`tr(M r(g)) = 0` for every `g`, the same holds for the family `g ↦ χ(g)^k • ᵀr(g⁻¹)`: the transpose
of an element of its span lies in the span of `r`. -/
theorem forall_eq_zero_of_forall_trace_mul_eq_zero_smul_transpose {R G m : Type*} [CommSemiring R]
    [Group G] [Fintype m] (χ : G →* R) (k : ℕ) (r : G → Matrix m m R)
    (hr : ∀ M ∈ Submodule.span R (Set.range r), (∀ g, (M * r g).trace = 0) → M = 0) :
    ∀ M ∈ Submodule.span R (Set.range fun g ↦ χ g ^ k • (r g⁻¹)ᵀ),
      (∀ g, (M * (χ g ^ k • (r g⁻¹)ᵀ)).trace = 0) → M = 0 := by
  intro M hM hMtr
  have hle : Submodule.span R (Set.range fun g ↦ χ g ^ k • (r g⁻¹)ᵀ) ≤
      (Submodule.span R (Set.range r)).comap (transposeLinearEquiv m m R R).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    simpa using Submodule.smul_mem _ (χ g ^ k) (Submodule.subset_span (Set.mem_range_self g⁻¹))
  rw [← transpose_eq_zero]
  refine hr Mᵀ (hle hM) fun g ↦ ?_
  have hg := hMtr g⁻¹
  simp only [inv_inv, mul_smul_comm, trace_smul, smul_eq_mul] at hg
  -- `tr (ᵀM * r g) = tr (M * ᵀr g)`, which vanishes as `χ(g⁻¹)^k` is a unit
  simpa only [transpose_transpose] using (trace_transpose_mul M (r g)ᵀ).trans
    ((((Group.isUnit g⁻¹).map χ).pow k).mul_right_eq_zero.mp hg)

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

/-- **A matrix representation whose image spans the matrix algebra is semisimple**, in every
characteristic: if `Submodule.span K (Set.range r) = ⊤` for `r : G →* Matrix m m K`, the trace
pairing on that span is the trace pairing of `Matrix m m K`, which is nondegenerate. -/
theorem isSemisimpleRepresentation_of_span_range_eq_top (r : G →* Matrix m m K)
    (hr : Submodule.span K (Set.range r) = ⊤) :
    Representation.IsSemisimpleRepresentation
      ((Matrix.toLinAlgEquiv' (R := K) (n := m)).toMonoidHom.comp r) := by
  refine isSemisimpleRepresentation_of_nondegenerate r fun M _ hM ↦ ?_
  -- `X ↦ tr(M X)` is linear and vanishes on the `r g`, hence on their span, which is everything
  have hspan : ∀ X ∈ Submodule.span K (Set.range r), (M * X).trace = 0 := by
    refine fun X hX ↦ LinearMap.eqOn_span (f := traceLinearMap m K K ∘ₗ LinearMap.mulLeft K M)
      (g := 0) ?_ hX
    rintro _ ⟨g, rfl⟩
    exact hM g
  exact ext_iff_trace_mul_right.mpr fun X ↦ by simpa using hspan X (hr ▸ Submodule.mem_top)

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

namespace MonoidHom

open Matrix

variable {G K ι : Type*} [Monoid G] [CommRing K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]

/-- **Upper triangular representations with a nondegenerate trace pairing have commutative
image.** Over a commutative ring, if every `R(g)` is upper triangular and no nonzero `M` in the
span of the image of `R` has `tr(M R(g)) = 0` for every `g`, then any two `R(g)`, `R(h)` commute:
the commutator `R(g) R(h) - R(h) R(g)` lies in the span and is strictly upper triangular, so its
product with every `R(x)` has trace zero. -/
theorem commute_of_isUpperTriangular (R : G →* Matrix ι ι K)
    (hnd : ∀ M ∈ Submodule.span K (Set.range R), (∀ g, (M * R g).trace = 0) → M = 0)
    (hR : ∀ g, (R g).IsUpperTriangular) (g₁ g₂ : G) : Commute (R g₁) (R g₂) := by
  have hN : R (g₁ * g₂) - R (g₂ * g₁) ∈ Submodule.span K (Set.range R) :=
    sub_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
  rw [map_mul, map_mul] at hN
  have hstrict : (R g₁ * R g₂ - R g₂ * R g₁).IsStrictlyUpperTriangular := fun i j hij ↦ by
    simpa [LieRing.of_associative_ring_bracket] using
      TauCeti.lie_apply_eq_zero_of_mem_upperTriangular
        (TauCeti.mem_upperTriangular_iff_blockTriangular.mpr (hR g₁))
        (TauCeti.mem_upperTriangular_iff_blockTriangular.mpr (hR g₂)) hij
  -- the commutator is orthogonal to every `R(x)` for the trace pairing
  refine sub_eq_zero.mp (hnd _ hN fun x ↦ ?_)
  exact (hstrict.mul_blockTriangular (hR x)).trace_eq_zero

end MonoidHom
