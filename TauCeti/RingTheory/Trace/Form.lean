/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Prod
public import TauCeti.RingTheory.NormTrace.Pi
import Mathlib.RingTheory.Artinian.Module

/-!
# Nondegeneracy of trace forms

Nondegeneracy of the trace form `Algebra.traceForm K B` is invariant under algebra isomorphisms,
holds on a finite product exactly when it holds on every factor, and forces `B` to be reduced when
the base ring is reduced. These are the inputs that reduce the trace-form criterion
for étaleness over a field to finite separable field extensions. Over a reduced ring, an element
of an Artinian algebra lying in every maximal ideal is nilpotent, so it has trace zero.

## Main results

* `TauCeti.Algebra.traceForm_nondegenerate_congr`: nondegeneracy of the trace form is invariant
  under algebra isomorphisms.
* `TauCeti.Algebra.traceForm_pi_nondegenerate_iff`: the trace form of a finite product is
  nondegenerate iff the trace form of every factor is.
* `TauCeti.Algebra.discr_ne_zero_iff_traceForm_nondegenerate`: over a domain, the discriminant of
  a basis is nonzero iff the trace form is nondegenerate.
* `TauCeti.Algebra.isReduced_of_traceForm_nondegenerate`: an algebra over a reduced ring with
  nondegenerate trace form is reduced.
* `TauCeti.Algebra.trace_eq_zero_of_forall_mem`: over a reduced ring, an element of an Artinian
  algebra lying in every maximal ideal has trace zero.
* `TauCeti.Algebra.trace_eq_finrank_mul_of_ker_le_nilradical`: over a reduced ring `K`, if
  `φ : B → K` has nilpotent kernel, then `Tr x = (finrank K B) φ(x)`.
* `TauCeti.Algebra.finite_of_traceForm_nondegenerate`: an algebra over a commutative ring with
  nondegenerate trace form is a finite module.

## References

* Ported from T. Dupuy, T. Tucker and Z. Wang,
  [pcfawd-formalization](https://github.com/tdupu/pcfawd-formalization) at commit
  `9a20b3f351446d64e6015d704198bc71c7002008` (Apache-2.0),
  `lean/Pcf/Stacks/Purity/DiscriminantFiber.lean` and
  `lean/Pcf/Stacks/Purity/DiscriminantGlobal.lean`, namespace `Pcf.Stacks`:
  `traceForm_nondegenerate_congr` is its `Algebra.traceForm_nondegenerate_of_algEquiv`;
  `traceForm_pi_nondegenerate_iff` combines its `Algebra.traceForm_pi_nondegenerate` and
  `Algebra.traceForm_pi_nondegenerate_factors`; `isReduced_of_traceForm_nondegenerate` is the
  trace-pairing step of its `Algebra.isReduced_of_discr_ne_zero_of_basis`; and the source proves
  `discr_ne_zero_iff_traceForm_nondegenerate` inline (in its
  `Algebra.discr_ne_zero_of_formallyEtale_of_basis`).
-/

public section

namespace TauCeti

variable {K : Type*} [CommRing K]

section AlgEquiv

variable {S T : Type*} [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]

/-- Nondegeneracy of the trace form is invariant under algebra isomorphisms. -/
theorem Algebra.traceForm_nondegenerate_congr (e : S ≃ₐ[K] T) :
    (Algebra.traceForm K S).Nondegenerate ↔ (Algebra.traceForm K T).Nondegenerate := by
  have htrace : Algebra.traceForm K S =
      LinearMap.BilinForm.congr e.symm.toLinearEquiv (Algebra.traceForm K T) := by
    ext x y
    simp [Algebra.traceForm_apply, ← map_mul, Algebra.trace_eq_of_algEquiv]
  rw [htrace, LinearMap.BilinForm.nondegenerate_congr_iff]

end AlgEquiv

/-- The trace form of a finite product of finite free algebras is nondegenerate iff the trace form
of every factor is. -/
@[simp]
theorem Algebra.traceForm_pi_nondegenerate_iff {ι : Type*} [Finite ι] (L : ι → Type*)
    [∀ i, CommRing (L i)] [∀ i, Algebra K (L i)] [∀ i, Module.Free K (L i)]
    [∀ i, Module.Finite K (L i)] :
    (Algebra.traceForm K (∀ i, L i)).Nondegenerate ↔
      ∀ i, (Algebra.traceForm K (L i)).Nondegenerate := by
  have := Fintype.ofFinite ι
  have h : Algebra.traceForm K (∀ i, L i) =
      LinearMap.BilinForm.pi fun i ↦ Algebra.traceForm K (L i) := by
    ext x y
    simp [Algebra.traceForm_apply, Algebra.trace_pi]
  rw [h, LinearMap.BilinForm.nondegenerate_pi_iff]

/-- An algebra over a reduced ring with nondegenerate trace form is reduced. -/
theorem Algebra.isReduced_of_traceForm_nondegenerate {B : Type*} [IsReduced K] [CommRing B]
    [Algebra K B] (h : (Algebra.traceForm K B).Nondegenerate) : IsReduced B := by
  refine ⟨fun x hx ↦ h.1 x fun y ↦ ?_⟩
  rw [Algebra.traceForm_apply]
  exact (Algebra.isNilpotent_trace_of_isNilpotent
    ((Commute.all x y).isNilpotent_mul_right hx)).eq_zero

/-- Over a reduced ring, an element of an Artinian algebra lying in every maximal ideal is
nilpotent, so its trace vanishes. -/
theorem Algebra.trace_eq_zero_of_forall_mem [IsReduced K] {B : Type*} [CommRing B] [Algebra K B]
    [IsArtinianRing B] {x : B} (hx : ∀ 𝔪 : MaximalSpectrum B, x ∈ 𝔪.asIdeal) :
    Algebra.trace K B x = 0 := by
  have hx' : x ∈ nilradical B := by
    rw [IsArtinianRing.nilradical_eq_iInf]
    exact Ideal.mem_iInf.2 hx
  exact (Algebra.isNilpotent_trace_of_isNilpotent hx').eq_zero

/-- If the kernel of a `K`-algebra map `φ : B → K` consists of nilpotent elements, the trace of `x`
is `φ x` times `finrank K B`: the element `x - φ x` is nilpotent, so it has trace zero. If the free
module `B` has infinite rank, both the trace and `finrank K B` are zero. -/
theorem Algebra.trace_eq_finrank_mul_of_ker_le_nilradical [IsReduced K] {B : Type*} [CommRing B]
    [Algebra K B] [Module.Free K B] {φ : B →ₐ[K] K}
    (hφ : RingHom.ker (φ : B →+* K) ≤ nilradical B) (x : B) :
    Algebra.trace K B x = Module.finrank K B * φ x := by
  nontriviality K
  have hx : IsNilpotent (x - algebraMap K B (φ x)) :=
    mem_nilradical.1 <| hφ <| by simp [RingHom.mem_ker]
  have h := (Algebra.isNilpotent_trace_of_isNilpotent (R := K) hx).eq_zero
  rwa [map_sub, sub_eq_zero, Algebra.trace_algebraMap, nsmul_eq_mul] at h

/-- An algebra over a commutative ring with nondegenerate trace form is a finite module:
otherwise the trace vanishes, so nondegeneracy forces the algebra to be trivial, hence finite. -/
theorem Algebra.finite_of_traceForm_nondegenerate {F B : Type*} [CommRing F] [CommRing B]
    [Algebra F B] (h : (Algebra.traceForm F B).Nondegenerate) : Module.Finite F B := by
  by_contra hfd
  have htr : Algebra.trace F B = 0 := Algebra.trace_eq_zero_of_not_exists_basis F
    fun ⟨_, ⟨b⟩⟩ ↦ hfd (Module.Finite.of_basis b)
  have : Subsingleton B := subsingleton_of_forall_eq 0 fun z ↦ h.1 z fun w ↦ by
    simp [Algebra.traceForm_apply, htr]
  exact hfd inferInstance

/-- The discriminant of a basis of a finite free algebra over a domain is nonzero iff the trace
form is nondegenerate. -/
theorem Algebra.discr_ne_zero_iff_traceForm_nondegenerate {F B ι : Type*} [CommRing F]
    [IsDomain F] [CommRing B] [Algebra F B] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F B) :
    Algebra.discr F b ≠ 0 ↔ (Algebra.traceForm F B).Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b, ← Algebra.traceMatrix_of_basis,
    Algebra.discr_def]

end TauCeti
