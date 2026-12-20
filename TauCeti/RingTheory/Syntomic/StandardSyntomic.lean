/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Extension.Presentation.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import TauCeti.Topology.PureDimension
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import TauCeti.RingTheory.Flat.Fiber.Dimension
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Presentation
import TauCeti.RingTheory.Spectrum.Prime.Point

/-!
# Standard syntomic algebras

An `R`-algebra `S` is a *relative global complete intersection* if it has a presentation
`S = R[x₁, …, x_m] ⧸ (f₁, …, f_c)` such that every nonempty fibre `κ(p) ⊗[R] S` has Krull
dimension `m - c`; it is *standard syntomic* if moreover `S` is flat over `R`. Standard syntomic
algebras are the local models of syntomic morphisms (flat, locally finitely presented local
complete intersections): a ring map is syntomic exactly when it is standard syntomic locally on the
source. Standard smooth algebras and the local model `R[x, y] ⧸ (xy - a)` of a node are standard
syntomic, and a family of nodal curves is a syntomic morphism of relative dimension one.

We record the relative dimension `m - c`, which is the dimension of the nonempty fibres, and
require `m = n + c` for a presentation with `m` generators and `c` relations. Note that Mathlib's
`Algebra.Presentation.dimension` is the truncated difference `m - c`; demanding `m = n + c`
instead excludes presentations with more relations than generators, so that, for example,
`k[x, y] ⧸ (x², xy, y²)`, which is flat over the field `k` with fibre of dimension zero but is not
a complete intersection, is not standard syntomic of relative dimension zero.

## Main definitions

* `TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n R S`: `S` is flat over `R`, has a
  finite presentation with `n + c` generators and `c` relations, and every nontrivial fibre
  `κ(p) ⊗[R] S` has Krull dimension `n`.

## Main results

* `TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.ringKrullDim_tensorProduct_of_field`:
  the dimension condition holds for all fibres over fields, not just over residue fields: if
  `R → K` is a ring map to a field and `K ⊗[R] S` is nontrivial, it has Krull dimension `n`.
* `TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.ringKrullDim_of_field`: over a field, a
  nonzero standard syntomic algebra of relative dimension `n` has Krull dimension `n`.
* `TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.isPureDimensional_primeSpectrum`: over a
  field, the spectrum of a standard syntomic algebra of relative dimension `n` is pure-dimensional
  of dimension `n`, since it is a global complete intersection.
* `TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.baseChange`: standard syntomic algebras of
  relative dimension `n` are stable under arbitrary base change.
* `TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.of_algEquiv`: invariance under
  isomorphism.
* `TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.mvPolynomial`: a polynomial algebra in
  finitely many variables is standard syntomic of relative dimension the number of variables.
* `Algebra.Presentation.isStandardSyntomicOfRelativeDimension_of_ringKrullDim_fiber_le`: a finite
  presentation with `n + c` generators and `c` relations, whose nontrivial fibres have dimension at
  most `n`, gives a standard syntomic algebra. Flatness is a conclusion.
* `Algebra.Presentation.isStandardSyntomicOfRelativeDimension_of_ringKrullDim_le`: over a field, a
  nonzero algebra of dimension at most `n` presented with at least `n` more generators than
  relations is standard syntomic of relative dimension `n`.
* `TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.quotient_span_singleton`: over a field, a
  hypersurface `k[x₀, …, xₙ] ⧸ (f)` with `f ≠ 0` is standard syntomic of relative dimension `n`.

## References

* The Stacks Project, Commutative Algebra, Section *Syntomic morphisms*: the definitions of
  relative global complete intersections and of standard syntomic ring maps, and the
  characterization of syntomic ring maps as those that are standard syntomic locally on the source.
* The shape of the definition, a class asserting the existence of a presentation with a prescribed
  number of generators and relations, and its basic API (`mvPolynomial`, `mvPolynomial_fin`,
  `baseChange`) are modelled on Mathlib's `Algebra.IsStandardSmoothOfRelativeDimension` in
  `Mathlib/RingTheory/Smooth/StandardSmooth.lean`, by Jung Tao Cheng, Christian Merten and
  Andrew Yang.
-/

public section

open TensorProduct

namespace TauCeti

namespace Algebra

universe u v w

attribute [local instance] Fintype.ofFinite

variable (n : ℕ) (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- An `R`-algebra `S` is **standard syntomic of relative dimension `n`** if it is flat over `R`
and has a finite presentation `S = R[x₁, …, x_{n+c}] ⧸ (f₁, …, f_c)` which is a relative global
complete intersection: every nontrivial fibre `κ(p) ⊗[R] S` over a prime `p` of `R` has Krull
dimension `n`. The fibre condition does not depend on the presentation. -/
class IsStandardSyntomicOfRelativeDimension : Prop where
  /-- A standard syntomic algebra is flat. -/
  flat : Module.Flat R S
  /-- A presentation with `n + c` generators and `c` relations. -/
  exists_presentation : ∃ (ι σ : Type) (_ : Finite ι) (_ : Finite σ)
    (_ : _root_.Algebra.Presentation R S ι σ), Nat.card ι = n + Nat.card σ
  /-- Every nonempty fibre has Krull dimension `n`. -/
  ringKrullDim_fiber (p : Ideal R) [p.IsPrime] [Nontrivial (p.Fiber S)] :
    ringKrullDim (p.Fiber S) = n

variable {n R S}

/-- A finite presentation of a flat algebra with `n + c` generators and `c` relations, all of whose
nontrivial fibres have Krull dimension `n`, exhibits it as standard syntomic of relative dimension
`n`. -/
theorem _root_.Algebra.Presentation.isStandardSyntomicOfRelativeDimension [Module.Flat R S]
    {ι : Type w} {σ : Type*} [Finite ι] [Finite σ] (P : _root_.Algebra.Presentation R S ι σ)
    (hP : Nat.card ι = n + Nat.card σ)
    (hfib : ∀ (p : Ideal R) [p.IsPrime] [Nontrivial (p.Fiber S)], ringKrullDim (p.Fiber S) = n) :
    IsStandardSyntomicOfRelativeDimension n R S where
  flat := inferInstance
  exists_presentation := ⟨_, _, inferInstance, inferInstance,
    P.reindex (Fintype.equivFin ι).symm (Fintype.equivFin σ).symm, by simpa using hP⟩
  ringKrullDim_fiber := hfib

/-- **A complete intersection with fibres of the expected dimension is syntomic.** A finite
presentation with `n + c` generators and `c` relations, all of whose nontrivial fibres have Krull
dimension at most `n`, exhibits the algebra as standard syntomic of relative dimension `n`. Flatness
is a conclusion (`Algebra.Presentation.flat_of_ringKrullDim_fiber_le`), and by Krull's height
theorem the nontrivial fibres have dimension at least `n`. -/
theorem _root_.Algebra.Presentation.isStandardSyntomicOfRelativeDimension_of_ringKrullDim_fiber_le
    {ι σ : Type*} [Finite ι] [Finite σ] (P : _root_.Algebra.Presentation R S ι σ)
    (hP : Nat.card ι = n + Nat.card σ)
    (hfib : ∀ (p : Ideal R) [p.IsPrime] [Nontrivial (p.Fiber S)], ringKrullDim (p.Fiber S) ≤ n) :
    IsStandardSyntomicOfRelativeDimension n R S := by
  have : Module.Flat R S := P.flat_of_ringKrullDim_fiber_le hP fun p _ ↦ by
    cases subsingleton_or_nontrivial (p.Fiber S)
    · rw [ringKrullDim_eq_bot_of_subsingleton]
      exact bot_le
    · exact hfib p
  refine P.isStandardSyntomicOfRelativeDimension hP fun p _ _ ↦ le_antisymm (hfib p) ?_
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (p.Fiber S)
  have hdim : (P.baseChange p.ResidueField).dimension = n := by
    rw [_root_.Algebra.Presentation.dimension, hP, Nat.add_sub_cancel]
  have h := (P.baseChange p.ResidueField).dimension_le_height_of_isMaximal m
  rw [hdim] at h
  exact (WithBot.coe_le_coe.mpr h).trans Ideal.height_le_ringKrullDim_of_isPrime

/-- Over a field, a nonzero algebra of Krull dimension at most `n` with a finite presentation
having at least `n` more generators than relations is standard syntomic of relative dimension
`n`: by Krull's height theorem the presentation has exactly `n` more generators than relations,
and the algebra has dimension exactly `n`. -/
theorem _root_.Algebra.Presentation.isStandardSyntomicOfRelativeDimension_of_ringKrullDim_le
    {k : Type u} {B : Type v} [Field k] [CommRing B] [Algebra k B] [Nontrivial B] {ι σ : Type*}
    [Finite ι] [Finite σ] (P : _root_.Algebra.Presentation k B ι σ)
    (hcard : Nat.card σ + n ≤ Nat.card ι) (hdim : ringKrullDim B ≤ n) :
    IsStandardSyntomicOfRelativeDimension n k B := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  have hheight := (WithBot.coe_le_coe.mpr (P.dimension_le_height_of_isMaximal m)).trans
    (Ideal.height_le_ringKrullDim_of_isPrime.trans hdim)
  have hPdim : P.dimension = n := by
    rw [_root_.Algebra.Presentation.dimension] at hheight ⊢
    norm_cast at hheight
    omega
  have : _root_.Algebra.FinitePresentation k B := P.finitePresentation_of_isFinite
  refine P.isStandardSyntomicOfRelativeDimension_of_ringKrullDim_fiber_le (by
    rw [_root_.Algebra.Presentation.dimension] at hPdim
    omega) fun p _ _ ↦ ?_
  rw [ringKrullDim_tensorProduct_field_of_finiteType]
  exact hdim

namespace IsStandardSyntomicOfRelativeDimension

variable [h : IsStandardSyntomicOfRelativeDimension n R S]

include h in
/-- A standard syntomic algebra is of finite presentation. -/
theorem finitePresentation : _root_.Algebra.FinitePresentation R S := by
  obtain ⟨ι, σ, _, _, P, -⟩ := h.exists_presentation
  exact P.finitePresentation_of_isFinite

include h in
/-- Every fibre of a standard syntomic algebra of relative dimension `n` has Krull dimension at
most `n`; the empty fibres have dimension `⊥`. -/
theorem ringKrullDim_fiber_le (p : Ideal R) [p.IsPrime] : ringKrullDim (p.Fiber S) ≤ n := by
  cases subsingleton_or_nontrivial (p.Fiber S)
  · simp [ringKrullDim_eq_bot_of_subsingleton]
  · exact (h.ringKrullDim_fiber p).le

include h in
/-- The fibres of a standard syntomic algebra of relative dimension `n` over arbitrary fields have
Krull dimension `n`: if `R → K` is a ring map to a field and `K ⊗[R] S` is nontrivial, then it has
Krull dimension `n`. -/
theorem ringKrullDim_tensorProduct_of_field (K : Type w) [Field K] [Algebra R K]
    [Nontrivial (K ⊗[R] S)] : ringKrullDim (K ⊗[R] S) = n := by
  have := h.finitePresentation
  -- The map `R → K` factors through the residue field `κ(p)` of its kernel `p`.
  let p := RingHom.ker (algebraMap R K)
  have : p.IsPrime := RingHom.ker_isPrime _
  obtain ⟨_, _⟩ := Ideal.exists_algebra_residueField_isScalarTower (F := K) p rfl
  -- Hence `K ⊗[R] S = K ⊗[κ(p)] (κ(p) ⊗[R] S)`, and extending the base field does not change
  -- the Krull dimension.
  let e : K ⊗[p.ResidueField] p.Fiber S ≃ₐ[K] K ⊗[R] S :=
    _root_.Algebra.TensorProduct.cancelBaseChange R p.ResidueField K K S
  have hdim : ringKrullDim (K ⊗[R] S) = ringKrullDim (p.Fiber S) :=
    (ringKrullDim_eq_of_ringEquiv e.toRingEquiv).symm.trans
      (ringKrullDim_tensorProduct_field_of_finiteType K (p.Fiber S))
  cases subsingleton_or_nontrivial (p.Fiber S) with
  | inl hF =>
    rw [ringKrullDim_eq_bot_of_subsingleton (R := p.Fiber S), ringKrullDim_eq_bot_iff_subsingleton]
      at hdim
    exact absurd hdim (not_subsingleton _)
  | inr hF => rw [hdim, h.ringKrullDim_fiber p]

variable (n) in
/-- Over a field `k`, a nonzero standard syntomic algebra of relative dimension `n` has Krull
dimension `n`. -/
theorem ringKrullDim_of_field (k : Type u) (A : Type v) [Field k] [CommRing A] [Algebra k A]
    [hA : IsStandardSyntomicOfRelativeDimension n k A] [Nontrivial A] : ringKrullDim A = n := by
  let e := _root_.Algebra.TensorProduct.lid k A
  have : Nontrivial (k ⊗[k] A) := e.toEquiv.nontrivial
  rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv, hA.ringKrullDim_tensorProduct_of_field k]

variable (n) in
/-- Over a field `k`, a standard syntomic algebra of relative dimension `n` has Krull dimension at
most `n`; the zero algebra has dimension `⊥`. -/
theorem ringKrullDim_le_of_field (k : Type u) (A : Type v) [Field k] [CommRing A] [Algebra k A]
    [IsStandardSyntomicOfRelativeDimension n k A] : ringKrullDim A ≤ n := by
  cases subsingleton_or_nontrivial A with
  | inl _ => simp [ringKrullDim_eq_bot_of_subsingleton]
  | inr _ => exact (ringKrullDim_of_field n k A).le

variable (n) in
/-- Over a field `k`, the spectrum of a standard syntomic algebra of relative dimension `n` is
pure-dimensional of dimension `n`: every irreducible component has dimension `n`. -/
theorem isPureDimensional_primeSpectrum (k : Type u) (A : Type v) [Field k] [CommRing A]
    [Algebra k A] [hA : IsStandardSyntomicOfRelativeDimension n k A] :
    IsPureDimensional n (PrimeSpectrum A) := by
  -- `A = k[x₁, …, x_{n+c}] ⧸ (f₁, …, f_c)` is a global complete intersection: `dim A ≤ n`.
  obtain ⟨ι, σ, _, _, P, hP⟩ := hA.exists_presentation
  have hdim : P.dimension = n := by
    rw [_root_.Algebra.Presentation.dimension, hP, Nat.add_sub_cancel]
  rw [← hdim]
  refine P.isPureDimensional_primeSpectrum ?_
  rw [hdim]
  exact ringKrullDim_le_of_field n k A

include h in
/-- Standard syntomic algebras of relative dimension `n` are invariant under isomorphism. -/
theorem of_algEquiv {S' : Type*} [CommRing S'] [Algebra R S'] (e : S ≃ₐ[R] S') :
    IsStandardSyntomicOfRelativeDimension n R S' := by
  have := h.flat
  have : Module.Flat R S' := .of_linearEquiv e.symm.toLinearEquiv
  obtain ⟨ι, σ, _, _, P, hP⟩ := h.exists_presentation
  refine (P.ofAlgEquiv e).isStandardSyntomicOfRelativeDimension hP fun p _ _ ↦ ?_
  let f : p.Fiber S ≃ₐ[R] p.Fiber S' := _root_.Algebra.TensorProduct.congr .refl e
  have : Nontrivial (p.Fiber S) := f.toEquiv.nontrivial
  rw [← ringKrullDim_eq_of_ringEquiv f.toRingEquiv, h.ringKrullDim_fiber p]

include h in
/-- Standard syntomic algebras of relative dimension `n` are stable under base change. -/
instance baseChange (T : Type w) [CommRing T] [Algebra R T] :
    IsStandardSyntomicOfRelativeDimension n T (T ⊗[R] S) := by
  have := h.flat
  obtain ⟨ι, σ, _, _, P, hP⟩ := h.exists_presentation
  refine (P.baseChange T).isStandardSyntomicOfRelativeDimension hP fun q _ _ ↦ ?_
  -- The fibre of `T ⊗[R] S` at `q` is the fibre of `S` over the field `κ(q)`.
  let e : q.Fiber (T ⊗[R] S) ≃ₐ[q.ResidueField] q.ResidueField ⊗[R] S :=
    _root_.Algebra.TensorProduct.cancelBaseChange R T q.ResidueField q.ResidueField S
  have : Nontrivial (q.ResidueField ⊗[R] S) := e.symm.toEquiv.nontrivial
  rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv, h.ringKrullDim_tensorProduct_of_field]

variable (R) in
/-- A polynomial algebra in finitely many variables indexed by `ι` is standard syntomic of
relative dimension `Nat.card ι`. -/
theorem mvPolynomial (ι : Type w) [Finite ι] :
    IsStandardSyntomicOfRelativeDimension (Nat.card ι) R (MvPolynomial ι R) :=
  (_root_.Algebra.Presentation.mvPolynomial.{0} R ι).isStandardSyntomicOfRelativeDimension
    (by simp) fun p _ _ ↦ by
      -- The fibre over `p` is the polynomial algebra over the residue field `κ(p)`.
      rw [ringKrullDim_eq_of_ringEquiv (MvPolynomial.algebraTensorAlgEquiv R _).toRingEquiv,
        MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        zero_add]

variable (n R) in
/-- A polynomial algebra in `n` variables is standard syntomic of relative dimension `n`. -/
instance mvPolynomial_fin : IsStandardSyntomicOfRelativeDimension n R (MvPolynomial (Fin n) R) := by
  simpa using mvPolynomial R (Fin n)

/-- Over a field `k`, the hypersurface `k[x₀, …, xₙ] ⧸ (f)` cut out by a nonzero polynomial `f` is
standard syntomic of relative dimension `n`: `f` is a nonzerodivisor, so the hypersurface has
Krull dimension at most `n`. -/
theorem quotient_span_singleton {k : Type u} [Field k] {f : MvPolynomial (Fin (n + 1)) k}
    (hf : f ≠ 0) :
    IsStandardSyntomicOfRelativeDimension n k (MvPolynomial (Fin (n + 1)) k ⧸ Ideal.span {f}) := by
  let P := (_root_.Algebra.Presentation.naive (v := ![f])).ofAlgEquiv
    (Ideal.quotientEquivAlgOfEq k (I := Ideal.span (Set.range ![f])) (J := Ideal.span {f})
      (by simp))
  cases subsingleton_or_nontrivial (MvPolynomial (Fin (n + 1)) k ⧸ Ideal.span {f}) with
  | inl _ =>
    -- `f` is a nonzero constant, and all fibres of the zero algebra are empty.
    exact P.isStandardSyntomicOfRelativeDimension (by simp) fun p _ _ ↦ (not_subsingleton
      (p.Fiber (MvPolynomial (Fin (n + 1)) k ⧸ Ideal.span {f})) inferInstance).elim
  | inr _ =>
    refine P.isStandardSyntomicOfRelativeDimension_of_ringKrullDim_le (by simp [add_comm]) ?_
    rw [← ENat.WithBot.add_le_add_one_right_iff]
    simpa [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      using ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hf)

end IsStandardSyntomicOfRelativeDimension

end Algebra

end TauCeti
