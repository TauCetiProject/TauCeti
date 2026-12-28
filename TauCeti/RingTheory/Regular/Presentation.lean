/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Extension.Presentation.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Regular.Flat
import TauCeti.Algebra.Algebra.Hom
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.RingTheory.Extension.Cotangent.Basic
import TauCeti.RingTheory.Extension.Presentation.Graph
import TauCeti.RingTheory.Flat.Fiber.Dimension
import TauCeti.RingTheory.Ideal.Cotangent.Basic
import TauCeti.RingTheory.Ideal.Cotangent.LinearIndependent
import TauCeti.RingTheory.KrullDimension.Fiber
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.Regular.Cotangent
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Weakly regular relations after localization at primes containing the kernel

Let `S` be presented over a commutative ring `R` by `n + c` generators and `c` relations
`f₁, …, f_c`, and let `I` be the kernel of `R[x₁, …, x_{n+c}] → S`. Suppose that the fibres of `S`
over `R` have dimension at most `n`; such a presentation is called a relative global complete
intersection. Then at every prime `Q` of the polynomial ring containing `I` the relations, in any
order, form a weakly regular sequence in the local ring `R[x]_Q`, and the conormal module `I ⧸ I²`
is a free `S`-module with basis the classes of `f₁, …, f_c`. The ring `R` is arbitrary: it can be
singular and it need not be Noetherian.

The number of generators is `Nat.card`, which is zero for an infinite family. So the statements
also cover an infinite family of generators with `n = 0` and no relations, where they are trivial.

The proof uses the graph of `f = (f₁, …, f_c)`. Regard `R[x]` as an algebra over `R[T₁, …, T_c]`
by `T_j ↦ f_j`. It is presented over `R[T]` by the `n + c` generators `x_i` and the `c` relations
`f_j(x) - T_j` (`MvPolynomial.graphPresentation`). The prime `Q ∩ R[T]` contains every
`T_j`, and the fibre of `R[x]` over it is the fibre of `S` over `Q ∩ R`, of dimension at most `n`.
Hence `R[x]_Q` is flat over `R[T]`, by
`Algebra.Presentation.flat_localization_atPrime_of_ringKrullDim_fiber_le`. The variables `T_j`
form a weakly regular sequence in `R[T]`, and a flat ring map preserves weakly regular sequences.

The linear independence of the classes in the conormal module can be tested in the local rings of
`R[x]` at the maximal ideals containing `I`, where the classes of a weakly regular sequence are
linearly independent. The sequence need not be weakly regular in `R[x]` itself.

## Main definitions

* `Algebra.Presentation.basisCotangent`: for a relative global complete intersection, the basis
  of the conormal module given by the classes of the relations.

## Main results

* `Algebra.Presentation.isWeaklyRegular_localization_atPrime_of_ringKrullDim_fiber_le`: the
  relations form a weakly regular sequence in the local ring of the polynomial ring at a prime
  containing the kernel, if the fibre of `S` under that prime has dimension at most `n`.
* `Algebra.Presentation.free_cotangent`, `Algebra.Presentation.rankAtStalk_cotangent`: the
  conormal module of a relative global complete intersection is free of rank `c`.

## References

* The Stacks project authors, *The Stacks Project*, Commutative Algebra, Lemma 10.136.12
  ([Tag 00SV](https://stacks.math.columbia.edu/tag/00SV)): for a relative
  global complete intersection, the relations form a regular sequence in the local rings of the
  polynomial ring at the primes of `S`, and their classes are a basis of the conormal module. The
  proof there obtains the regular sequence on the fibres and lifts it by the local criterion of
  flatness after a reduction to a Noetherian base. The proof here instead applies the flatness
  statement of the same tag to the graph.
-/

public section

open MvPolynomial RingTheory.Sequence

namespace Algebra.Presentation

variable {R S ι σ : Type*} [CommRing R] [CommRing S] [Algebra R S] [Finite σ]
  (P : Presentation R S ι σ) {n : ℕ}

/-- **The relations of a relative global complete intersection form a weakly regular sequence after
localization at primes containing the kernel.** Let `S` be presented over a commutative ring `R` by
`n + c` generators and `c` relations, and let `Q` be a prime of the polynomial ring which contains
the kernel of the presentation and such that the fibre of `S` over `Q ∩ R` has dimension at most
`n`. Then the images in the local ring at `Q` of the relations, listed in any order without
repetition, form a weakly regular sequence. -/
@[stacks 00SV]
theorem isWeaklyRegular_localization_atPrime_of_ringKrullDim_fiber_le
    (hP : Nat.card ι = n + Nat.card σ) (Q : Ideal P.Ring) [Q.IsPrime] (hQ : P.ker ≤ Q)
    (hfib : ringKrullDim ((Q.under R).Fiber S) ≤ n) {l : List σ} (hl : l.Nodup) :
    IsWeaklyRegular (Localization.AtPrime Q)
      (l.map fun j ↦ algebraMap P.Ring (Localization.AtPrime Q) (P.relation j)) := by
  rcases finite_or_infinite ι with _ | _
  swap
  · -- If `ι` is infinite, then `Nat.card ι = 0`, so there are no relations.
    rw [Nat.card_eq_zero_of_infinite] at hP
    have : IsEmpty σ := Finite.card_eq_zero_iff.mp (by omega)
    rw [Subsingleton.elim l .nil, List.map_nil]
    exact .nil _ _
  -- Regard the polynomial ring as an algebra over `R[T]`, with `T_j` acting as the `j`-th relation.
  let _ : Algebra (MvPolynomial σ R) P.Ring := (aeval P.relation).toRingHom.toAlgebra
  have : IsScalarTower R (MvPolynomial σ R) P.Ring := .of_algHom (aeval (R := R) P.relation)
  have hrel (j : σ) : algebraMap (MvPolynomial σ R) P.Ring (X j) = P.relation j := by
    rw [(aeval (R := R) P.relation).algebraMap_toAlgebra_apply, aeval_X]
  -- The kernel of the presentation, the kernel of `algebraMap P.Ring S`, is generated by the
  -- images of the `T_j`, and the `T_j` lie in `Q ∩ R[T]`.
  have hker : RingHom.ker (algebraMap P.Ring S) ≤
      (Q.under (MvPolynomial σ R)).map (algebraMap (MvPolynomial σ R) P.Ring) :=
    P.span_range_relation_eq_ker.ge.trans <| Ideal.span_le.mpr <| by
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, ← hrel j]
      refine Ideal.mem_map_of_mem _ ?_
      rw [Ideal.under_def, Ideal.mem_comap, hrel]
      exact hQ (P.relation_mem_ker j)
  have hdim (p : Ideal R) [p.IsPrime] (hp : p = Q.under R) : ringKrullDim (p.Fiber S) ≤ n := by
    subst hp
    exact hfib
  have := (MvPolynomial.graphPresentation R ι σ)
    |>.flat_localization_atPrime_of_ringKrullDim_fiber_le hP Q <|
      (Ideal.ringKrullDim_fiber_le_ringKrullDim_fiber_under_of_ker_algebraMap_le_radical_map
        P.algebraMap_surjective _ (hker.trans Ideal.le_radical)).trans
          (hdim _ (Ideal.under_under _))
  have h := (isWeaklyRegular_map_X (R := R) l hl).of_flat (S := Localization.AtPrime Q)
  rw [List.map_map] at h
  convert h using 2
  ext j
  rw [Function.comp_apply, IsScalarTower.algebraMap_apply (MvPolynomial σ R) P.Ring
    (Localization.AtPrime Q), hrel]

/-- For a relative global complete intersection with kernel `I`, the classes of the relations are
linearly independent in `I ⧸ I²` over the quotient of the polynomial ring by `I`. -/
private theorem linearIndependent_toCotangent_relation (hP : Nat.card ι = n + Nat.card σ)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber S) ≤ n) :
    LinearIndependent (P.toExtension.Ring ⧸ P.toExtension.ker)
      fun j ↦ P.toExtension.ker.toCotangent ⟨P.relation j, P.relation_mem_ker j⟩ := by
  cases nonempty_fintype σ
  refine Ideal.linearIndependent_toCotangent_of_localization_maximal (R := P.Ring) P.ker
    fun m _ hle ↦ ?_
  let g (j : σ) : Localization.AtPrime m := algebraMap P.Ring _ (P.relation j)
  have hJ : Ideal.ofList (Finset.univ.toList.map g) = P.ker.map (algebraMap P.Ring _) := by
    rw [← P.span_range_relation_eq_ker, Ideal.map_span, ← Set.range_comp]
    exact congrArg Ideal.span (by ext; simp [g])
  have hreg : IsWeaklyRegular (Localization.AtPrime m) (Finset.univ.toList.map g) :=
    P.isWeaklyRegular_localization_atPrime_of_ringKrullDim_fiber_le hP m hle (hfib _)
      (Finset.nodup_toList _)
  -- Both families have the underlying elements `g j`, in two equal ideals.
  have h := (Ideal.linearIndependent_toCotangent_iff _ _).mp
    (hreg.linearIndependent_toCotangent_of_map fun j ↦ Finset.mem_toList.mpr (Finset.mem_univ j))
  simp only [hJ] at h
  exact (Ideal.linearIndependent_toCotangent_iff _ _).mpr h

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- **The conormal module of a relative global complete intersection.** Let `S` be presented over a
commutative ring `R` by `n + c` generators and `c` relations, and suppose that every fibre of `S`
over `R` has dimension at most `n`. Then the classes of the relations form a basis over `S` of the
conormal module of the presentation. -/
@[stacks 00SV]
noncomputable def basisCotangent (hP : Nat.card ι = n + Nat.card σ)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber S) ≤ n) :
    Module.Basis σ S P.toExtension.Cotangent :=
  (Module.Basis.mk (P.linearIndependent_toCotangent_relation hP hfib)
    (Ideal.span_range_toCotangent_eq_top (I := P.toExtension.ker)
      (f := fun j ↦ ⟨P.relation j, P.relation_mem_ker j⟩) P.span_range_relation_eq_ker).ge).mapₛₗ
    (P.toExtension.cotangentEquivOfEqKerₛₗ rfl)

/-- The `j`-th vector of `Algebra.Presentation.basisCotangent` is the class of the `j`-th
relation. -/
@[simp]
theorem basisCotangent_apply (hP : Nat.card ι = n + Nat.card σ)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber S) ≤ n) (j : σ) :
    P.basisCotangent hP hfib j = Extension.Cotangent.mk ⟨P.relation j, P.relation_mem_ker j⟩ := by
  rw [basisCotangent, Module.Basis.mapₛₗ_apply, Module.Basis.mk_apply,
    Extension.cotangentEquivOfEqKerₛₗ_apply, Extension.cotangentEquivOfEqKer_toCotangent]

/-- `Algebra.Presentation.basisCotangent` is the family of the classes of the relations. -/
@[simp]
theorem coe_basisCotangent (hP : Nat.card ι = n + Nat.card σ)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber S) ≤ n) :
    ⇑(P.basisCotangent hP hfib) =
      fun j ↦ Extension.Cotangent.mk ⟨P.relation j, P.relation_mem_ker j⟩ :=
  funext (P.basisCotangent_apply hP hfib)

/-- The conormal module of a relative global complete intersection is free. -/
theorem free_cotangent (hP : Nat.card ι = n + Nat.card σ)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber S) ≤ n) :
    Module.Free S P.toExtension.Cotangent :=
  .of_basis (P.basisCotangent hP hfib)

/-- The conormal module of a relative global complete intersection with `c` relations has rank
`c` at every prime. -/
theorem rankAtStalk_cotangent (hP : Nat.card ι = n + Nat.card σ)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber S) ≤ n) (p : PrimeSpectrum S) :
    Module.rankAtStalk P.toExtension.Cotangent p = Nat.card σ :=
  (P.basisCotangent hP hfib).rankAtStalk_eq_nat_card p

end Algebra.Presentation
