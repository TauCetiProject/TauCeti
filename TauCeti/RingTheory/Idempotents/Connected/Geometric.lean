/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.Topology.Connected.CardComponents
import TauCeti.Algebra.TensorProduct.CommonOverfield
import TauCeti.RingTheory.Idempotents.Connected.ScalarExtension
import TauCeti.RingTheory.Spectrum.Prime.TensorProduct
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.Topology.ConnectedComponents

/-!
# Geometric connectedness of algebras over a field

Let `A` be a commutative algebra over a field `k`. This file studies when the spectrum of
`A ⊗[k] K` is connected for every field `K` over `k`, that is, when `A` is geometrically connected.
Everything is stated for prime spectra, so the base field, the algebra and the extension fields
may lie in independent universes.

The main results are the following.

* Geometric connectedness can be tested over a single algebraically closed extension.
* A connected algebra with a `k`-rational point, that is, an augmentation `A →ₐ[k] k`, is
  geometrically connected. The rational point is needed: a separable quadratic extension `L` of `k`
  is connected, while `L ⊗[k] L` is a product of two fields.
* The tensor product of a connected algebra with a geometrically connected algebra is connected.

No finiteness hypothesis is needed. These are the affine inputs for the identity component of an
affine group over an arbitrary field: the counit is a rational point of every connected component
through the identity.

## Implementation notes

For a rational point, the projection `Spec (A ⊗[k] L) → Spec A` for an algebraic extension `L` of
`k` is open and, being integral, closed, and its fibre over the rational point is a single point
(`PrimeSpectrum.asIdeal_eq_ker_tensorProduct_of_comap_eq_ker`).
Mathlib's `IsOpenMap.enatCard_connectedComponents_le_encard_preimage_singleton` then bounds the
number of connected components by one.

For the tensor product, the projection `Spec (B ⊗[k] A) → Spec B` is open with connected fibres
`Spec (A ⊗[k] κ(x))`. An idempotent `e` therefore splits `Spec B` into the two disjoint open images
of `D(e)` and `D(1 - e)`, one of which is empty.

The scheme-theoretic counterparts, for schemes in a single universe, are
`TauCeti.geometricallyConnected_of_section` and `TauCeti.geometricallyConnected_tensorProduct`.

## Main declarations

* `TauCeti.connectedSpace_primeSpectrum_tensorProduct_of_isAlgClosed_tensorProduct`: connectedness
  over one algebraically closed extension gives connectedness over every field extension.
* `TauCeti.connectedSpace_primeSpectrum_tensorProduct_of_algHom`: a connected algebra with a
  rational point is geometrically connected.
* `TauCeti.connectedSpace_primeSpectrum_tensorProduct_of_forall_field`: the tensor product of a
  connected algebra and a geometrically connected algebra is connected.
* `TauCeti.connectedSpace_primeSpectrum_tensorProduct_of_tower`: connectedness of
  `K ⊗[R] A` descends to `k ⊗[R] A` for a faithfully flat algebra `K` over `k`.
* `AlgHom.connectedSpace_primeSpectrum_tensorProduct_of_faithfullyFlat`: connectedness of
  `k ⊗[R] B` descends to `k ⊗[R] A` along a faithfully flat homomorphism `A → B` of `R`-algebras.

## References

* [The Stacks Project, Lemma 33.7.14 (04KV)](https://stacks.math.columbia.edu/tag/04KV), the case
  of a rational point.
* [The Stacks Project, Lemma 33.7.4 (0385)](https://stacks.math.columbia.edu/tag/0385), for the
  tensor product.
* J. S. Milne, *Algebraic Groups* (2017), Proposition 1.34.
-/

public section

open PrimeSpectrum
open scoped TensorProduct

namespace TauCeti

universe u v w x

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]

/-- **Geometric connectedness can be tested over one algebraically closed extension.** If the
spectrum of `L ⊗[k] A` is connected for a single algebraically closed field `L` over `k`, then the
spectrum of `A ⊗[k] K` is connected for every field `K` over `k`. -/
theorem connectedSpace_primeSpectrum_tensorProduct_of_isAlgClosed_tensorProduct
    (k : Type u) [Field k] (A : Type v) [CommRing A] [Algebra k A]
    (L : Type w) [Field L] [Algebra k L] [IsAlgClosed L]
    [ConnectedSpace (PrimeSpectrum (L ⊗[k] A))] (K : Type x) [Field K] [Algebra k K] :
    ConnectedSpace (PrimeSpectrum (A ⊗[k] K)) := by
  let d := Algebra.TensorProduct.commonOverfield k L K
  have hextended : ConnectedSpace (PrimeSpectrum ((L ⊗[k] A) ⊗[L] d.Ω)) :=
    connectedSpace_primeSpectrum_tensorProduct_of_isAlgClosed L (L ⊗[k] A) d.Ω
  have hΩ : ConnectedSpace (PrimeSpectrum (A ⊗[k] d.Ω)) :=
    (homeomorphOfRingEquiv (d.comparison A)).connectedSpace_iff.mp hextended
  exact (d.map A).toRingHom.connectedSpace_primeSpectrum_of_injective (d.map_injective A)

/-- A connected algebra with a rational point stays connected after extension of scalars to an
algebraic field extension. -/
private theorem connectedSpace_primeSpectrum_tensorProduct_of_algHom_of_isAlgebraic
    [ConnectedSpace (PrimeSpectrum A)] (ε : A →ₐ[k] k) (L : Type w) [Field L] [Algebra k L]
    [Algebra.IsAlgebraic k L] : ConnectedSpace (PrimeSpectrum (A ⊗[k] L)) := by
  let f : PrimeSpectrum (A ⊗[k] L) → PrimeSpectrum A := comap (algebraMap A (A ⊗[k] L))
  have hopen : IsOpenMap f := isOpenMap_comap_algebraMap_tensorProduct_of_field
  have hclosed : IsClosedMap f :=
    isClosedMap_comap_of_isIntegral _ (algebraMap_isIntegral_iff.mpr inferInstance)
  let φ : A ⊗[k] L →ₐ[k] L := (Algebra.TensorProduct.lid k L).toAlgHom.comp
    (Algebra.TensorProduct.map ε (AlgHom.id k L))
  let x₀ : PrimeSpectrum A := ⟨RingHom.ker (ε : A →+* k), RingHom.ker_isPrime _⟩
  -- The fibre over the rational point is the single point cut out by the kernel of `φ`.
  have hfib : (f ⁻¹' {x₀}).Subsingleton := fun y hy y' hy' ↦
    PrimeSpectrum.ext
      ((asIdeal_eq_ker_tensorProduct_of_comap_eq_ker ε L (congrArg asIdeal hy)).trans
        (asIdeal_eq_ker_tensorProduct_of_comap_eq_ker ε L (congrArg asIdeal hy')).symm)
  have : Nonempty (PrimeSpectrum (A ⊗[k] L)) :=
    ⟨⟨RingHom.ker (φ : A ⊗[k] L →+* L), RingHom.ker_isPrime _⟩⟩
  have : Subsingleton (ConnectedComponents (PrimeSpectrum (A ⊗[k] L))) :=
    (ENat.card_le_one_iff_subsingleton _).mp
      ((hopen.enatCard_connectedComponents_le_encard_preimage_singleton hclosed x₀).trans
        (Set.encard_le_one_iff_subsingleton.mpr hfib))
  have : PreconnectedSpace (PrimeSpectrum (A ⊗[k] L)) :=
    preconnectedSpace_iff_subsingleton_connectedComponents.mpr this
  exact ⟨inferInstance⟩

/-- **A connected algebra with a rational point is geometrically connected.** If the spectrum of
a `k`-algebra `A` is connected and `A` has an augmentation `ε : A →ₐ[k] k`, then the spectrum of
`A ⊗[k] K` is connected for every field `K` over `k`. -/
theorem connectedSpace_primeSpectrum_tensorProduct_of_algHom
    [ConnectedSpace (PrimeSpectrum A)] (ε : A →ₐ[k] k) (K : Type w) [Field K] [Algebra k K] :
    ConnectedSpace (PrimeSpectrum (A ⊗[k] K)) := by
  have h := connectedSpace_primeSpectrum_tensorProduct_of_algHom_of_isAlgebraic ε
    (AlgebraicClosure k)
  have : ConnectedSpace (PrimeSpectrum (AlgebraicClosure k ⊗[k] A)) :=
    (homeomorphOfRingEquiv
      (Algebra.TensorProduct.comm k A (AlgebraicClosure k)).toRingEquiv).connectedSpace_iff.mp h
  exact connectedSpace_primeSpectrum_tensorProduct_of_isAlgClosed_tensorProduct k A
    (AlgebraicClosure k) K

section TensorProduct

variable {B : Type w} [CommRing B] [Algebra k B]
  (hA : ∀ (K : Type w) [Field K] [Algebra k K], ConnectedSpace (PrimeSpectrum (A ⊗[k] K)))

include hA

/-- The fibre of `Spec (B ⊗[k] A) → Spec B` over a point `x` is the spectrum of `A ⊗[k] κ(x)`,
which is connected when `A` is geometrically connected. -/
private theorem connectedSpace_primeSpectrum_tensorProduct_residueField (x : PrimeSpectrum B) :
    ConnectedSpace (PrimeSpectrum ((B ⊗[k] A) ⊗[B] x.asIdeal.ResidueField)) :=
  let κ := x.asIdeal.ResidueField
  let e : ((B ⊗[k] A) ⊗[B] κ) ≃+* (A ⊗[k] κ) :=
    (Algebra.TensorProduct.comm B (B ⊗[k] A) κ).toRingEquiv.trans
      ((Algebra.TensorProduct.cancelBaseChange k B B κ A).toRingEquiv.trans
        (Algebra.TensorProduct.comm k κ A).toRingEquiv)
  (homeomorphOfRingEquiv e).connectedSpace_iff.mpr (hA κ)

/-- For an idempotent `e` of `B ⊗[k] A` with `A` geometrically connected, the images of `D(e)` and
`D(1 - e)` in `Spec B` are complementary: `e` is zero or one on each connected fibre. -/
private theorem mem_image_comap_basicOpen_one_sub_iff {e : B ⊗[k] A} (he : IsIdempotentElem e)
    (x : PrimeSpectrum B) :
    x ∈ comap (algebraMap B (B ⊗[k] A)) '' basicOpen (1 - e) ↔
      x ∉ comap (algebraMap B (B ⊗[k] A)) '' basicOpen e := by
  have := connectedSpace_primeSpectrum_tensorProduct_residueField hA x
  have : Nontrivial ((B ⊗[k] A) ⊗[B] x.asIdeal.ResidueField) :=
    nontrivial_of_connectedSpace_primeSpectrum
  rw [mem_image_comap_basicOpen, mem_image_comap_basicOpen, not_not]
  rcases (he.map (algebraMap (B ⊗[k] A)
    ((B ⊗[k] A) ⊗[B] x.asIdeal.ResidueField))).eq_zero_or_eq_one_of_preconnectedSpace with h | h
  · rw [map_sub, map_one, h, sub_zero]
    exact iff_of_true not_isNilpotent_one IsNilpotent.zero
  · rw [map_sub, map_one, h, sub_self]
    exact iff_of_false (not_not_intro IsNilpotent.zero) not_isNilpotent_one

/-- **The tensor product of a connected algebra and a geometrically connected algebra is
connected.** If the spectrum of `B` is connected and the spectrum of `A ⊗[k] K` is connected for
every field `K` over `k`, then the spectrum of `B ⊗[k] A` is connected. -/
theorem connectedSpace_primeSpectrum_tensorProduct_of_forall_field
    [ConnectedSpace (PrimeSpectrum B)] : ConnectedSpace (PrimeSpectrum (B ⊗[k] A)) := by
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum B) := inferInstance
  have := connectedSpace_primeSpectrum_tensorProduct_residueField hA x
  have : Nontrivial ((B ⊗[k] A) ⊗[B] x.asIdeal.ResidueField) :=
    nontrivial_of_connectedSpace_primeSpectrum
  have : Nontrivial (B ⊗[k] A) :=
    (algebraMap (B ⊗[k] A) ((B ⊗[k] A) ⊗[B] x.asIdeal.ResidueField)).domain_nontrivial
  have hopen : IsOpenMap (comap (algebraMap B (B ⊗[k] A))) :=
    isOpenMap_comap_algebraMap_tensorProduct_of_field
  refine connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mpr fun e he ↦ ?_
  have hcompl : (comap (algebraMap B (B ⊗[k] A)) '' basicOpen e)ᶜ =
      comap (algebraMap B (B ⊗[k] A)) '' basicOpen (1 - e) :=
    Set.ext fun y ↦ (mem_image_comap_basicOpen_one_sub_iff hA he y).symm
  have hclopen : IsClopen (comap (algebraMap B (B ⊗[k] A)) '' basicOpen e) :=
    ⟨isOpen_compl_iff.mp (hcompl ▸ hopen _ (basicOpen (1 - e)).isOpen),
      hopen _ (basicOpen e).isOpen⟩
  rcases _root_.isClopen_iff.mp hclopen with h | h
  · refine Or.inl (he.eq_zero_of_isNilpotent ((basicOpen_eq_bot_iff e).mp ?_))
    exact TopologicalSpace.Opens.ext (Set.image_eq_empty.mp h)
  · refine Or.inr (sub_eq_zero.mp (he.one_sub.eq_zero_of_isNilpotent
      ((basicOpen_eq_bot_iff (1 - e)).mp ?_))).symm
    exact TopologicalSpace.Opens.ext (Set.image_eq_empty.mp (by rw [← hcompl, h, Set.compl_univ]))

end TensorProduct

/-- Let `R → k → K` be a tower of commutative rings with `K` faithfully flat over `k`, for instance
an extension of fields, and let `A` be a commutative `R`-algebra. If the spectrum of `K ⊗[R] A` is
connected, then so is that of `k ⊗[R] A`. -/
theorem connectedSpace_primeSpectrum_tensorProduct_of_tower (R k K A : Type*) [CommRing R]
    [CommRing k] [CommRing K] [CommRing A] [Algebra R k] [Algebra R K] [Algebra k K]
    [IsScalarTower R k K] [Module.FaithfullyFlat k K] [Algebra R A]
    [ConnectedSpace (PrimeSpectrum (K ⊗[R] A))] :
    ConnectedSpace (PrimeSpectrum (k ⊗[R] A)) := by
  have : ConnectedSpace (PrimeSpectrum (K ⊗[k] (k ⊗[R] A))) :=
    (PrimeSpectrum.homeomorphOfRingEquiv
      (Algebra.TensorProduct.cancelBaseChange R k k K A).toRingEquiv).connectedSpace_iff.mpr ‹_›
  exact (Algebra.TensorProduct.includeRight : k ⊗[R] A →ₐ[k] K ⊗[k] (k ⊗[R] A)).toRingHom
    |>.connectedSpace_primeSpectrum_of_injective
      (Module.FaithfullyFlat.tensorProduct_mk_injective _)

/-- **Connected base changes descend along faithfully flat algebra homomorphisms.** Let `f : A → B`
be a faithfully flat homomorphism of commutative `R`-algebras, and let `k` be a commutative
`R`-algebra. If the spectrum of `k ⊗[R] B` is connected, then so is that of `k ⊗[R] A`. -/
theorem _root_.AlgHom.connectedSpace_primeSpectrum_tensorProduct_of_faithfullyFlat
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (hf : f.toRingHom.FaithfullyFlat) (k : Type*) [CommRing k] [Algebra R k]
    [ConnectedSpace (PrimeSpectrum (k ⊗[R] B))] : ConnectedSpace (PrimeSpectrum (k ⊗[R] A)) := by
  let := f.toAlgebra
  have : IsScalarTower R A B := .of_algHom f
  have : Module.FaithfullyFlat A B := RingHom.faithfullyFlat_algebraMap_iff.mp hf
  have : ConnectedSpace (PrimeSpectrum (B ⊗[R] k)) := (PrimeSpectrum.homeomorphOfRingEquiv
    (Algebra.TensorProduct.comm R k B).toRingEquiv).connectedSpace_iff.mp ‹_›
  have := connectedSpace_primeSpectrum_tensorProduct_of_tower R A B k
  exact (PrimeSpectrum.homeomorphOfRingEquiv
    (Algebra.TensorProduct.comm R A k).toRingEquiv).connectedSpace_iff.mp ‹_›

end TauCeti
