/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import TauCeti.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Smooth.Basic
import TauCeti.RingTheory.Kaehler.BaseChange
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.RingHom.Quotient

/-!
# Kähler differentials along a formally étale extension

For a tower `R → S → T` with `T` formally étale over `S`, Mathlib's
`KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale` identifies `T ⊗[S] Ω[S⁄R]` with
`Ω[T⁄R]`. This file records what that says about bases, and proves a converse.

An `S`-basis of `Ω[S⁄R]` becomes a `T`-basis of `Ω[T⁄R]` on the same index type, each basis
vector going to its image under `KaehlerDifferential.map`. The motivating application is a tower of
fields `k → K → F` with `F/K` separable algebraic, so that `Algebra.FormallyEtale.of_isSeparable`
supplies the hypothesis: the differentials of `F` over `k` are then computed by those of `K`
over `k`.

Conversely, if `H¹(L_{T/R}) = 0` and `T ⊗[S] Ω[S⁄R] → Ω[T⁄R]` is bijective, then `T`
is formally étale over `S`. By the Jacobi–Zariski sequence

`H¹(L_{T/R}) → H¹(L_{T/S}) → T ⊗[S] Ω[S⁄R] → Ω[T⁄R] → Ω[T⁄S] → 0`,

`Ω[T⁄S]` vanishes when the middle map is surjective, and `H¹(L_{T/S})` vanishes when it is
injective, since `H¹(L_{T/R}) = 0` by hypothesis. The typical use is with `S` a polynomial
ring over `R`: if the differentials `d aᵢ` of elements `aᵢ` of a formally smooth `R`-algebra `T`
form a basis of `Ω[T⁄R]`, then `T` is formally étale over `R[Xᵢ]` via `Xᵢ ↦ aᵢ`, and étale when `T`
is smooth over `R` (`TauCeti.etale_aeval_of_basis`). Base changing along `R[Xᵢ] → R`, `Xᵢ ↦ 0`,
the common zero locus `T ⧸ (aᵢ)` of such elements is then étale over `R`
(`RingHom.Etale.etale_quotient_span_range`).

## Main declarations

* `TauCeti.kaehlerBasisOfFormallyEtale`: the induced basis of `Ω[T⁄R]`, with coordinates
  computed by `TauCeti.kaehlerBasisOfFormallyEtale_repr_map` and determinants by
  `TauCeti.kaehlerBasisOfFormallyEtale_det_map`;
* `TauCeti.formallyEtale_of_bijective_mapBaseChange` and
  `TauCeti.formallyEtale_iff_bijective_mapBaseChange`: formal étaleness of `T` over `S` when
  `H¹(L_{T/R}) = 0`;
* `KaehlerDifferential.isBaseChange_map_of_formallyEtale`: for `A' → B'` mapping to `A → B` with `A`
  and `B` formally étale over `A'` and `B'`, if `Ω[B'⁄k]` is the base change of `Ω[A'⁄k]`, then
  `Ω[B⁄k]` is the base change of `Ω[A⁄k]`;
* `KaehlerDifferential.isBaseChange_map_iff_bijective_mapBaseChange`: base change of differentials
  as an `IsBaseChange` statement and as bijectivity of `mapBaseChange`;
* `TauCeti.bijective_mapBaseChange_of_basis`: `T ⊗[S] Ω[S⁄R] → Ω[T⁄R]` is bijective when it
  carries a basis to a basis;
* `Module.Basis.finitePresentation_mvPolynomial`: a finitely presented `R`-algebra over
  `R[Xᵢ]` whose Kähler differentials have an `ι`-indexed basis is finitely presented over `R[Xᵢ]`;
* `TauCeti.formallyEtale_polynomial_aeval_of_basis`: the one-variable criterion for a formally
  smooth algebra.
* `TauCeti.etale_aeval_of_basis`: a smooth algebra is étale over the polynomial ring on elements
  whose differentials form a basis of its differentials;
* `Module.Basis.etale_aeval_localization_away_det`: after inverting the determinant of the
  differentials of finitely many elements in a basis of the differentials of a smooth algebra, it is
  étale over the polynomial ring on those elements;
* `RingHom.Etale.etale_quotient_span_range`: the common zero locus of étale coordinates is étale
  over the base.
* `Ideal.exists_etale_comp_aeval_of_linearIndependent_residueField`: the Jacobian criterion at a
  prime `q` of a finitely presented algebra `A`, formally smooth at `q`: if the differentials of
  `a₁, …, aₙ ∈ A` reduce to a basis of the fibre of the differentials at `q`, then
  `R[Xᵢ] → A`, `Xᵢ ↦ aᵢ`, is étale after inverting some element outside `q`.

## References

* The Stacks Project, Tag 00S2, for the Jacobi–Zariski sequence.
* [The Stacks Project, Lemma 29.37.15 (02GU)](https://stacks.math.columbia.edu/tag/02GU), for the
  Jacobian criterion at a point.
* The QPainleve project (<https://github.com/q-painleve-lean/QPainleve>, Apache-2.0), file
  `QPainleve/AlgebraicGeometry/Curves/Node/Transverse.lean`, whose two-variable étale coordinate
  map on a smooth surface is adapted in
  `Ideal.exists_etale_comp_aeval_of_linearIndependent_residueField`.
-/

public section

noncomputable section

namespace TauCeti

open Module TensorProduct _root_.KaehlerDifferential

variable (R S T : Type*) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T]

section Basis

variable [Algebra.FormallyEtale S T]

/-- The `T`-basis of `Ω[T⁄R]` induced by an `S`-basis of `Ω[S⁄R]`, when `T` is formally étale
over `S`. Its vectors are the images of the given ones under `KaehlerDifferential.map`, as
recorded in `TauCeti.kaehlerBasisOfFormallyEtale_apply`. -/
def kaehlerBasisOfFormallyEtale {ι : Type*} (b : Basis ι S Ω[S⁄R]) : Basis ι T Ω[T⁄R] :=
  (b.baseChange T).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T)

@[simp]
theorem kaehlerBasisOfFormallyEtale_apply {ι : Type*} (b : Basis ι S Ω[S⁄R]) (i : ι) :
    kaehlerBasisOfFormallyEtale R S T b i = KaehlerDifferential.map R R S T (b i) := by
  simp [kaehlerBasisOfFormallyEtale, KaehlerDifferential.mapBaseChange_tmul]

/-- The coordinates of the image of `ω ∈ Ω[S⁄R]` in the induced basis of `Ω[T⁄R]` are the images
of the coordinates of `ω`. -/
@[simp]
theorem kaehlerBasisOfFormallyEtale_repr_map {ι : Type*} (b : Basis ι S Ω[S⁄R]) (ω : Ω[S⁄R])
    (i : ι) :
    (kaehlerBasisOfFormallyEtale R S T b).repr (map R R S T ω) i = algebraMap S T (b.repr ω i) := by
  have : map R R S T ω = tensorKaehlerEquivOfFormallyEtale R S T (1 ⊗ₜ ω) := by
    simp [mapBaseChange_tmul]
  simp [kaehlerBasisOfFormallyEtale, -tensorKaehlerEquivOfFormallyEtale_apply, this,
    Algebra.smul_def]

/-- The determinant, in the induced basis of `Ω[T⁄R]`, of the images of differentials of `S` is
the image of their determinant in the original basis. -/
theorem kaehlerBasisOfFormallyEtale_det_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι S Ω[S⁄R]) (v : ι → Ω[S⁄R]) :
    (kaehlerBasisOfFormallyEtale R S T b).det (fun i ↦ map R R S T (v i)) =
      algebraMap S T (b.det v) := by
  simp only [Basis.det_apply, RingHom.map_det]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply]

end Basis

variable {R S T}

/-- If `H¹(L_{T/R}) = 0` and `T ⊗[S] Ω[S⁄R] → Ω[T⁄R]` is bijective, then `T` is
formally étale over `S`. -/
theorem formallyEtale_of_bijective_mapBaseChange [Subsingleton (Algebra.H1Cotangent R T)]
    (h : Function.Bijective (mapBaseChange R S T)) : Algebra.FormallyEtale S T := by
  exact ⟨(subsingleton_kaehlerDifferential_iff_range_mapBaseChange_eq_top R S T).mpr
    (LinearMap.range_eq_top.mpr h.2), subsingleton_h1Cotangent_of_injective_mapBaseChange h.1⟩

/-- If `H¹(L_{T/R}) = 0`, `T` is formally étale over `S` exactly when
`T ⊗[S] Ω[S⁄R] → Ω[T⁄R]` is bijective. -/
theorem formallyEtale_iff_bijective_mapBaseChange [Subsingleton (Algebra.H1Cotangent R T)] :
    Algebra.FormallyEtale S T ↔ Function.Bijective (mapBaseChange R S T) :=
  ⟨fun _ ↦ (tensorKaehlerEquivOfFormallyEtale R S T).bijective,
    formallyEtale_of_bijective_mapBaseChange⟩

/-- The map `T ⊗[S] Ω[S⁄R] → Ω[T⁄R]` is bijective when it carries the base change of a basis of
`Ω[S⁄R]` to a basis of `Ω[T⁄R]`. -/
theorem bijective_mapBaseChange_of_basis {ι : Type*} (bS : Basis ι S Ω[S⁄R])
    (bT : Basis ι T Ω[T⁄R]) (h : ∀ i, map R R S T (bS i) = bT i) :
    Function.Bijective (mapBaseChange R S T) := by
  have : mapBaseChange R S T = ((bS.baseChange T).equiv bT (Equiv.refl ι)).toLinearMap :=
    (bS.baseChange T).ext fun i ↦ by
      simp only [LinearEquiv.coe_toLinearMap, Basis.equiv_apply, Equiv.refl_apply]
      simpa using h i
  rw [this]
  exact LinearEquiv.bijective _

/-- A finitely presented `R`-algebra `T` over `R[Xᵢ]` whose Kähler differentials have an
`ι`-indexed basis is finitely presented over `R[Xᵢ]`. -/
theorem _root_.Module.Basis.finitePresentation_mvPolynomial {ι : Type*}
    [Algebra (MvPolynomial ι R) T] [IsScalarTower R (MvPolynomial ι R) T]
    [Algebra.FinitePresentation R T]
    (b : Basis ι T Ω[T⁄R]) : Algebra.FinitePresentation (MvPolynomial ι R) T := by
  by_cases hT : Subsingleton T
  · -- the zero ring is the quotient of `R[Xᵢ]` by the unit ideal
    exact .of_surjective (f := Algebra.ofId (MvPolynomial ι R) T)
      (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩)
      (by rw [RingHom.ker_eq_top_of_subsingleton]; exact Ideal.fg_top _)
  · have := not_subsingleton_iff_nontrivial.mp hT
    have : Finite ι := Module.Finite.finite_basis b
    exact .of_restrict_scalars_finitePresentation R _ _

/-- **The Jacobian criterion for étaleness.** If `T` is smooth over `R` and the differentials
`d aᵢ` of elements `aᵢ` of `T` form a basis of `Ω[T⁄R]`, then `T` is étale over the
polynomial ring `R[Xᵢ]` via `Xᵢ ↦ aᵢ`. The index type is then automatically finite unless `T` is
trivial. -/
theorem etale_aeval_of_basis [Algebra.Smooth R T] {ι : Type*} (a : ι → T)
    (b : Basis ι T Ω[T⁄R]) (hb : ∀ i, b i = D R T (a i)) :
    (MvPolynomial.aeval (R := R) a).toRingHom.Etale := by
  let := (MvPolynomial.aeval (R := R) a).toAlgebra
  have : IsScalarTower R (MvPolynomial ι R) T := .of_algebraMap_eq fun r ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have : Algebra.FormallyEtale (MvPolynomial ι R) T :=
    formallyEtale_of_bijective_mapBaseChange <|
      bijective_mapBaseChange_of_basis (mvPolynomialBasis R ι) b fun i ↦ by
        rw [mvPolynomialBasis_apply, map_D, hb, RingHom.algebraMap_toAlgebra]
        simp
  have := b.finitePresentation_mvPolynomial
  exact RingHom.etale_algebraMap.mpr ⟨inferInstance, inferInstance⟩

/-- If `H¹(L_{T/R}) = 0` and `dx` is a basis of `Ω[T⁄R]`, then `T` is formally étale over
`R[X]` via `X ↦ x`. -/
theorem formallyEtale_polynomial_aeval_of_basis [Subsingleton (Algebra.H1Cotangent R T)]
    (x : T) (b : Basis Unit T Ω[T⁄R]) (hb : ∀ i, b i = D R T x) :
    (Polynomial.aeval (R := R) x).toRingHom.FormallyEtale := by
  let f := Polynomial.aeval (R := R) x
  let : Algebra (Polynomial R) T := f.toAlgebra
  have := IsScalarTower.of_algHom f
  apply formallyEtale_of_bijective_mapBaseChange (R := R)
  refine bijective_mapBaseChange_of_basis (polynomialBasis R) b (fun i ↦ ?_)
  rw [polynomialBasis_apply, map_D, hb]
  exact congrArg (D R T) (Polynomial.aeval_X x)

end TauCeti

namespace KaehlerDifferential

open TensorProduct

/-- The map `Ω[A⁄k] → Ω[B⁄k]` exhibits `Ω[B⁄k]` as the base change of `Ω[A⁄k]` along `A → B` exactly
when `B ⊗[A] Ω[A⁄k] → Ω[B⁄k]` is bijective. -/
theorem isBaseChange_map_iff_bijective_mapBaseChange {k A B : Type*} [CommRing k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] :
    IsBaseChange B (map k k A B) ↔ Function.Bijective (mapBaseChange k A B) := by
  refine ⟨fun h ↦ ?_, fun h ↦ .of_equiv (.ofBijective _ h) (by simp)⟩
  have e : h.equiv.toLinearMap = mapBaseChange k A B :=
    TauCeti.kaehlerBaseChange_linearMap_ext fun a ↦ by simp [IsBaseChange.equiv_tmul]
  rw [← e]
  exact h.equiv.bijective

/-- Let `A' → B'` map to `A → B` over `k`, with `A` and `B` formally étale over `A'` and `B'`. If
`Ω[B'⁄k]` is the base change of `Ω[A'⁄k]` along `A' → B'`, then `Ω[B⁄k]` is the base change of
`Ω[A⁄k]` along `A → B`. For `A' = B' = A` this is Mathlib's
`KaehlerDifferential.isBaseChange_of_formallyEtale`. -/
theorem isBaseChange_map_of_formallyEtale {k A' B' A B : Type*} [CommRing k] [CommRing A']
    [CommRing B'] [CommRing A] [CommRing B] [Algebra k A'] [Algebra k B'] [Algebra k A]
    [Algebra k B] [Algebra A' B'] [Algebra A B] [Algebra A' A] [Algebra B' B] [Algebra A' B]
    [IsScalarTower k A' B'] [IsScalarTower k A B] [IsScalarTower k A' A] [IsScalarTower k B' B]
    [IsScalarTower A' A B] [IsScalarTower A' B' B] [Algebra.FormallyEtale A' A]
    [Algebra.FormallyEtale B' B] (h : IsBaseChange B' (map k k A' B')) :
    IsBaseChange B (map k k A B) := by
  have := IsScalarTower.to₁₂₄ k A' A B
  have e : (map k k A B).restrictScalars A' ∘ₗ map k k A' A =
      (map k k B' B).restrictScalars A' ∘ₗ map k k A' B' :=
    Derivation.liftKaehlerDifferential_unique _ _ <| by
      ext
      simp [← IsScalarTower.algebraMap_apply]
  refine (isBaseChange_of_formallyEtale k A' A).of_comp ?_
  rw [e]
  exact h.comp (isBaseChange_of_formallyEtale k B' B)

end KaehlerDifferential

namespace Module.Basis

open KaehlerDifferential MvPolynomial

/-- If `W₁` is smooth over `A` and `d` is the determinant of the differentials `d aᵢ` in a basis
of `Ω[W₁⁄A]`, then after inverting `d` the map `A[Xᵢ] → W₁[1/d]` given by `Xᵢ ↦ aᵢ` is étale. -/
theorem etale_aeval_localization_away_det {A W₁ : Type*} [CommRing A] [CommRing W₁]
    [Algebra A W₁] [Algebra.Smooth A W₁] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bW₁ : Basis ι W₁ Ω[W₁⁄A]) (a : ι → W₁) (d : W₁)
    (hd : d = bW₁.det fun i ↦ D A W₁ (a i)) :
    (MvPolynomial.aeval (R := A)
      fun i ↦ algebraMap W₁ (Localization.Away d) (a i)).toRingHom.Etale := by
  subst hd
  set d := bW₁.det fun i ↦ D A W₁ (a i)
  -- The differentials of the `aᵢ` form a basis of `Ω[W'⁄A]`: their determinant in the basis
  -- induced by `bW₁` is the unit `d`.
  let bW' := TauCeti.kaehlerBasisOfFormallyEtale A W₁ (Localization.Away d) bW₁
  have hdet : bW'.det (fun i ↦ D A (Localization.Away d) (algebraMap W₁ _ (a i))) =
      algebraMap W₁ (Localization.Away d) d := by
    rw [← TauCeti.kaehlerBasisOfFormallyEtale_det_map]
    congr 1
    ext i
    simp
  obtain ⟨hli, hspan⟩ := bW'.is_basis_iff_det.mpr
    (hdet ▸ IsLocalization.Away.algebraMap_isUnit d)
  have : Algebra.Smooth A (Localization.Away d) := .comp A W₁ _
  exact TauCeti.etale_aeval_of_basis _ (.mk hli hspan.ge) fun i ↦ by simp

/-- **The common zero locus of étale coordinates is étale over the base.** If `x : ι → W` makes `W`
étale over the polynomial ring `A[Xᵢ]`, then `W ⧸ (x)` is étale over `A`: it is the base change of
`A[Xᵢ] → W`, `Xᵢ ↦ xᵢ`, along `A[Xᵢ] → A[Xᵢ] ⧸ (Xᵢ) ≃ A`. -/
theorem _root_.RingHom.Etale.etale_quotient_span_range {A W : Type*} [CommRing A] [CommRing W]
    [Algebra A W] {ι : Type*} {x : ι → W} (hx : (aeval (R := A) x).toRingHom.Etale) :
    Algebra.Etale A (W ⧸ Ideal.span (Set.range x)) := by
  let R := MvPolynomial ι A
  let _ : Algebra R W := (aeval x).toRingHom.toAlgebra
  have : Algebra.Etale R W := RingHom.etale_algebraMap.mp hx
  have : IsScalarTower A R W := .of_algebraMap_eq fun a ↦ (aeval_C x a).symm
  let J := idealOfVars ι A
  -- `R ⧸ (X) ≃ A` through the constant coefficient.
  let c : R →ₐ[A] A := { constantCoeff with commutes' := constantCoeff_C ι }
  have hc : J = RingHom.ker (c : R →+* A) := (ker_constantCoeff A ι).symm
  have : Algebra.Etale A (R ⧸ J) := .of_equiv ((Ideal.quotientEquivAlgOfEq A hc).trans
    (Ideal.quotientKerAlgEquivOfRightInverse (f := c) (g := C) (constantCoeff_C ι))).symm
  have : IsScalarTower A (R ⧸ J) (W ⧸ J.map (algebraMap R W)) :=
    .of_algebraMap_eq (R := A) (S := R ⧸ J) fun a ↦ by
      rw [← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap,
        IsScalarTower.algebraMap_apply A R W, Ideal.Quotient.algebraMap_quotient_map_quotient]
  have : Algebra.Etale A (W ⧸ J.map (algebraMap R W)) := .comp A (R ⧸ J) _
  -- `(X) W = (x)`.
  refine .of_equiv (Ideal.quotientEquivAlgOfEq A (I := J.map (algebraMap R W)) ?_)
  rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, map_aeval_idealOfVars]


end Module.Basis

namespace Ideal

open KaehlerDifferential MvPolynomial IsLocalRing

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing L] [Algebra A L]
  [Algebra R L] [IsScalarTower R A L]

/-- **The Jacobian criterion at a prime.** Let `A` be a finitely presented `R`-algebra, `q` a prime
of `A` and `L = A_q`, formally smooth over `R`. If the differentials `d aᵢ` of finitely many
elements `aᵢ ∈ A` reduce to a basis of the fibre `κ(q) ⊗ Ω[L⁄R]`, then `R[Xᵢ] → A`, `Xᵢ ↦ aᵢ`, is
étale on a neighbourhood `D(d)` of `q`: it becomes étale after inverting `d`, or any multiple
`d * e`. -/
theorem exists_etale_comp_aeval_of_linearIndependent_residueField [Algebra.FinitePresentation R A]
    (q : Ideal A) [q.IsPrime] [IsLocalization.AtPrime L q] [IsLocalRing L]
    [Algebra.FormallySmooth R L] {ι : Type*} [Finite ι] (a : ι → A)
    (hli : LinearIndependent (IsLocalRing.ResidueField L)
      fun i ↦ (1 : IsLocalRing.ResidueField L) ⊗ₜ[L] D R L (algebraMap A L (a i)))
    (hspan : Submodule.span (IsLocalRing.ResidueField L)
      (Set.range fun i ↦ (1 : IsLocalRing.ResidueField L) ⊗ₜ[L] D R L (algebraMap A L (a i))) = ⊤) :
    ∃ d ∉ q, ∀ (e : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away (d * e) S],
      ((algebraMap A S).comp (aeval (R := R) a).toRingHom).Etale := by
  let P := MvPolynomial ι R
  let : Algebra P A := (aeval (R := R) a).toRingHom.toAlgebra
  have : IsScalarTower R P A := .of_algebraMap_eq fun r ↦ ((aeval a).commutes r).symm
  let : Algebra P L := ((algebraMap A L).comp (algebraMap P A)).toAlgebra
  have : IsScalarTower P A L := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R P L := .of_algebraMap_eq fun r ↦ by
    simp only [IsScalarTower.algebraMap_apply R A L, IsScalarTower.algebraMap_apply R P A,
      RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
  have : Algebra.EssFiniteType A L := .of_isLocalization L q.primeCompl
  have : Algebra.EssFiniteType R L := .comp R A L
  -- The differentials `d aᵢ` form a basis of `Ω[L⁄R]`, by Nakayama's lemma.
  obtain ⟨b, hb⟩ := Module.exists_basis_of_basis_baseChange
    (fun i ↦ D R L (algebraMap A L (a i))) hli hspan
    (Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective)
  -- Hence `L` is formally étale over `P`, that is `A` is étale over `P` at `q`.
  have : Algebra.FormallyEtale P L := TauCeti.formallyEtale_of_bijective_mapBaseChange
    (TauCeti.bijective_mapBaseChange_of_basis (mvPolynomialBasis R ι) b fun i ↦ by
      rw [mvPolynomialBasis_apply, map_D, hb]
      exact congrArg (D R L ∘ algebraMap A L) (aeval_X a i))
  have : Algebra.IsEtaleAt P q := .of_equiv
    ((IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) L).restrictScalars P).symm
  have : Algebra.FinitePresentation P A := .of_restrict_scalars_finitePresentation R P A
  obtain ⟨d, hd, het⟩ := Algebra.exists_etale_of_isEtaleAt (R := P) q
  refine ⟨d, hd, fun e S _ _ _ ↦ ?_⟩
  have hsub : (PrimeSpectrum.basicOpen (d * e) : Set (PrimeSpectrum A)) ⊆
      Algebra.etaleLocus P A := by
    rw [PrimeSpectrum.basicOpen_mul]
    exact Set.inter_subset_left.trans (Algebra.basicOpen_subset_etaleLocus_iff_etale.mpr het)
  have : Algebra.Etale P (Localization.Away (d * e)) :=
    Algebra.basicOpen_subset_etaleLocus_iff_etale.mp hsub
  let : Algebra P S := ((algebraMap A S).comp (algebraMap P A)).toAlgebra
  have : IsScalarTower P A S := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.Etale P S := .of_equiv ((IsLocalization.algEquiv (Submonoid.powers (d * e))
    (Localization.Away (d * e)) S).restrictScalars P)
  exact RingHom.etale_algebraMap.mpr this

end Ideal
