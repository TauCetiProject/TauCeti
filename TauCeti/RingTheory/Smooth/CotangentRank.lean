/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.LocallyStandardSmooth
public import Mathlib.RingTheory.Smooth.Local
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.RingTheory.FittingIdeal.BaseChange
public import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import TauCeti.RingTheory.Extension.Presentation.Basic
import TauCeti.RingTheory.RingHom.Locally

/-!
# Smoothness from the rank of the differentials

For a local quotient of a formally smooth algebra with `r` independent differentials and
`c` defining equations, the fibre of the differentials has dimension at least `r - c`.
If its dimension is at most `r - c`, the conormal map is injective and the quotient is
formally smooth. This criterion identifies the smooth part of complete intersection curves
using the first Fitting ideal of their differentials.

In the other direction, the differentials of an algebra that is locally standard smooth of relative
dimension `n`, such as the ring of an affine open in a scheme smooth of relative dimension `n`, have
rank `n` at every prime
(`RingHom.Locally.rankAtStalk_kaehlerDifferential_of_isStandardSmoothOfRelativeDimension`).
This reduces to a standard smooth algebra, since such an algebra is standard smooth on a basic open
around every prime (`RingHom.Locally.exists_isStandardSmoothOfRelativeDimension_away`). Conversely,
a smooth algebra whose differentials have rank `n` at every prime is locally standard smooth of
relative dimension `n` (`RingHom.locally_isStandardSmoothOfRelativeDimension_algebraMap_iff`).

## References

* The Stacks Project, Tag 00T7 (standard smooth algebras and their differentials).
* The local conormal criterion is Mathlib's
  `Algebra.FormallySmooth.iff_injective_lTensor_residueField`.
-/

public section

noncomputable section

open Module TensorProduct IsLocalRing

namespace Algebra.Extension

variable {R S ι σ : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing S]
  [Fintype ι] [Fintype σ]

/-- A local quotient of a formally smooth algebra with `r` independent differentials and
`c` equations is formally smooth if the residue-field fibre of its differentials has
dimension at most `r - c`. The additive bound avoids truncated subtraction. -/
theorem formallySmooth_of_finrank_kaehlerDifferential_add_le
    (P : Extension R S) [FormallySmooth R P.Ring]
    (b : Basis ι P.Ring Ω[P.Ring⁄R]) (s : σ → P.Ring)
    (hs : Ideal.span (Set.range s) = P.ker)
    (h : finrank (ResidueField S) (ResidueField S ⊗[S] Ω[S⁄R]) +
      Fintype.card σ ≤ Fintype.card ι) : FormallySmooth R S := by
  classical
  have : Module.Free P.Ring Ω[P.Ring⁄R] := .of_basis b
  have : Module.Finite P.Ring Ω[P.Ring⁄R] := .of_basis b
  let v : σ → P.Cotangent := fun i ↦ .mk ⟨s i, hs.le (Ideal.subset_span ⟨i, rfl⟩)⟩
  have hv : Submodule.span S (Set.range v) = ⊤ :=
    Cotangent.span_eq_top_of_span_eq_ker s hs
  have : Module.Finite S P.Cotangent := ⟨hv ▸ Submodule.fg_span (Set.finite_range v)⟩
  let f := P.cotangentComplex.baseChange (ResidueField S)
  let g := P.toKaehler.baseChange (ResidueField S)
  have hfg : Function.Exact f g :=
    lTensor_exact (ResidueField S) P.exact_cotangentComplex_toKaehler P.toKaehler_surjective
  have hg : Function.Surjective g :=
    LinearMap.lTensor_surjective (ResidueField S) P.toKaehler_surjective
  have hsource : finrank (ResidueField S) (ResidueField S ⊗[S] P.Cotangent) ≤ Fintype.card σ := by
    exact finrank_le_of_span_eq_top (TauCeti.span_one_tmul_eq_top hv)
  have hmiddle : finrank (ResidueField S) (ResidueField S ⊗[S] P.CotangentSpace) =
      Fintype.card ι := by
    exact finrank_eq_card_basis
      ((Algebra.TensorProduct.basis (ResidueField S) b).map
        (AlgebraTensorModule.cancelBaseChange P.Ring S
          (ResidueField S) (ResidueField S) Ω[P.Ring⁄R]).symm)
  have hrank := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hg, finrank_top,
    hfg.linearMap_ker_eq, hmiddle] at hrank
  have hnull := f.finrank_range_add_finrank_ker
  have hker : LinearMap.ker f = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact (FormallySmooth.iff_injective_lTensor_residueField P
    (hs ▸ Submodule.fg_span (Set.finite_range s))).mpr (by
      simpa only [LinearMap.baseChange_eq_lTensor] using
        (LinearMap.ker_eq_bot.mp hker :
          Function.Injective (P.cotangentComplex.baseChange (ResidueField S))))

end Algebra.Extension

namespace Algebra.Presentation

open KaehlerDifferential TauCeti

variable {R S ι σ : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Finite ι] [Finite σ]

/-- A finite presentation with at least `n` more variables than relations is smooth at every
prime outside the `n`-th Fitting locus of its differentials. This is the Jacobian criterion
expressed without choosing a minor of the Jacobian matrix. -/
theorem isSmoothAt_of_not_fittingIdeal_le (P : Presentation R S ι σ) {n : ℕ}
    (hcard : n + Nat.card σ ≤ Nat.card ι) (q : Ideal S) [q.IsPrime] :
    letI := P.finitePresentation_of_isFinite
    ¬ fittingIdeal S Ω[S⁄R] n ≤ q → IsSmoothAt R q := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite σ
  have := P.finitePresentation_of_isFinite
  intro h
  -- Localize the polynomial presentation at the prime above `q`.
  let q' := q.comap (algebraMap P.Ring S)
  let Q := Localization.AtPrime q'
  let A := Localization.AtPrime q
  have : FormallyEtale P.Ring Q := .of_isLocalization q'.primeCompl
  have : FormallySmooth R Q := .comp R P.Ring Q
  let π : Q →ₐ[R] A := Localization.localAlgHom q' q (IsScalarTower.toAlgHom R P.Ring S) rfl
  have hπ : Function.Surjective π := P.localAlgHom_surjective q
  let E := Extension.ofSurjective π hπ
  -- The extension retains the ambient ring `Q`; only its surjection is bundled.
  have : FormallySmooth R E.Ring := (inferInstance : FormallySmooth R Q)
  let b : Basis ι Q Ω[Q⁄R] :=
    (isBaseChange_of_formallyEtale R P.Ring Q).basis (mvPolynomialBasis R ι)
  have hker : Ideal.span (Set.range (algebraMap P.Ring Q ∘ P.relation)) = E.ker :=
    (P.ker_localAlgHom q).symm
  -- Localization carries the Fitting ideal to the Fitting ideal of the local differentials.
  have hlocal : finrank (ResidueField A) (ResidueField A ⊗[A] Ω[A⁄R]) ≤ n := by
    apply Nat.le_of_not_gt
    intro hlt
    apply h
    have hzero := (fittingIdeal_map_eq_bot_iff_lt_finrank (R := A) (M := Ω[A⁄R])
      (ResidueField A) n).mpr hlt
    rw [(isBaseChange_of_formallyEtale R S A).fittingIdeal_eq_map n,
      Ideal.map_map, Ideal.map_eq_bot_iff_le_ker, ← RingHom.comap_ker,
      ResidueField.algebraMap_eq, ker_residue] at hzero
    exact hzero.trans (Localization.AtPrime.under_maximalIdeal (I := q)).le
  apply E.formallySmooth_of_finrank_kaehlerDifferential_add_le b
    (algebraMap P.Ring Q ∘ P.relation) hker
  simpa only [Nat.card_eq_fintype_card] using (Nat.add_le_add_right hlocal _).trans hcard

end Algebra.Presentation

section Rank

universe u

/-- If `S` is locally standard smooth of relative dimension `n` over `R`, then `Ω[S⁄R]` has rank
`n` at every prime. -/
theorem RingHom.Locally.rankAtStalk_kaehlerDifferential_of_isStandardSmoothOfRelativeDimension
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) (algebraMap R S))
    (p : PrimeSpectrum S) : Module.rankAtStalk (R := S) Ω[S⁄R] p = n := by
  have : Algebra.Smooth R S :=
    RingHom.smooth_algebraMap.1 h.smooth_of_isStandardSmoothOfRelativeDimension
  obtain ⟨t, htp, _⟩ := h.exists_isStandardSmoothOfRelativeDimension_away p.asIdeal
  let Sₜ := Localization.Away t
  have : Algebra.IsStandardSmooth R Sₜ :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap S Sₜ)) := by
    rw [PrimeSpectrum.localization_away_comap_range Sₜ t]
    exact htp
  have : Nontrivial Sₜ := PrimeSpectrum.nontrivial q
  rw [← Module.rankAtStalk_isBaseChange (IsLocalizedModule.isBaseChange (.powers t) Sₜ
      (KaehlerDifferential.map R R S Sₜ)) q, Module.rankAtStalk_eq_finrank_of_free]
  exact Module.finrank_eq_of_rank_eq
    (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := R) (S := Sₜ) n)

/-- The zero algebra is standard smooth of every relative dimension. -/
theorem Algebra.IsStandardSmoothOfRelativeDimension.of_subsingleton (n : ℕ) (R S : Type*)
    [CommRing R] [CommRing S] [Algebra R S] [Subsingleton S] :
    Algebra.IsStandardSmoothOfRelativeDimension n R S := by
  let f : MvPolynomial (Fin n) R →ₐ[R] S := MvPolynomial.aeval 0
  algebraize [f.toRingHom]
  have : IsScalarTower R (MvPolynomial (Fin n) R) S := .of_algebraMap_eq' f.comp_algebraMap.symm
  simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans (n := n) (m := 0) R
    (MvPolynomial (Fin n) R) S

/-- **The relative dimension of a smooth algebra is the rank of its differentials.** An algebra `S`
over `R` is locally standard smooth of relative dimension `n` if and only if it is smooth and
`Ω[S⁄R]` has rank `n` at every prime of `S`. -/
theorem RingHom.locally_isStandardSmoothOfRelativeDimension_algebraMap_iff
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ} :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) (algebraMap R S) ↔
      Algebra.Smooth R S ∧ ∀ p : PrimeSpectrum S, Module.rankAtStalk (R := S) Ω[S⁄R] p = n := by
  refine ⟨fun h ↦ ⟨RingHom.smooth_algebraMap.1 h.smooth_of_isStandardSmoothOfRelativeDimension,
    h.rankAtStalk_kaehlerDifferential_of_isStandardSmoothOfRelativeDimension⟩, fun ⟨_, h⟩ ↦ ?_⟩
  obtain ⟨s, hs, hst⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth R S
  refine ⟨s, hs, fun t ht ↦ ?_⟩
  have := hst t ht
  rw [← IsScalarTower.algebraMap_eq]
  beta_reduce
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  cases subsingleton_or_nontrivial (Localization.Away t)
  · exact .of_subsingleton n R _
  -- The relative dimension of `S[1/t]` is the rank of its free module of differentials, which is
  -- the rank of `Ω[S⁄R]` at the image of any prime of `S[1/t]`.
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (Localization.Away t)) := inferInstance
  rw [Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth,
    ← Module.finrank_eq_rank, ← h (q.comap (algebraMap S (Localization.Away t))),
    ← Module.rankAtStalk_isBaseChange (IsLocalizedModule.isBaseChange (.powers t)
      (Localization.Away t) (KaehlerDifferential.map R R S (Localization.Away t))) q,
    Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id]

end Rank
