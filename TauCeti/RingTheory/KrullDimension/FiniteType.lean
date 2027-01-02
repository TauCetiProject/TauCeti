/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Localization.InvSubmonoid
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import TauCeti.RingTheory.KrullDimension.Integral
public import TauCeti.RingTheory.KrullDimension.Quotient
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.KrullDimension.Regular
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.KrullDimension.Basic

/-!
# Krull dimension of finitely generated algebras over a field

Let `A` be a nontrivial finitely generated algebra over a field `k`. Noether normalization gives an
injective finite map `k[X₁, …, Xₛ] → A`, so `A` has Krull dimension `s`. Extending scalars along
any Noetherian `k`-algebra `K` keeps the map `K[X₁, …, Xₛ] → K ⊗[k] A` injective (every
`k`-module is flat) and finite, so `K ⊗[k] A` has the dimension of `K[X₁, …, Xₛ]`, namely
`dim K + s`. The tensor-product theorem handles the subsingleton case separately.

In particular the Krull dimension of a finitely generated algebra over a field does not change
under extension of the base field. This is the affine form of the invariance of the dimension of
a scheme locally of finite type over a field under field extension, which is what makes
fibrewise dimension bounds on morphisms stable under base change.

For a domain `A`, the same Noether normalization identifies `s` with the transcendence degree of
`A` over `k`: the variables form a transcendence basis because `A` is integral over them. The
transcendence degree only sees the fraction field, so an algebraic extension of finitely generated
domains, such as a localization `A[1/f]` with `f ≠ 0`, does not change the Krull dimension.

For an arbitrary finitely generated algebra `A`, the Krull dimension is the largest number of
elements of `A` algebraically independent over `k`. Such a family stays algebraically independent
modulo a prime `Q` meeting the polynomial subalgebra it generates in `0`, and `dim (A ⧸ Q)` is a
transcendence degree. Conversely, a chain of primes of length `n` starts at a prime `Q` with
`n ≤ dim (A ⧸ Q)`, and a transcendence basis of the domain `A ⧸ Q` can be chosen among the images
of any generators of `A`. This direction needs no finite generation, because the Krull dimension of
any algebra over `k` is at most its transcendence degree: one element from each step of a chain of
primes of length `n` gives `n` algebraically independent elements, since the chain contracts to a
strict chain in the finitely generated subalgebra they generate.

Every maximal ideal of the polynomial ring `k[X₁, …, Xₛ]` has height `s`, by induction on `s`: a
maximal ideal of `R[X]`, for `R` a Jacobson ring, contracts to a maximal ideal of `R`, and its
height is one more than the height of that contraction.

Geometrically, a nonempty open part of an irreducible closed subset of `Spec A` has the dimension
of the whole closed subset; this is what makes pure-dimensionality of schemes locally of finite
type over a field a local property.

The dimension formula `ht p + dim (A ⧸ p) = dim A` holds for every prime `p` of a finitely
generated algebra `A` with irreducible spectrum over `k`. The inequality `≤` holds in every ring.
For a domain `A`, the reverse inequality follows by induction on `dim A`. A nonzero prime `p`
contains a prime `P` of height one, minimal over a nonzero principal ideal. Over a Noether
normalization `k[X₁, …, Xₛ] ⊆ A` the prime `P` contracts to a height-one prime of the factorial
ring `k[X₁, …, Xₛ]`, which is principal, so `dim (A ⧸ P) = dim A - 1`; and the image of `p` in
`A ⧸ P` has height at most `ht p - 1`. The general case follows by quotienting by the
nilradical, which preserves dimension and prime heights. More generally, if `Spec A` is pure of
dimension `d`, then `ht p + dim (A ⧸ p) = d`, because `ht p` is the height of the image of `p` in
`A ⧸ Q` for some minimal prime `Q ≤ p`. The dimension of `A ⧸ p` is the
transcendence degree of the residue field `κ(p)`. For a maximal ideal `m` the quotient `A ⧸ m` is
a field, so `ht m = dim A`: geometrically, all closed points of an irreducible variety have local
dimension the dimension of the variety.

Consequently the local Krull dimension of `Spec A` at `p`, for any finitely generated `A`, is
`ht p + dim (A ⧸ p) = dim A_p + trdeg_k κ(p)`. Small open neighbourhoods of `p` meet only the
irreducible components `V(q)` through `p`, and each of these satisfies the dimension formula in
`A ⧸ q`; the height of `p` is attained on one of them.

## Main results

* `TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial`: an injective integral map
  `k[X₁, …, Xₛ] → A` forces `dim A = s`, the number of variables.
* `RingHom.injective_of_surjective_of_natCard_le_ringKrullDim_mvPolynomial`: a surjection
  `k[X₁, …, Xₛ] → A` with `s ≤ dim A` is injective.
* `TauCeti.finiteRingKrullDim_of_finiteType` and `TauCeti.ringKrullDim_lt_top_of_finiteType`: a
  nontrivial finitely generated algebra over a field has finite Krull dimension, and every finitely
  generated algebra over a field has Krull dimension strictly below `⊤`.
* `TauCeti.ringKrullDim_tensorProduct_of_isNoetherianRing_of_finiteType`:
  `dim (K ⊗[k] A) = dim K + dim A` for a Noetherian `k`-algebra `K`.
* `TauCeti.ringKrullDim_tensorProduct_field_of_finiteType`: `dim (K ⊗[k] A) = dim A` for a field
  extension `K / k`.
* `TauCeti.ringKrullDim_eq_toNat_trdeg`: a finitely generated domain over `k` has Krull dimension
  its transcendence degree over `k`.
* `TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing`: a finitely generated domain over `k` has
  Krull dimension the transcendence degree of its fraction field.
* `TauCeti.ringKrullDim_le_toENat_trdeg`: every algebra over `k`, finitely generated or not, has
  Krull dimension at most its transcendence degree over `k`.
* `AlgebraicIndependent.natCard_le_ringKrullDim` and
  `TauCeti.exists_algebraicIndependent_of_le_ringKrullDim`: a finitely generated algebra over `k`
  has Krull dimension at least `n` if and only if it contains `n` elements algebraically
  independent over `k`. The second direction holds for every algebra over `k`, and the elements
  can be taken among any given generators.
* `TauCeti.ringKrullDim_eq_of_isAlgebraic`: an algebraic extension of finitely generated domains
  over `k` preserves the Krull dimension; `TauCeti.ringKrullDim_localization_away` is the case of
  `A[1/f]` with `f ≠ 0`.
* `MvPolynomial.height_eq_natCard_of_isMaximal`: every maximal ideal of `k[Xᵢ | i ∈ ι]`, for `ι`
  finite, has height the number of variables.
* `MvPolynomial.ringKrullDim_quotient_lt_natCard_of_ne_bot`: the quotient of `k[Xᵢ | i ∈ σ]`, for
  `σ` finite, by a nonzero ideal has dimension less than the number of variables.
* `MvPolynomial.ringKrullDim_quotient_span_X_none_pow_sub_C`: the quotient of `k[Xᵢ | i ∈ σ][Y]`
  by `Y^N - a^N` has dimension `|σ|`, or `|σ| + 1` if `N = 0`.
* `Ideal.height_eq_height_under_of_isIntegral_of_finiteType`: an integral faithful extension of
  domains preserves ideal heights when the base is a finitely generated algebra over a field.
* `TauCeti.topologicalKrullDim_inter_eq_of_finiteType`: in `Spec A`, a nonempty open part of an
  irreducible closed subset has the dimension of that subset.
* `Ideal.height_add_ringKrullDim_quotient_of_finiteType`: the dimension formula
  `ht p + dim (A ⧸ p) = dim A` for a finitely generated algebra `A` with irreducible spectrum.
* `TauCeti.height_eq_ringKrullDim_of_isMaximal`: every maximal ideal of a finitely generated
  algebra `A` with irreducible spectrum over `k` has height `dim A`.
* `Ideal.ringKrullDim_quotient_eq_toNat_trdeg_residueField`: `dim (A ⧸ p) = trdeg_k κ(p)`.
* `Ideal.height_map_quotientMk_add_ringKrullDim_quotient_of_finiteType`:
  `ht (p ⧸ q) + dim (A ⧸ p) = dim (A ⧸ q)` for primes `q ≤ p`.
* `TauCeti.IsPureDimensional.height_add_ringKrullDim_quotient` and
  `TauCeti.IsPureDimensional.height_add_toNat_trdeg_residueField`: if `Spec A` is pure of dimension
  `d`, then `ht p + dim (A ⧸ p) = ht p + trdeg_k κ(p) = d` for every prime `p`.
* `TauCeti.ringKrullDim_eq_iSup_toENat_trdeg_residueField`: `dim A` is the supremum of the
  transcendence degrees `trdeg_k κ(p)`.
* `PrimeSpectrum.topologicalKrullDimAt_eq_height_add_ringKrullDim_quotient`,
  `PrimeSpectrum.topologicalKrullDimAt_eq_ringKrullDim_localization_add_toNat_trdeg_residueField`:
  the local Krull dimension of `Spec A` at `p` is `ht p + dim (A ⧸ p) = dim A_p + trdeg_k κ(p)`.

## References

* [Stacks Project, Tag 00OW](https://stacks.math.columbia.edu/tag/00OW) (Noether normalization)
* [Stacks Project, Tag 00P0](https://stacks.math.columbia.edu/tag/00P0) (dimension and
  transcendence degree)
* R. Hartshorne, *Algebraic Geometry* (1977), Chapter I, Theorem 1.8A (heights of
  primes in finitely generated domains over a field, and the dimension formula)
* [Stacks Project, Tag 00P1](https://stacks.math.columbia.edu/tag/00P1) (local dimension of
  `Spec A` for `A` of finite type over a field: `dim_x X = dim A_p + trdeg_k κ(p)`)
* The height theorem for integral extensions generalises, from finite to integral extensions,
  `Pcf.height_under_eq_of_finite_of_finiteType` in `lean/Pcf/Bounding/Divisors.lean`, ported from
  T. Dupuy, T. Tucker and Z. Wang,
  [pcfawd-formalization](https://github.com/tdupu/pcfawd-formalization), commit
  `9a20b3f351446d64e6015d704198bc71c7002008` (Apache-2.0).
-/

public section

namespace TauCeti

open scoped TensorProduct
open Topology PrimeSpectrum

variable {k : Type*} [Field k]

/-- If a ring `A` is integral over a polynomial ring `k[Xᵢ | i ∈ ι]` in finitely many variables
embedded in it, then `A` has Krull dimension the number of variables. -/
theorem ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial {ι A : Type*} [Finite ι]
    [CommRing A] (g : MvPolynomial ι k →+* A) (hinj : Function.Injective g)
    (hint : g.IsIntegral) : ringKrullDim A = Nat.card ι := by
  algebraize [g]
  have : FaithfulSMul (MvPolynomial ι k) A := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  rw [ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := MvPolynomial ι k),
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add]

/-- A surjection from a polynomial ring `k[Xᵢ | i ∈ ι]` in finitely many variables onto a ring
whose Krull dimension is at least the number of variables is injective. -/
theorem _root_.RingHom.injective_of_surjective_of_natCard_le_ringKrullDim_mvPolynomial
    {ι A : Type*} [Finite ι] [CommRing A] (g : MvPolynomial ι k →+* A)
    (hsurj : Function.Surjective g) (hdim : Nat.card ι ≤ ringKrullDim A) :
    Function.Injective g := by
  refine (injective_iff_map_eq_zero g).2 fun r hr ↦ by_contra fun hr0 ↦ ?_
  -- A nonzero element of the kernel is a nonzerodivisor, so it lowers the dimension.
  have h := (add_le_add_left hdim 1).trans
    (ringKrullDim_succ_le_of_surjective g hsurj (mem_nonZeroDivisors_of_ne_zero hr0) hr)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add] at h
  exact absurd h (by norm_cast; omega)

variable (k) in
/-- A nontrivial finitely generated algebra over a field has finite Krull dimension. -/
theorem finiteRingKrullDim_of_finiteType (A : Type*) [CommRing A] [Nontrivial A] [Algebra k A]
    [Algebra.FiniteType k A] : FiniteRingKrullDim A := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  exact .of_ringKrullDim_eq_natCast
    (ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial g.toRingHom hinj hint)

variable (k) in
/-- Every finitely generated algebra over a field has Krull dimension strictly below `⊤` (including
the zero ring, whose Krull dimension is `⊥`). -/
theorem ringKrullDim_lt_top_of_finiteType (A : Type*) [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] : ringKrullDim A < ⊤ := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [ringKrullDim_eq_bot_of_subsingleton]
    exact WithBot.bot_lt_coe _
  · have := finiteRingKrullDim_of_finiteType k A
    exact ringKrullDim_lt_top

variable (k) in
/-- An integral faithful extension of domains preserves ideal heights when the base is a finitely
generated algebra over a field. -/
theorem _root_.Ideal.height_eq_height_under_of_isIntegral_of_finiteType {R S : Type*}
    [CommRing R] [CommRing S] [IsDomain S] [Algebra k R]
    [Algebra.FiniteType k R] [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S]
    (prime : Ideal S) : prime.height = (prime.under R).height := by
  have : IsDomain R := (FaithfulSMul.algebraMap_injective R S).isDomain (algebraMap R S)
  obtain ⟨numVars, embedding, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k R
  let polynomial := MvPolynomial (Fin numVars) k
  let : Algebra polynomial R := embedding.toRingHom.toAlgebra
  have : Algebra.IsIntegral polynomial R := ⟨hint⟩
  have : FaithfulSMul polynomial R :=
    (faithfulSMul_iff_algebraMap_injective polynomial R).mpr hinj
  let : Algebra polynomial S := ((algebraMap R S).comp (algebraMap polynomial R)).toAlgebra
  have : IsScalarTower polynomial R S := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsIntegral polynomial S := Algebra.IsIntegral.trans R
  have : FaithfulSMul polynomial S :=
    (faithfulSMul_iff_algebraMap_injective polynomial S).mpr
      ((FaithfulSMul.algebraMap_injective R S).comp hinj)
  -- `polynomial` is integrally closed, so the integral extensions `R` and `S` of it, both
  -- domains, have going down over it.
  calc
    prime.height = (prime.under polynomial).height :=
      Ideal.height_eq_height_under_of_isIntegral_of_hasGoingDown prime
    _ = ((prime.under R).under polynomial).height := by rw [Ideal.under_under]
    _ = (prime.under R).height :=
      (Ideal.height_eq_height_under_of_isIntegral_of_hasGoingDown (prime.under R)).symm

/-- The Krull dimension of `K ⊗[k] A`, for a Noetherian `k`-algebra `K` and a finitely generated
`k`-algebra `A`, is the sum of the Krull dimensions of `K` and `A`. -/
@[simp]
theorem ringKrullDim_tensorProduct_of_isNoetherianRing_of_finiteType (K A : Type*) [CommRing K]
    [IsNoetherianRing K] [Algebra k K] [CommRing A] [Algebra k A] [Algebra.FiniteType k A] :
    ringKrullDim (K ⊗[k] A) = ringKrullDim K + ringKrullDim A := by
  cases subsingleton_or_nontrivial A with
  | inl hA => simp [ringKrullDim_eq_bot_of_subsingleton]
  | inr hA =>
    -- Noether normalization `k[X₁, …, Xₛ] → A`, base-changed to `K[X₁, …, Xₛ] → K ⊗[k] A`,
    -- stays finite, and stays injective because `K` is flat over the field `k`.
    obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
    let φ := Algebra.TensorProduct.map (AlgHom.id k K) g
    have hφinj : Function.Injective φ :=
      Module.Flat.lTensor_preserves_injective_linearMap (M := K) g.toLinearMap hinj
    have hφfin : φ.toRingHom.Finite := RingHom.Finite.tensorProductMap (AlgHom.Finite.id k K) hfin
    algebraize [φ.toRingHom]
    have : FaithfulSMul (K ⊗[k] MvPolynomial (Fin s) k) (K ⊗[k] A) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 hφinj
    rw [ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := K ⊗[k] MvPolynomial (Fin s) k),
      ringKrullDim_eq_of_ringEquiv (MvPolynomial.algebraTensorAlgEquiv k K).toRingEquiv,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial g.toRingHom hinj hfin.to_isIntegral]

/-- The Krull dimension of a finitely generated algebra over a field is unchanged by extending
the base field. -/
theorem ringKrullDim_tensorProduct_field_of_finiteType (K A : Type*) [Field K] [Algebra k K]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] :
    ringKrullDim (K ⊗[k] A) = ringKrullDim A := by
  rw [ringKrullDim_tensorProduct_of_isNoetherianRing_of_finiteType, ringKrullDim_eq_zero_of_field,
    zero_add]

/-- Let `B` be an `A`-algebra and `p` a prime ideal of `A`, such that the fibre of `B` over `p` is
finitely generated over the residue field of `p`. This fibre has the same Krull dimension after each
extension `K` of the residue field. -/
theorem _root_.Ideal.ringKrullDim_tensorProduct_eq_ringKrullDim_fiber {A : Type*} [CommRing A]
    (p : Ideal A) [p.IsPrime] (K B : Type*) [Field K] [Algebra p.ResidueField K] [Algebra A K]
    [IsScalarTower A p.ResidueField K] [CommRing B] [Algebra A B]
    [Algebra.FiniteType p.ResidueField (p.Fiber B)] :
    ringKrullDim (K ⊗[A] B) = ringKrullDim (p.Fiber B) := by
  rw [← ringKrullDim_tensorProduct_field_of_finiteType (k := p.ResidueField) K (p.Fiber B)]
  exact ringKrullDim_eq_of_ringEquiv
    (Algebra.TensorProduct.cancelBaseChange A p.ResidueField K K B).symm.toRingEquiv

variable (k) in
/-- A finitely generated domain over a field `k` has Krull dimension its transcendence degree over
`k`. The transcendence degree is finite by `trdeg_lt_aleph0_of_finiteType`. -/
theorem ringKrullDim_eq_toNat_trdeg (A : Type*) [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] : ringKrullDim A = (Algebra.trdeg k A).toNat := by
  -- Noether normalization `k[X₁, …, Xₛ] → A` gives `dim A = s`, and the variables form a
  -- transcendence basis of `A` since `A` is integral, hence algebraic, over them.
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  rw [ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial g.toRingHom hinj hint]
  algebraize [g.toRingHom]
  have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have h := lift_trdeg_add_eq k (MvPolynomial (Fin s) k) A
  rw [MvPolynomial.trdeg_of_isDomain, trdeg_eq_zero (R := MvPolynomial (Fin s) k) (A := A)] at h
  rw [← Cardinal.toNat_lift, ← h]
  simp

variable (k) in
/-- A finitely generated domain `A` over a field `k` has Krull dimension the transcendence degree
over `k` of its fraction field `K`. -/
theorem ringKrullDim_eq_toNat_trdeg_of_isFractionRing (A K : Type*) [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [Field K] [Algebra A K] [Algebra k K] [IsScalarTower k A K]
    [IsFractionRing A K] : ringKrullDim A = (Algebra.trdeg k K).toNat := by
  have : IsDomain A := (IsFractionRing.injective A K).isDomain (algebraMap A K)
  have := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  have h := lift_trdeg_add_eq k A K
  rw [trdeg_eq_zero (R := A) (A := K), Cardinal.lift_zero, add_zero] at h
  rw [ringKrullDim_eq_toNat_trdeg k A, ← Cardinal.toNat_lift, h, Cardinal.toNat_lift]

variable (k) in
/-- The Krull dimension of any algebra `A` over a field `k`, finitely generated or not, is at most
the transcendence degree of `A` over `k`. -/
theorem ringKrullDim_le_toENat_trdeg (A : Type*) [CommRing A] [Algebra k A] :
    ringKrullDim A ≤ (Algebra.trdeg k A).toENat := by
  refine iSup_le fun l ↦ ?_
  -- The contracted chain has length equal to the number of generators, so the surjection
  -- from the polynomial ring is injective and the generators are algebraically independent.
  obtain ⟨x, hx⟩ := l.exists_strictMono_comap_adjoin k
  have hdim := Order.LTSeries.length_le_krullDim (LTSeries.mk _ _ hx)
  have hinj := RingHom.injective_of_surjective_of_natCard_le_ringKrullDim_mvPolynomial
    (MvPolynomial.aeval (R := k) x).rangeRestrict.toRingHom (AlgHom.rangeRestrict_surjective _)
    (by rw [Nat.card_fin, ← Algebra.adjoin_range_eq_range_aeval]; exact hdim)
  have hind : AlgebraicIndependent k x :=
    algebraicIndependent_iff_injective_aeval.mpr (Subtype.val_injective.comp hinj)
  have := hind.lift_cardinalMk_le_trdeg
  simp only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] at this
  exact WithBot.coe_le_coe.mpr (Cardinal.natCast_le_toENat.mpr this)

/-- Any algebra over a field of transcendence degree at most `n`, finitely generated or not, has
Krull dimension at most `n`. -/
theorem krullDimLE_of_trdeg_le {n : ℕ} {B : Type*} [CommRing B] [Algebra k B]
    (hB : Algebra.trdeg k B ≤ n) : Ring.KrullDimLE n B :=
  Ring.krullDimLE_iff.mpr
    ((ringKrullDim_le_toENat_trdeg k B).trans
      (WithBot.coe_le_coe.2 (Cardinal.toENat_le_natCast.2 hB)))

/-- A finitely generated algebra over a field which contains a family of elements algebraically
independent over the field has Krull dimension at least the number of members of the family. -/
theorem _root_.AlgebraicIndependent.natCard_le_ringKrullDim {ι A : Type*} [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] {x : ι → A} (hx : AlgebraicIndependent k x) :
    (Nat.card ι : WithBot ℕ∞) ≤ ringKrullDim A := by
  -- Some prime `Q` of `A` meets `k[x]` in `0`, so the images of `x` in the domain `A ⧸ Q` stay
  -- algebraically independent, and `dim (A ⧸ Q)` is the transcendence degree of `A ⧸ Q`.
  obtain ⟨Q, _, hQ⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective
    (f := (MvPolynomial.aeval x).toRingHom) hx ⊥
    (by rw [IsDomain.minimalPrimes_eq_singleton_bot]; exact Set.mem_singleton _)
  have hxQ : AlgebraicIndependent k fun i ↦ Ideal.Quotient.mkₐ k Q (x i) := by
    refine algebraicIndependent_iff.mpr fun p hp ↦ ?_
    rw [← MvPolynomial.comp_aeval_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem] at hp
    rwa [← RingHom.coe_coe, ← AlgHom.toRingHom_eq_coe, ← Ideal.mem_comap, hQ, Ideal.mem_bot] at hp
  have hle : Nat.card ι ≤ (Algebra.trdeg k (A ⧸ Q)).toNat := by
    have := Cardinal.toNat_le_toNat hxQ.lift_cardinalMk_le_trdeg
      (Cardinal.lift_lt_aleph0.mpr trdeg_lt_aleph0_of_finiteType)
    rwa [Cardinal.toNat_lift, Cardinal.toNat_lift] at this
  calc (Nat.card ι : WithBot ℕ∞) ≤ ((Algebra.trdeg k (A ⧸ Q)).toNat : WithBot ℕ∞) := by
        exact_mod_cast hle
    _ = ringKrullDim (A ⧸ Q) := (ringKrullDim_eq_toNat_trdeg k (A ⧸ Q)).symm
    _ ≤ ringKrullDim A := ringKrullDim_quotient_le Q

variable (k) in
/-- If an algebra `A` over a field `k` is generated by a set `s` and has Krull dimension at least
`n`, then some `n` members of `s` are algebraically independent over `k`. -/
theorem exists_algebraicIndependent_of_le_ringKrullDim {A : Type*} [CommRing A] [Algebra k A]
    {s : Set A} (hs : Algebra.adjoin k s = ⊤) {n : ℕ} (hn : (n : WithBot ℕ∞) ≤ ringKrullDim A) :
    ∃ x : Fin n → A, (∀ i, x i ∈ s) ∧ AlgebraicIndependent k x := by
  -- A chain of primes of length `n` starts at a prime `Q` with `n ≤ dim (A ⧸ Q)`, at most the
  -- transcendence degree of the domain `A ⧸ Q`; a transcendence basis of `A ⧸ Q` can be chosen
  -- among the images of `s`, and lifting `n` of its members gives `x`.
  obtain ⟨l, hl⟩ := Order.le_krullDim_iff.mp hn
  let Q := l.head.asIdeal
  have hQ : (n : Cardinal) ≤ Algebra.trdeg k (A ⧸ Q) := by
    refine Cardinal.natCast_le_toENat.mp (WithBot.coe_le_coe.mp
      (le_trans ?_ (ringKrullDim_le_toENat_trdeg k (A ⧸ Q))))
    rw [← PrimeSpectrum.coheight_eq_ringKrullDim_quotient, ← hl]
    exact_mod_cast Order.length_le_coheight_head
  have hs' : Algebra.adjoin k (Ideal.Quotient.mkₐ k Q '' s) = ⊤ := by
    rw [Algebra.adjoin_image_eq_range _ hs, AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective k Q
  -- Every `a` is the image of `⟨a, _⟩` under the inclusion `algebraMap` of `⊤ = adjoin k s'`.
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Ideal.Quotient.mkₐ k Q '' s)) (A ⧸ Q) :=
    ⟨fun a ↦ isAlgebraic_algebraMap (⟨a, hs' ▸ Algebra.mem_top⟩ :
      Algebra.adjoin k (Ideal.Quotient.mkₐ k Q '' s))⟩
  obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := k) (Ideal.Quotient.mkₐ k Q '' s)
  obtain ⟨e⟩ : Nonempty (Fin n ↪ t) := by
    refine Cardinal.lift_mk_le'.mp ?_
    rwa [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero, ht.cardinalMk_eq_trdeg]
  choose x hxs hx using fun i ↦ hts (e i).property
  refine ⟨x, hxs, AlgebraicIndependent.of_comp (Ideal.Quotient.mkₐ k Q) ?_⟩
  rw [show Ideal.Quotient.mkₐ k Q ∘ x = Subtype.val ∘ e from funext hx]
  exact ht.1.comp _ e.injective

variable (k) in
/-- An algebraic extension `B / A` of finitely generated domains over a field `k` does not change
the Krull dimension: both have the transcendence degree of `B` over `k`. -/
theorem ringKrullDim_eq_of_isAlgebraic (A B : Type*) [CommRing A] [CommRing B] [IsDomain B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [FaithfulSMul A B]
    [Algebra.IsAlgebraic A B] [Algebra.FiniteType k A] [Algebra.FiniteType k B] :
    ringKrullDim A = ringKrullDim B := by
  have : IsDomain A := (FaithfulSMul.algebraMap_injective A B).isDomain (algebraMap A B)
  have h := lift_trdeg_add_eq k A B
  rw [trdeg_eq_zero (R := A) (A := B), Cardinal.lift_zero, add_zero] at h
  rw [ringKrullDim_eq_toNat_trdeg k, ringKrullDim_eq_toNat_trdeg k, ← Cardinal.toNat_lift, h,
    Cardinal.toNat_lift]

variable (k) in
/-- Inverting a nonzero element of a finitely generated domain over a field does not change its
Krull dimension: this holds for any localization `B` of `A` away from `f`. -/
theorem ringKrullDim_localization_away {A : Type*} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] {f : A} (hf : f ≠ 0) (B : Type*) [CommRing B] [Algebra A B]
    [IsLocalization.Away f B] : ringKrullDim B = ringKrullDim A := by
  rw [ringKrullDim_eq_of_ringEquiv
    (IsLocalization.algEquiv (Submonoid.powers f) B (Localization.Away f)).toRingEquiv]
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hf
  have : FaithfulSMul A (Localization.Away f) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (IsLocalization.injective _ hle)
  have : IsDomain (Localization.Away f) := IsLocalization.isDomain_localization hle
  have := IsLocalization.isAlgebraic (Localization.Away f) (Submonoid.powers f)
  exact (ringKrullDim_eq_of_isAlgebraic k A _).symm

/-- Every maximal ideal of the polynomial ring `k[Xᵢ | i ∈ ι]` over a field `k` in finitely many
variables has height the number of variables. -/
@[simp]
theorem _root_.MvPolynomial.height_eq_natCard_of_isMaximal {ι : Type*} [Finite ι]
    (M : Ideal (MvPolynomial ι k)) [M.IsMaximal] : M.height = Nat.card ι := by
  revert M
  induction ι using Finite.induction_empty_option with
  | of_equiv e H =>
    intro M _
    have := H (M.comap (MvPolynomial.renameEquiv k e).toRingEquiv)
    rwa [RingEquiv.height_comap, Nat.card_congr e] at this
  | h_empty =>
    -- The polynomial ring in no variables has dimension `0`.
    intro M hM
    simpa using Ideal.height_le_ringKrullDim_of_ne_top hM.ne_top
  | h_option IH =>
    -- A maximal ideal of `R[X]`, with `R = k[Xᵢ | i ∈ α]` Jacobson, lies over a maximal ideal
    -- of `R` and has height one more than it.
    rename_i α _
    intro M _
    let e := (MvPolynomial.optionEquivLeft k α).toRingEquiv
    let P := M.map (e : MvPolynomial (Option α) k →+* Polynomial (MvPolynomial α k))
    have : P.IsMaximal := Ideal.map_isMaximal_of_equiv e
    have : (P.under (MvPolynomial α k)).IsMaximal :=
      Polynomial.isMaximal_comap_C_of_isJacobsonRing P
    rw [← e.height_map M, Polynomial.height_eq_height_add_one (P.under (MvPolynomial α k)) P,
      IH, Finite.card_option, Nat.cast_add, Nat.cast_one]

/-- In the polynomial ring `k[Xᵢ | i ∈ σ]` over a field `k` in finitely many variables, the quotient
by a nonzero ideal has dimension less than the number of variables. -/
theorem _root_.MvPolynomial.ringKrullDim_quotient_lt_natCard_of_ne_bot {σ : Type*} [Finite σ]
    {q : Ideal (MvPolynomial σ k)} (hq : q ≠ ⊥) :
    ringKrullDim (MvPolynomial σ k ⧸ q) < Nat.card σ := by
  have h := ringKrullDim_quotient_add_one_le_of_ne_bot hq
  rwa [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, ENat.WithBot.add_one_le_natCast_iff] at h

open MvPolynomial in
/-- In `k[Xᵢ | i ∈ σ][Y]`, for `σ` finite, quotienting by `Y^N - a^N` gives dimension `|σ| + 1`
if `N = 0`, where the polynomial is zero, and `|σ|` otherwise. -/
theorem _root_.MvPolynomial.ringKrullDim_quotient_span_X_none_pow_sub_C {σ : Type*} [Finite σ]
    (N : ℕ) (a : k) :
    ringKrullDim (MvPolynomial (Option σ) k ⧸ Ideal.span {X none ^ N - C (a ^ N)}) =
      ((Nat.card σ + if N = 0 then 1 else 0 : ℕ) : WithBot ℕ∞) := by
  split_ifs with hN
  · -- For `N = 0` the polynomial `Y^0 - a^0` is zero.
    -- `simp` cannot rewrite the ideal here, as the quotient's instances depend on it.
    have h0 : (X none ^ N - C (a ^ N) : MvPolynomial (Option σ) k) = 0 := by simp [hN]
    rw [h0, Ideal.span_singleton_zero, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Finite.card_option]
  -- For `N ≥ 1` the polynomial `Y^N - a^N` is nonzero, as setting `Xᵢ = 0` gives `Y^N - a^N`
  -- in `k[Y]`, so it lowers the dimension.
  have hne : (X none ^ N - C (a ^ N) : MvPolynomial (Option σ) k) ≠ 0 := fun h ↦
    Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hN) (a ^ N) <| by
      simpa using congrArg (aeval fun i : Option σ ↦ i.elim (Polynomial.X : Polynomial k) 0) h
  have hlt := MvPolynomial.ringKrullDim_quotient_lt_natCard_of_ne_bot
    (mt Ideal.span_singleton_eq_bot.mp hne)
  rw [Finite.card_option, Nat.cast_add_one, ENat.WithBot.lt_add_one_iff] at hlt
  rw [add_zero]
  refine le_antisymm hlt ?_
  -- Setting `Y = a` kills `Y^N - a^N`, so it maps the quotient onto `k[Xᵢ | i ∈ σ]`.
  let φ : MvPolynomial (Option σ) k →ₐ[k] MvPolynomial σ k := aeval fun i ↦ i.elim (C a) X
  have hφ : Function.Surjective φ := fun f ↦
    ⟨rename some f, by simp [φ, aeval_rename, Function.comp_def, aeval_X_left_apply]⟩
  have hφI (P : MvPolynomial (Option σ) k) (hP : P ∈ Ideal.span {X none ^ N - C (a ^ N)}) :
      φ P = 0 := by
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton'.mp hP
    simp [φ]
  have hdim := ringKrullDim_le_of_surjective _
    (Ideal.Quotient.lift_surjective_of_surjective _ hφI hφ)
  rwa [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add] at hdim

variable (k) in
/-- In the spectrum of a finitely generated algebra over a field, a nonempty open part `Z ∩ U` of
an irreducible closed subset `Z` has the Krull dimension of `Z`. -/
theorem topologicalKrullDim_inter_eq_of_finiteType {A : Type*} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] {Z U : Set (PrimeSpectrum A)} (hZ : IsIrreducible Z)
    (hZc : IsClosed Z) (hU : IsOpen U) (hZU : (Z ∩ U).Nonempty) :
    topologicalKrullDim ↥(Z ∩ U) = topologicalKrullDim Z := by
  refine le_antisymm (IsEmbedding.inclusion Set.inter_subset_left).isInducing.topologicalKrullDim_le
    ?_
  -- `Z` is the zero locus of a prime `p`, so it has the dimension of `A ⧸ p`; and `Z ∩ U` contains
  -- `Z ∩ D(g)` for some `g ∉ p`, which contains a copy of `Spec (A ⧸ p)[1/g']` for the image `g'`
  -- of `g`, of the same dimension.
  set p := vanishingIdeal Z
  have := isIrreducible_iff_vanishingIdeal_isPrime.mp hZ
  have hZp : zeroLocus p = Z := by rw [zeroLocus_vanishingIdeal_eq_closure, hZc.closure_eq]
  obtain ⟨x, hxZ, hxU⟩ := hZU
  obtain ⟨_, ⟨g, rfl⟩, hxg, hgU⟩ :=
    isTopologicalBasis_basic_opens.exists_subset_of_mem_open hxU hU
  have hg : Ideal.Quotient.mk p g ≠ 0 := fun h ↦
    hxg ((hZp ▸ hxZ : x ∈ zeroLocus p) (Ideal.Quotient.eq_zero_iff_mem.mp h))
  calc topologicalKrullDim Z = ringKrullDim (A ⧸ p) := by
        rw [← Ideal.topologicalKrullDim_zeroLocus, hZp]
    _ = ringKrullDim (Localization.Away (Ideal.Quotient.mk p g)) :=
        (ringKrullDim_localization_away k hg _).symm
    _ ≤ topologicalKrullDim ↥(Z ∩ U) :=
        p.ringKrullDim_localization_away_quotient_le g (Set.inter_subset_inter hZp.le hgU)

variable (k) in
/-- In a finitely generated domain over a field, quotienting by a prime of height one lowers the
Krull dimension by exactly one. -/
private theorem ringKrullDim_quotient_add_one_of_height_eq_one {A : Type*} [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (P : Ideal A) [P.IsPrime]
    (hP : P.height = 1) : ringKrullDim (A ⧸ P) + 1 = ringKrullDim A := by
  -- Over a Noether normalization `R = k[X₁, …, Xₛ] ⊆ A`, `P` contracts to a height-one prime of
  -- the factorial ring `R`, which is principal; Krull's principal ideal theorem at a maximal ideal
  -- of `R`, of height `s`, then bounds the dimension of the quotient below.
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  set R := MvPolynomial (Fin s) k
  algebraize [g.toRingHom]
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : Module.Finite R A := hfin
  set Q := P.under R
  have hQ : Q.height = 1 :=
    Ideal.height_eq_height_under_of_isIntegral_of_finiteType (R := R) k P ▸ hP
  obtain ⟨f, hf⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hQ
  have hfQ : f ∈ Q := by
    rw [hf]
    exact Ideal.mem_span_singleton_self f
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact Q.ne_bot_of_height_eq_one hQ (by simpa using hf)
  obtain ⟨M, hM, hQM⟩ := Q.exists_le_maximal Ideal.IsPrime.ne_top'
  have hMR : M.height = ringKrullDim R := by
    rw [MvPolynomial.height_eq_natCard_of_isMaximal,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add]
    norm_cast
  -- `A ⧸ P` is integral over `R ⧸ Q = R ⧸ (f)`, and `A` is integral over `R`.
  rw [ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := R) (S := A),
    ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := R ⧸ Q) (S := A ⧸ P), hf,
    Ideal.submodule_span_eq]
  exact Module.ringKrullDim_quotient_add_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hf0) hMR (hQM hfQ)

variable (k) in
/-- In a finitely generated domain of Krull dimension `n + 1` over a field, quotienting by a prime
of height one gives Krull dimension `n`. -/
private theorem ringKrullDim_quotient_eq_of_height_eq_one {A : Type*} [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (P : Ideal A) [P.IsPrime] (hP : P.height = 1) {n : ℕ}
    (hn : ringKrullDim A = (n + 1 : ℕ)) : ringKrullDim (A ⧸ P) = n := by
  have h := ringKrullDim_quotient_add_one_of_height_eq_one k P hP
  rwa [hn, Nat.cast_succ, ENat.WithBot.add_one_cancel] at h

variable (k) in
/-- The dimension formula `ht p + dim (A ⧸ p) = dim A` for a finitely generated domain `A` over a
field. -/
private theorem height_add_ringKrullDim_quotient_of_isDomain {A : Type*} [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (p : Ideal A) [p.IsPrime] :
    p.height + ringKrullDim (A ⧸ p) = ringKrullDim A := by
  refine le_antisymm (Ideal.height_add_ringKrullDim_quotient_le p) ?_
  -- Induct on `dim A`: below a nonzero prime `p` lies a prime `P` of height one, and passing to
  -- the domain `A ⧸ P` lowers `dim A` by one and the height of `p` by at least one.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ringKrullDim A = n := ⟨_, ringKrullDim_eq_toNat_trdeg k A⟩
  induction n generalizing A with
  | zero =>
    rw [hn]
    exact add_nonneg (by simp) ringKrullDim_nonneg_of_nontrivial
  | succ n ih =>
    rcases eq_or_ne p ⊥ with rfl | hp
    · simp [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A)]
    have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
    obtain ⟨P, hPp, _, hP1⟩ := p.exists_le_isPrime_height_eq_one
      (Ideal.height_eq_zero_iff_eq_bot.not.mpr hp)
    have hdimP := ringKrullDim_quotient_eq_of_height_eq_one k P hP1 hn
    have : (p.map (Ideal.Quotient.mk P)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hPp
    have hIH := ih (p.map (Ideal.Quotient.mk P)) hdimP
    rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hPp), hdimP] at hIH
    have hht := Ideal.height_map_quotientMk_add_one_le hPp fun m hm hle ↦ by
      rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hm
      exact P.ne_bot_of_height_eq_one hP1 (le_bot_iff.mp (hm ▸ hle))
    calc ringKrullDim A = n + 1 := by rw [hn]; norm_cast
      _ ≤ (p.map (Ideal.Quotient.mk P)).height + ringKrullDim (A ⧸ p) + 1 := by gcongr
      _ = ((p.map (Ideal.Quotient.mk P)).height + 1 : ℕ∞) + ringKrullDim (A ⧸ p) := by
        push_cast
        exact add_right_comm _ _ _
      _ ≤ p.height + ringKrullDim (A ⧸ p) := by gcongr

variable (k) in
/-- **The dimension formula.** In a finitely generated algebra `A` with irreducible spectrum over a
field, every prime `p` satisfies `ht p + dim (A ⧸ p) = dim A`. -/
theorem _root_.Ideal.height_add_ringKrullDim_quotient_of_finiteType {A : Type*} [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] [IrreducibleSpace (PrimeSpectrum A)] (p : Ideal A)
    [p.IsPrime] : p.height + ringKrullDim (A ⧸ p) = ringKrullDim A := by
  -- Pass to the domain `A ⧸ I`, for `I` the nilradical, which has the same primes.
  let I : Ideal A := nilradical A
  have : I.IsPrime := PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp inferInstance
  have hIp : I ≤ p := nilradical_le_prime p
  have : (p.map (Ideal.Quotient.mk I)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hIp
  rw [← Ideal.height_map_quotientMk_nilradical p, ← ringKrullDim_quotient_nilradical A,
    ← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hIp)]
  exact height_add_ringKrullDim_quotient_of_isDomain k _

variable (k) in
/-- Every maximal ideal of a finitely generated algebra with irreducible spectrum over a field
has height the Krull dimension of the algebra. -/
theorem height_eq_ringKrullDim_of_isMaximal {A : Type*} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [IrreducibleSpace (PrimeSpectrum A)]
    (m : Ideal A) [m.IsMaximal] : (m.height : WithBot ℕ∞) = ringKrullDim A := by
  let := Ideal.Quotient.field m
  rw [← Ideal.height_add_ringKrullDim_quotient_of_finiteType k m, ringKrullDim_eq_zero_of_field,
    add_zero]

variable (k) in
/-- For a prime `p` of a finitely generated algebra `A` over a field `k`, the Krull dimension of
`A ⧸ p` is the transcendence degree over `k` of the residue field `κ(p)`, the fraction field of
`A ⧸ p`. -/
theorem _root_.Ideal.ringKrullDim_quotient_eq_toNat_trdeg_residueField {A : Type*} [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (p : Ideal A) [p.IsPrime] :
    ringKrullDim (A ⧸ p) = (Algebra.trdeg k p.ResidueField).toNat :=
  ringKrullDim_eq_toNat_trdeg_of_isFractionRing k (A ⧸ p) p.ResidueField

/-- For a prime `p` of a finitely generated algebra `A` over a field and a prime `q ≤ p`, the
dimension formula in the domain `A ⧸ q` reads `ht (p ⧸ q) + dim (A ⧸ p) = dim (A ⧸ q)`. -/
theorem _root_.Ideal.height_map_quotientMk_add_ringKrullDim_quotient_of_finiteType (k : Type*)
    [Field k] {A : Type*} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] {p q : Ideal A}
    [p.IsPrime] [q.IsPrime] (hqp : q ≤ p) :
    (p.map (Ideal.Quotient.mk q)).height + ringKrullDim (A ⧸ p) = ringKrullDim (A ⧸ q) := by
  have : (p.map (Ideal.Quotient.mk q)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hqp
  rw [← Ideal.height_add_ringKrullDim_quotient_of_finiteType k (p.map (Ideal.Quotient.mk q)),
    ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hqp)]

/-- **The dimension formula in pure dimension.** Let `A` be a finitely generated algebra over a
field whose spectrum is pure of dimension `d`, for instance a global complete intersection. Then
every prime `p` of `A` satisfies `ht p + dim (A ⧸ p) = d`. -/
theorem IsPureDimensional.height_add_ringKrullDim_quotient {A : Type*} [CommRing A] {d : ℕ}
    (hA : IsPureDimensional d (PrimeSpectrum A)) (k : Type*) [Field k] [Algebra k A]
    [Algebra.FiniteType k A] (p : Ideal A) [p.IsPrime] :
    p.height + ringKrullDim (A ⧸ p) = d := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  -- Use the formula in the domain `A ⧸ Q`, for a minimal prime `Q ≤ p` with `ht (p / Q) = ht p`.
  obtain ⟨Q, hQ, hQp, hht⟩ := p.exists_mem_minimalPrimes_height_map_quotientMk_eq
  have := hQ.1.1
  rw [← hht, Ideal.height_map_quotientMk_add_ringKrullDim_quotient_of_finiteType k hQp,
    isPureDimensional_primeSpectrum_iff.1 hA Q hQ]

/-- Let `A` be a finitely generated algebra over a field `k` whose spectrum is pure of dimension
`d`. Then every prime `p` of `A` satisfies `ht p + trdeg_k κ(p) = d`. -/
theorem IsPureDimensional.height_add_toNat_trdeg_residueField {A : Type*} [CommRing A] {d : ℕ}
    (hA : IsPureDimensional d (PrimeSpectrum A)) (k : Type*) [Field k] [Algebra k A]
    [Algebra.FiniteType k A] (p : Ideal A) [p.IsPrime] :
    p.height + (Algebra.trdeg k p.ResidueField).toNat = d := by
  have h := hA.height_add_ringKrullDim_quotient k p
  rw [Ideal.ringKrullDim_quotient_eq_toNat_trdeg_residueField k] at h
  exact_mod_cast h

variable (k) in
/-- **Dimension and residue fields.** The Krull dimension of a finitely generated algebra `A` over a
field `k` is the supremum over the primes `P` of `A` of the transcendence degrees over `k` of the
residue fields `κ(P)`. In particular it is `⊥` for the zero ring. -/
theorem ringKrullDim_eq_iSup_toENat_trdeg_residueField (A : Type*) [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] :
    ringKrullDim A =
      ⨆ P : PrimeSpectrum A, ((Algebra.trdeg k P.asIdeal.ResidueField).toENat : WithBot ℕ∞) := by
  have h (P : PrimeSpectrum A) : ringKrullDim (A ⧸ P.asIdeal) =
      ((Algebra.trdeg k P.asIdeal.ResidueField).toENat : WithBot ℕ∞) := by
    have : Algebra.EssFiniteType k P.asIdeal.ResidueField := .comp k A _
    rw [Ideal.ringKrullDim_quotient_eq_toNat_trdeg_residueField k]
    exact congrArg _ (ENat.natCast_toNat_eq_self.2
      (Cardinal.toENat_ne_top.2 (trdeg_lt_aleph0 k P.asIdeal.ResidueField)))
  simp only [← h]
  exact le_antisymm (ringKrullDim_le_of_forall_ringKrullDim_quotient_le fun P hP ↦
    le_iSup_of_le (⟨P, hP⟩ : PrimeSpectrum A) le_rfl)
      (iSup_le fun P ↦ ringKrullDim_quotient_le P.asIdeal)

variable (k) in
/-- **Local dimension of an affine scheme of finite type over a field.** For a finitely generated
algebra `A` over a field `k`, the local Krull dimension of `Spec A` at a prime `p` is
`ht p + dim (A ⧸ p)`. -/
theorem _root_.PrimeSpectrum.topologicalKrullDimAt_eq_height_add_ringKrullDim_quotient
    {A : Type*} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (p : PrimeSpectrum A) :
    topologicalKrullDimAt (PrimeSpectrum A) p =
      p.asIdeal.height + ringKrullDim (A ⧸ p.asIdeal) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  refine le_antisymm (p.topologicalKrullDimAt_le_iSup_ringKrullDim_quotient.trans
    (iSup₂_le fun q hq' ↦ iSup_le fun hqp ↦ ?_))
    ((topologicalKrullDimAt_eq_iInf p).ge.trans' (le_iInf fun U ↦ ?_))
  · -- Each component `V(q)` through `p` has dimension
    -- `ht (p ⧸ q) + dim (A ⧸ p) ≤ ht p + dim (A ⧸ p)`.
    have := hq'.1.1
    rw [← Ideal.height_map_quotientMk_add_ringKrullDim_quotient_of_finiteType k hqp]
    gcongr
    exact_mod_cast Ideal.height_map_quotientMk_le hqp
  · -- Some component `V(q)` through `p` has `ht (p ⧸ q) = ht p`, and its nonempty open part
    -- `V(q) ∩ U` has the dimension `ht p + dim (A ⧸ p)` of `V(q)`.
    obtain ⟨q, hq', hqp, hht⟩ := p.asIdeal.exists_mem_minimalPrimes_height_map_quotientMk_eq
    have := hq'.1.1
    have hV : IsIrreducible (zeroLocus (q : Set A)) :=
      (isIrreducible_zeroLocus_iff q).2 (by rwa [this.radical])
    rw [← hht, Ideal.height_map_quotientMk_add_ringKrullDim_quotient_of_finiteType k hqp,
      ← Ideal.topologicalKrullDim_zeroLocus,
      ← topologicalKrullDim_inter_eq_of_finiteType k hV (isClosed_zeroLocus _) U.property.1
        ⟨p, (mem_zeroLocus _ _).2 hqp, U.property.2⟩]
    calc _ = topologicalKrullDim ↥((Subtype.val : U.val → _) ⁻¹' zeroLocus (q : Set A)) := by
          rw [IsEmbedding.subtypeVal.topologicalKrullDim_preimage, Subtype.range_coe]
      _ ≤ _ := topologicalKrullDim_subspace_le _ _

end TauCeti

namespace PrimeSpectrum

open TauCeti Topology

variable {k : Type*} [Field k]

variable (k) in
/-- **Local dimension of an affine scheme of finite type over a field, via the stalk.** For a
finitely generated algebra `A` over a field `k`, the local Krull dimension of `Spec A` at a prime
`p` is `dim A_p + trdeg_k κ(p)`. -/
theorem topologicalKrullDimAt_eq_ringKrullDim_localization_add_toNat_trdeg_residueField
    {A : Type*} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (p : PrimeSpectrum A) :
    topologicalKrullDimAt (PrimeSpectrum A) p = ringKrullDim (Localization.AtPrime p.asIdeal) +
      (Algebra.trdeg k p.asIdeal.ResidueField).toNat := by
  rw [p.topologicalKrullDimAt_eq_height_add_ringKrullDim_quotient k,
    IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal (Localization.AtPrime p.asIdeal),
    Ideal.ringKrullDim_quotient_eq_toNat_trdeg_residueField k]

end PrimeSpectrum
