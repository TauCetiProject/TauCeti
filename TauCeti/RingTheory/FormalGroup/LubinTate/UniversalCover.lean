/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import TauCeti.RingTheory.FormalGroup.LubinTate.FormalModule
public import TauCeti.RingTheory.FormalGroup.Module.UniversalCover.Perfection
public import TauCeti.RingTheory.FormalGroup.Module.UniversalCover.Reduction
public import TauCeti.SetTheory.Cardinal.Finite
import TauCeti.Analysis.Normed.Unbundled.RingSeminorm.Topology
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic

/-!
# The universal cover of a Lubin–Tate formal module and the perfection

Let `g` be a Lubin–Tate series for a uniformizer `π` of a discrete valuation ring `O` with residue
field of cardinality `q = p ^ f`. Over every `O`-algebra in which `π = 0`, the series `[π] = g` of
the Lubin–Tate formal module reduces to `X ^ q`. If the algebra is also complete, linearly
topologised and of characteristic `p`, then the points of the universal cover are therefore the
topologically nilpotent elements of its perfection
(`TauCeti.FormalModule.universalCoverHomeomorphTopNilpotentPerfection`). Since the universal cover
is insensitive to reduction (`TauCeti.FormalModule.universalCoverReductionEquiv`), its points over a
complete `O`-algebra `S` are the topologically nilpotent elements of the perfection of a quotient
`T` of `S` in which `π = 0`, provided that `S → T` is open and the powers of its kernel tend to
zero. For a `π`-adically complete `S` and `T = S/π` these are the topologically nilpotent elements
of the tilt of `S`. The identification is one of topological spaces, under which `π` acts as the
`f`-th power of Frobenius; the addition of the universal cover is not compared with that of the
perfection.

## Main definitions

* `TauCeti.IsLubinTateSeries.universalCoverHomeomorphTopNilpotentPerfection`: the `S`-points of the
  universal cover of a Lubin–Tate formal module, as topologically nilpotent elements of the
  perfection of a quotient of `S` killed by the uniformizer, by an open map whose kernel has powers
  tending to zero.

## Main results

* `TauCeti.IsLubinTateSeries.bijective_toTopNilpotentPointHom_subalgebra`: a homomorphism whose
  series is a Lubin–Tate series acts bijectively on the points over a subalgebra in which the
  maximal ideal vanishes and which contains every `a` with `a ^ q` topologically nilpotent, in an
  algebra where `x ↦ x ^ q` is bijective.
* `TauCeti.IsLubinTateSeries.bijective_toTopNilpotentPointHom_subalgebra_of_isPowMul`: this holds
  for a subalgebra containing `{v < 1}`, if a power-multiplicative `v` defines the topology.
* `TauCeti.IsLubinTateSeries.coeff_universalCoverHomeomorphTopNilpotentPerfection`: the coordinate
  of index `n * f` in the perfection is the reduction of the `n`-th coordinate in the universal
  cover.
* `TauCeti.IsLubinTateSeries.coe_universalCoverHomeomorphTopNilpotentPerfection_smul`: the
  uniformizer acts as the `f`-th power of Frobenius on the perfection.
* `TauCeti.IsLubinTateSeries.coe_universalCoverHomeomorphTopNilpotentPerfection_mapUniversalCover`:
  the identification is natural in `S → T`.

## References

* P. Scholze and J. Weinstein, *Moduli of p-divisible groups*, Camb. J. Math. 1 (2013),
  Proposition 3.1.3.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition II.2.2.
-/

public section

noncomputable section

open FormalGroup IsLocalRing Perfection Topology

namespace TauCeti

namespace IsLubinTateSeries

/-- Let the series of a homomorphism `f` of formal groups over a local ring `O` be a Lubin–Tate
series with exponent `q`. Let `A` be an `O`-algebra on which the `q`-th power map is bijective,
and let `A'` be a subalgebra in which the maximal ideal of `O` vanishes and which contains every
`a : A` for which `a ^ q` is topologically nilpotent. If multiplication in `A` is continuous,
these are the topologically nilpotent elements (`isTopologicallyNilpotent_pow_iff`). Then `f`
acts bijectively on the points over `A'`, although elements of `A'` need not have `q`-th roots in
`A'`. -/
theorem bijective_toTopNilpotentPointHom_subalgebra {O : Type*} [CommRing O] [IsLocalRing O] {π : O}
    {q : ℕ} {F G : FormalGroup O} {f : FormalGroupHom F G}
    (hf : IsLubinTateSeries π q f.toPowerSeries) {A : Type*} [CommRing A] [Algebra O A]
    [UniformSpace A] {A' : Subalgebra O A} [IsUniformAddGroup A']
    [CompleteSpace A'] [T2Space A'] [IsTopologicalRing A'] [IsLinearTopology A' A']
    (hker : maximalIdeal O ≤ RingHom.ker (algebraMap O A'))
    (hq : Function.Bijective fun x : A ↦ x ^ q)
    (hA' : ∀ a : A, IsTopologicallyNilpotent (a ^ q) → a ∈ A') :
    Function.Bijective (f.toTopNilpotentPointHom A') := by
  refine f.bijective_toTopNilpotentPointHom_of_map_eq_X_pow hf.exponent_ne_zero
    (hf.map_eq_X_pow hker) (fun x _ y _ hxy ↦ Subtype.ext (hq.injective ?_)) fun x hx ↦ ?_
  · simpa using congrArg Subtype.val hxy
  · obtain ⟨y, hy : y ^ q = x⟩ := hq.surjective x
    refine ⟨⟨y, hA' y ?_⟩, Subtype.ext hy⟩
    rw [hy]
    exact (IsInducing.subtypeVal.isTopologicallyNilpotent_map_iff (φ := A'.val)).2 hx

/-- Let the series of a homomorphism `f` of formal groups over a local ring `O` be a Lubin–Tate
series with exponent `q`. Let `A` be an `O`-algebra on which the `q`-th power map is bijective,
with the topology near zero given by a nonnegative power-multiplicative function `v`, and let `A'`
be a subalgebra which contains `{v < 1}` and in which the maximal ideal of `O` vanishes. Then `f`
acts bijectively on the points over `A'`. -/
theorem bijective_toTopNilpotentPointHom_subalgebra_of_isPowMul {O : Type*} [CommRing O]
    [IsLocalRing O] {π : O} {q : ℕ} {F G : FormalGroup O} {f : FormalGroupHom F G}
    (hf : IsLubinTateSeries π q f.toPowerSeries) {A : Type*} [CommRing A] [Algebra O A]
    [UniformSpace A] {A' : Subalgebra O A} [IsUniformAddGroup A']
    [CompleteSpace A'] [T2Space A'] [IsTopologicalRing A'] [IsLinearTopology A' A']
    (hker : maximalIdeal O ≤ RingHom.ker (algebraMap O A'))
    (hq : Function.Bijective fun x : A ↦ x ^ q)
    {V : Type*} [FunLike V A ℝ] [NonnegHomClass V A ℝ] {v : V} (hpow : IsPowMul v)
    (hv : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | v a < ε})
    (hA' : ∀ a, v a < 1 → a ∈ A') :
    Function.Bijective (f.toTopNilpotentPointHom A') :=
  hf.bijective_toTopNilpotentPointHom_subalgebra hker hq fun a ha ↦ hA' a <| by
    rwa [hpow.isTopologicallyNilpotent_iff_apply_lt_one hv,
      hpow a (Nat.one_le_iff_ne_zero.2 hf.exponent_ne_zero),
      pow_lt_one_iff_of_nonneg (apply_nonneg v a) hf.exponent_ne_zero] at ha

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π : O}
  {g : PowerSeries O}
  (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g) (hπ : Irreducible π)

/-- The uniformizer acts bijectively on points over a perfect algebra killed by the uniformizer. -/
theorem bijective_act_uniformizer
    {A : Type*} [CommRing A] [Algebra O A] [UniformSpace A] [IsUniformAddGroup A]
    [CompleteSpace A] [T2Space A] [IsTopologicalRing A] [IsLinearTopology A A]
    (hπA : algebraMap O A π = 0)
    (hA : Function.Bijective fun x : A ↦ x ^ Nat.card (ResidueField O)) :
    Function.Bijective (((hg.formalModule hπ).act π).toTopNilpotentPointHom A) :=
  ((hg.formalModule hπ).act π).bijective_toTopNilpotentPointHom_of_map_eq_X_pow
    hg.exponent_ne_zero (hg.map_formalModule_act_uniformizer hπ hπA) hA.injective.injOn
    fun x _ ↦ hA.surjective x

variable {S T : Type*} [CommRing S] [Algebra O S] [UniformSpace S] [IsUniformAddGroup S]
  [CompleteSpace S] [T2Space S] [IsTopologicalRing S] [IsLinearTopology S S]
  [CommRing T] [Algebra O T] [UniformSpace T] [IsUniformAddGroup T]
  [CompleteSpace T] [T2Space T] [IsTopologicalRing T] [IsLinearTopology T T]
variable {p f : ℕ} [Fact p.Prime] [CharP T p] (hq : Nat.card (ResidueField O) = p ^ f)
  (φ : S →A[O] T) (hT : algebraMap O T π = 0)
  (hker : ∀ U ∈ 𝓝 (0 : S), ∃ n : ℕ, ((RingHom.ker (φ : S →+* T) ^ n : Ideal S) : Set S) ⊆ U)
  (hφ : IsOpenMap φ) (hφs : Function.Surjective φ)

/-- Let `π` be a uniformizer of a discrete valuation ring `O` with residue field of cardinality
`p ^ f`, and let `φ : S → T` be an open surjective map of complete `O`-algebras such that `π = 0`
in `T` and every neighbourhood of zero in `S` contains a power of the kernel of `φ`. Then the
`S`-points of the universal cover along `π` of a Lubin–Tate formal module for `π` are the
topologically nilpotent elements of the perfection of `T`. -/
def universalCoverHomeomorphTopNilpotentPerfection :
    (hg.formalModule hπ).universalCover π S ≃ₜ
      {x : Perfection T p // IsTopologicallyNilpotent x} :=
  letI := (hg.formalModule hπ).isComm
  letI := (hg.formalModule hπ).topNilpotentPointModule S
  letI := (hg.formalModule hπ).topNilpotentPointModule T
  ((hg.formalModule hπ).universalCoverReductionEquiv φ
      (by rw [Algebra.algebraMap_self_apply, AlgHomClass.commutes φ, hT]; exact .zero)
      hker hφ hφs).toHomeomorph.trans <|
    (hg.formalModule hπ).universalCoverHomeomorphTopNilpotentPerfection
      (by rw [hg.map_formalModule_act_uniformizer hπ hT, hq]) (ne_zero_of_natCard_eq_pow hq)

/-- The homeomorphism is reduction along `φ` followed by the identification over `T`. -/
theorem universalCoverHomeomorphTopNilpotentPerfection_apply
    (x : (hg.formalModule hπ).universalCover π S) :
    hg.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs x =
      (hg.formalModule hπ).universalCoverHomeomorphTopNilpotentPerfection
        (by rw [hg.map_formalModule_act_uniformizer hπ hT, hq]) (ne_zero_of_natCard_eq_pow hq)
        ((hg.formalModule hπ).mapUniversalCover π φ x) := by
  simp only [universalCoverHomeomorphTopNilpotentPerfection, Homeomorph.trans_apply,
    ContinuousLinearEquiv.coe_toHomeomorph, FormalModule.universalCoverReductionEquiv_apply]

/-- The coordinate of index `n * f` in the perfection is the reduction of the `n`-th coordinate of
the point of the universal cover. -/
@[simp]
theorem coeff_universalCoverHomeomorphTopNilpotentPerfection
    (x : (hg.formalModule hπ).universalCover π S) (n : ℕ) :
    coeff T p (n * f)
        (hg.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs x) =
      φ ((x : ℕ → (hg.formalGroup hπ).TopNilpotentPoint S) n).val := by
  simp [universalCoverHomeomorphTopNilpotentPerfection_apply]

/-- The reduction of the `n`-th coordinate of the point of the universal cover attached to an
element of the perfection is the coordinate of index `n * f` of that element. -/
@[simp]
theorem map_val_universalCoverHomeomorphTopNilpotentPerfection_symm
    (y : {x : Perfection T p // IsTopologicallyNilpotent x}) (n : ℕ) :
    φ (((hg.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs).symm y :
      ℕ → (hg.formalGroup hπ).TopNilpotentPoint S) n).val = coeff T p (n * f) y := by
  rw [← hg.coeff_universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs,
    Homeomorph.apply_symm_apply]

/-- Under the identification with topologically nilpotent elements of the perfection, the
uniformizer acts as the `f`-th power of Frobenius, where the residue field has cardinality
`p ^ f`. -/
theorem coe_universalCoverHomeomorphTopNilpotentPerfection_smul
    (x : (hg.formalModule hπ).universalCover π S) :
    letI := (hg.formalModule hπ).isComm
    letI := (hg.formalModule hπ).topNilpotentPointModule S
    (hg.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs (π • x) :
      Perfection T p) =
      (hg.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs x :
        Perfection T p) ^ p ^ f := by
  let _ := (hg.formalModule hπ).isComm
  let _ := (hg.formalModule hπ).topNilpotentPointModule S
  let _ := (hg.formalModule hπ).topNilpotentPointModule T
  simp only [universalCoverHomeomorphTopNilpotentPerfection_apply, map_smul,
    FormalModule.coe_universalCoverHomeomorphTopNilpotentPerfection_smul]

/-- The identification with topologically nilpotent elements of the perfection is natural: maps
`α : S → S'` and `β : T → T'` with `φ' ∘ α = β ∘ φ` induce corresponding maps on the two sides. -/
theorem coe_universalCoverHomeomorphTopNilpotentPerfection_mapUniversalCover
    {S' T' : Type*} [CommRing S'] [Algebra O S'] [UniformSpace S'] [IsUniformAddGroup S']
    [CompleteSpace S'] [T2Space S'] [IsTopologicalRing S'] [IsLinearTopology S' S']
    [CommRing T'] [Algebra O T'] [UniformSpace T'] [IsUniformAddGroup T']
    [CompleteSpace T'] [T2Space T'] [IsTopologicalRing T'] [IsLinearTopology T' T'] [CharP T' p]
    (φ' : S' →A[O] T') (hT' : algebraMap O T' π = 0)
    (hker' : ∀ U ∈ 𝓝 (0 : S'), ∃ n : ℕ,
      ((RingHom.ker (φ' : S' →+* T') ^ n : Ideal S') : Set S') ⊆ U)
    (hφ' : IsOpenMap φ') (hφs' : Function.Surjective φ')
    (α : S →A[O] S') (β : T →A[O] T') (hαβ : φ'.comp α = β.comp φ)
    (x : (hg.formalModule hπ).universalCover π S) :
    (hg.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ' hT' hker' hφ' hφs'
        ((hg.formalModule hπ).mapUniversalCover π α x) : Perfection T' p) =
      Perfection.map p (β : T →+* T')
        (hg.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs x) :=
  ext_coeffMonoidHom_mul (ne_zero_of_natCard_eq_pow hq) fun n ↦ by
    simp only [coeffMonoidHom_eq_coeff, coeff_map, RingHom.coe_coe,
      coeff_universalCoverHomeomorphTopNilpotentPerfection, FormalModule.coe_mapUniversalCover,
      TopNilpotentPoint.val_map]
    -- Both sides are now images in `T'` of the `n`-th coordinate of `x`.
    simpa only [ContinuousAlgHom.comp_apply] using
      DFunLike.congr_fun hαβ ((x : ℕ → (hg.formalGroup hπ).TopNilpotentPoint S) n).val

end IsLubinTateSeries

end TauCeti
