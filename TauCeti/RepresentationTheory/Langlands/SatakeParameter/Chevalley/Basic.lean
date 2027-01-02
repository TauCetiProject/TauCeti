/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Positive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Datum
public import TauCeti.LinearAlgebra.RootSystem.Positive
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Character
import TauCeti.Algebra.AlgebraicGroup.Chevalley.ConstantTerm.HeckeFunction
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Weyl
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Satake parameters of representations of a Chevalley group

Let `D` be a Chevalley datum with group scheme `𝒢` over `ℤ`, torus `T` with character lattice `Λ`,
and Borel subgroup `B = T U`. Let `R` be a discrete valuation ring with fraction field `K` and `q`
elements in its residue field. Let `A` be a commutative semiring with a unit `r`, for which one
takes a square root of `q`, for example `A = ℂ` and `r = √q`.

A point `z` of the dual torus with values in `A` is a homomorphism from the cocharacter lattice
`Hom(Λ, ℤ)` to `Aˣ`. The value at `z` of the Satake transform of a spherical Hecke function `f` is
(`ChevalleyDatum.satakeSum`)

`∑ r ^ (-⟨2ρ, y⟩) S_f(y) z(y)`, the sum over the cocharacters `y`,

where `S_f(y)` is the sum of `f(y(ϖ) u)` over `u ∈ U(K) ⧸ U(R)`, for a uniformizer `ϖ`. It does not
depend on `ϖ`. The point `z` is a *Satake parameter* of a representation of `𝒢(K)` if the
representation has nonzero vectors fixed by `𝒢(R)`, and the Hecke algebra acts on all of them by a
character whose value at every `f` is this sum. If `r ^ 2 = q`, then the Weyl group permutes the
parameters of a given representation.

This file does not prove that a given `z` is a parameter of a representation. For this one needs
the action of the Hecke algebra on the fixed line of an unramified principal series. It also does
not prove that two parameters of a representation are conjugate under the Weyl group, nor that every
representation on whose nonzero space of fixed vectors the Hecke algebra acts by a character has a
parameter. Both are consequences of the Satake isomorphism. For `GL_n` all this is known, see
`TauCeti/RepresentationTheory/Langlands/SatakeParameter/Basic.lean`.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.satakeSum`: the value of the Satake transform of a Hecke
  function at a point of the dual torus.
* `TauCeti.DynkinType.ChevalleyDatum.HasSatakeParameter`: `z` is a Satake parameter of `ρ`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.satakeSum_eq_of_irreducible`: the value does not depend on the
  uniformizer.
* `TauCeti.DynkinType.ChevalleyDatum.satakeSum_eq_of_weylGroup`: its invariance under the Weyl
  group.
* `TauCeti.DynkinType.ChevalleyDatum.hasSatakeParameter_iff_of_weylGroup`: the Weyl group permutes
  the Satake parameters of a representation.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over p-adic fields*,
  Publ. Math. IHÉS 18 (1963).
* P. Cartier, *Representations of p-adic groups: a survey*, Proc. Sympos. Pure Math. 33.1 (1979),
  §4.
* B. H. Gross, *On the Satake isomorphism*, §§3 and 6.
-/

public section

noncomputable section

open IsLocalRing Multiplicative Representation
open scoped Matrix

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
  (R : Type*) {K : Type*} [CommRing R] [Field K] [Algebra R K]

local notation "Φ⁺" => posRootsFinset (DynkinType.rationalRootSystem t ht) (t.rationalBase ht)

local notation "G(R)" =>
  MonoidHom.range (GeneralLinear.IntegralPointsPresentation.map (D.pointsPresentation R)
    (D.pointsPresentation K) (algebraMap R K))

variable {A : Type*} [CommSemiring A] (r : Aˣ)
  (z : Multiplicative (Module.Dual ℤ D.weightLattice) →* Aˣ)

/-- **The value of the Satake transform at a point of the dual torus.** Write `S_f(l)` for the sum
of `f (T(π ^ l) * u)` over `u ∈ U(K) ⧸ U(R)`. This is `∑ r ^ (-⟨2ρ, l⟩) S_f(l) z(l)`, summed over
the cocharacters `l : Fin t.rank → ℤ`, where `⟨2ρ, l⟩` is the sum of the values of `l` on the
positive roots. Here `π` stands for a uniformizer of `R` and `r` for a square root of the residue
cardinality. -/
def satakeSum (π : Kˣ) (f : Subgroup.HeckeFunctionAlgebra G(R) A) : A :=
  ∑ᶠ l : Fin t.rank → ℤ,
    (((r ^ (-∑ γ ∈ Φ⁺, l ⬝ᵥ D.coordinateRoot γ) : Aˣ) : A) *
      ∑ᶠ u : D.positivePoints K ⧸ Subgroup.subgroupOf G(R) (D.positivePoints K),
        f (D.torusPoints K (fun i ↦ π ^ l i) * (u.out : D.points K))) *
      z (ofAdd (D.weightLatticeBasis.constr ℤ l))

variable {R}

/-- The defining formula. -/
theorem satakeSum_def (π : Kˣ) (f : Subgroup.HeckeFunctionAlgebra G(R) A) :
    D.satakeSum R r z π f = ∑ᶠ l : Fin t.rank → ℤ,
      (((r ^ (-∑ γ ∈ Φ⁺, l ⬝ᵥ D.coordinateRoot γ) : Aˣ) : A) *
        ∑ᶠ u : D.positivePoints K ⧸ Subgroup.subgroupOf G(R) (D.positivePoints K),
          f (D.torusPoints K (fun i ↦ π ^ l i) * (u.out : D.points K))) *
        z (ofAdd (D.weightLatticeBasis.constr ℤ l)) :=
  (rfl)

section DiscreteValuationRing

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- **The value of the Satake transform does not depend on the uniformizer.** -/
theorem satakeSum_eq_of_irreducible {ϖ ϖ' : R} {π π' : Kˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (hϖ' : Irreducible ϖ') (hπ' : algebraMap R K ϖ' = π')
    (f : Subgroup.HeckeFunctionAlgebra G(R) A) :
    D.satakeSum R r z π f = D.satakeSum R r z π' f := by
  obtain ⟨c, hc⟩ := IsDiscreteValuationRing.associated_of_irreducible R hϖ' hϖ
  have hcπ : π = Units.map (algebraMap R K).toMonoidHom c * π' := Units.ext <| by
    simp [← hπ, ← hπ', ← hc, mul_comm]
  have hT (l : Fin t.rank → ℤ) : D.torusPoints K (fun i ↦ π ^ l i) =
      D.torusPoints K (fun i ↦ Units.map (algebraMap R K).toMonoidHom (c ^ l i)) *
        D.torusPoints K (fun i ↦ π' ^ l i) := by
    rw [← map_mul]
    exact congrArg _ (funext fun i ↦ by simp [hcπ, mul_zpow])
  simp_rw [satakeSum_def, hT, mul_assoc]
  refine finsum_congr fun l ↦ ?_
  congr 2
  exact finsum_congr fun u ↦ f.isHeckeFunction.mul_left _ ⟨_, D.map_torusPoints _ _⟩

variable [IsFractionRing R K]

/-- Conjugation by the representative of a simple reflection takes `T(a ^ l)` to `T(a ^ l')`, where
the cocharacter `l'` is the image of `l` under the reflection. -/
private theorem weylElement_conj_torusPoints_zpow (i : Fin t.rank) (a : Kˣ) {l l' : Fin t.rank → ℤ}
    (h : D.weightLatticeBasis.constr ℤ l' = RootPairing.weylGroup.ofIdx D.rootDatum.flip
      (t.simpleIndex ht i) • D.weightLatticeBasis.constr ℤ l) :
    D.weylElement (t.simpleIndex ht i) K 1 * D.torusPoints K (fun j ↦ a ^ l j) *
      (D.weylElement (t.simpleIndex ht i) K 1)⁻¹ = D.torusPoints K fun j ↦ a ^ l' j := by
  rw [D.weylElement_conj_torusPoints]
  refine congrArg _ (funext fun j ↦ ?_)
  have hj : l' j = l j - (∑ k, l k * D.coordinateRoot (t.simpleIndex ht i) k) *
      (D.weightLatticeBasis j : Fin t.rank → ℤ) i := by
    have h := LinearMap.congr_fun h (D.weightLatticeBasis j)
    rw [Module.Basis.constr_basis] at h
    simpa [Module.Basis.constr_apply_fintype, RootPairing.reflection_apply, RootPairing.root',
      mul_comm, t.coroot'_simpleIndex_apply ht] using h
  rw [D.simpleReflectionTorusParameter_apply, torusCharacter_zpow, ← zpow_mul, div_eq_mul_inv,
    ← zpow_sub, hj]

variable {r} {z} {z' : Multiplicative (Module.Dual ℤ D.weightLattice) →* Aˣ}

private theorem satakeSum_eq_of_simpleReflection
    {ϖ : R} {π : Kˣ} (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (hr : (r : A) ^ 2 = Nat.card (ResidueField R)) (f : Subgroup.HeckeFunctionAlgebra G(R) A)
    (i : Fin t.rank)
    (h : ∀ y, z' (ofAdd y) =
      z (ofAdd (RootPairing.weylGroup.ofIdx D.rootDatum.flip (t.simpleIndex ht i) • y))) :
    D.satakeSum R r z' π f = D.satakeSum R r z π f := by
  let c := D.weightLatticeBasis.constr ℤ (M' := ℤ)
  let e : (Fin t.rank → ℤ) ≃ (Fin t.rank → ℤ) := c.toEquiv.trans <|
    (MulAction.toPerm (RootPairing.weylGroup.ofIdx D.rootDatum.flip (t.simpleIndex ht i))).trans
      c.symm.toEquiv
  have he (l : Fin t.rank → ℤ) : c (e l) =
      RootPairing.weylGroup.ofIdx D.rootDatum.flip (t.simpleIndex ht i) • c l :=
    c.apply_symm_apply _
  rw [satakeSum_def, satakeSum_def]
  refine (finsum_congr fun l ↦ ?_).trans (finsum_comp_equiv e)
  rw [h, ← he, D.zpow_mul_finsum_apply_torusPoints_eq_of_conj_of_sq f hϖ hπ hr
    (D.weylElement_mem_normalizer_range_torusPoints i K)
    (D.weylElement_conj_torusPoints_zpow i π (he l))]

/-- **The value of the Satake transform is invariant under the Weyl group**, if `r` is a square root
of the residue cardinality: it does not change when `z` is replaced by `y ↦ z (w • y)`. Here `w` is
an element of the Weyl group of the dual root datum, which acts on the cocharacter lattice. -/
theorem satakeSum_eq_of_weylGroup {ϖ : R} {π : Kˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (hr : (r : A) ^ 2 = Nat.card (ResidueField R))
    (f : Subgroup.HeckeFunctionAlgebra G(R) A) (w : D.rootDatum.flip.weylGroup)
    (h : ∀ y, z' (ofAdd y) = z (ofAdd (w • y))) :
    D.satakeSum R r z' π f = D.satakeSum R r z π f := by
  have hw : w ∈ (⊤ : Subgroup D.rootDatum.flip.weylGroup) := Subgroup.mem_top w
  rw [weylGroup_eq_closure_simple _ D.rootDatumBase.flip] at hw
  induction hw using Subgroup.closure_induction generalizing z z' with
  | mem w hw =>
    obtain ⟨⟨j, hj⟩, rfl⟩ := hw
    obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support (ht := ht) (k := j) (by
      rwa [support_rationalBase, ← D.rootDatumBase_support])
    exact D.satakeSum_eq_of_simpleReflection hϖ hπ hr f i h
  | one => rw [MonoidHom.ext (f := z') (g := z) fun y ↦ by simpa using h y.toAdd]
  | mul w₁ w₂ _ _ h₁ h₂ =>
    let z₁ := z.comp
      (DistribSMul.toAddMonoidHom (Module.Dual ℤ D.weightLattice) w₁).toMultiplicative
    have hz₁ (y) : z₁ (ofAdd y) = z (ofAdd (w₁ • y)) := by simp [z₁]
    exact (h₂ fun y ↦ by rw [h, mul_smul, hz₁]).trans (h₁ hz₁)
  | inv w _ hw => exact (hw fun y ↦ by rw [h, inv_smul_smul]).symm

end DiscreteValuationRing

section HasSatakeParameter

variable {V W : Type*} [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W]
  {ρ : Representation A (D.points K) V} {σ : Representation A (D.points K) W}

variable (R) in
/-- **Satake parameters.** The point `z` of the dual torus is a Satake parameter of the
representation `ρ` of `𝒢(K)` if `ρ` has nonzero vectors fixed by `𝒢(R)`, and the spherical Hecke
algebra acts on all of them by a character whose value at `f` is the value at `z` of the Satake
transform of `f`, for every uniformizer. Here `R` is meant to be a discrete valuation ring with
fraction field `K`; then one uniformizer is enough, see
`TauCeti.DynkinType.ChevalleyDatum.hasSatakeParameter_iff`. The unit `r` of the coefficients is the
chosen square root of the residue cardinality. -/
def HasSatakeParameter (ρ : Representation A (D.points K) V) : Prop :=
  ∃ θ : Subgroup.HeckeFunctionAlgebra G(R) A →ₐ[A] A, ρ.HasSphericalCharacter G(R) θ ∧
    ∀ (ϖ : R) (π : Kˣ), Irreducible ϖ → algebraMap R K ϖ = π → ∀ f, θ f = D.satakeSum R r z π f

variable {D r z}

/-- **The action of the Hecke algebra in terms of a Satake parameter**: the operator of `f` is the
multiplication by the value of the Satake transform of `f` on the vectors fixed by `𝒢(R)`. -/
theorem HasSatakeParameter.heckeOp_apply (h : D.HasSatakeParameter R r z ρ) {ϖ : R} {π : Kˣ}
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (f : Subgroup.HeckeFunctionAlgebra G(R) A)
    {v : V} (hv : v ∈ weightSpace (ρ.comp (Subgroup.subtype G(R))) 1) :
    ρ.heckeOp G(R) f v = D.satakeSum R r z π f • v := by
  obtain ⟨θ, hθ, h⟩ := h
  rw [((ρ.hasSphericalCharacter_iff _ θ).1 hθ).2 f v hv, h ϖ π hϖ hπ]

/-- A spherical character of a representation with the Satake parameter `z` is given by the values
at `z` of the Satake transform, if the coefficients act faithfully on the fixed vectors. -/
theorem HasSatakeParameter.sphericalCharacter_apply
    [FaithfulSMul A ↥(weightSpace (ρ.comp (Subgroup.subtype G(R))) 1)]
    (h : D.HasSatakeParameter R r z ρ) {ϖ : R} {π : Kˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {θ : Subgroup.HeckeFunctionAlgebra G(R) A →ₐ[A] A}
    (hθ : ρ.HasSphericalCharacter G(R) θ) (f : Subgroup.HeckeFunctionAlgebra G(R) A) :
    θ f = D.satakeSum R r z π f := by
  obtain ⟨θ', hθ', h⟩ := h
  rw [hθ.unique hθ', h ϖ π hϖ hπ]

/-- A Satake parameter of `ρ` is one of every representation `σ` which embeds into `ρ` and has
nonzero vectors fixed by `𝒢(R)`. -/
theorem HasSatakeParameter.of_injective (h : D.HasSatakeParameter R r z ρ)
    (hσ : Nontrivial (weightSpace (σ.comp (Subgroup.subtype G(R))) 1)) (T : σ.IntertwiningMap ρ)
    (hT : Function.Injective T) : D.HasSatakeParameter R r z σ :=
  h.imp fun _ h ↦ ⟨h.1.of_injective hσ T hT, h.2⟩

/-- Isomorphic representations have the same Satake parameters. -/
theorem HasSatakeParameter.of_equiv (h : D.HasSatakeParameter R r z ρ) (e : ρ.Equiv σ) :
    D.HasSatakeParameter R r z σ :=
  h.imp fun _ h ↦ ⟨h.1.map e, h.2⟩

/-- Isomorphic representations have the same Satake parameters. -/
theorem hasSatakeParameter_congr (e : ρ.Equiv σ) :
    D.HasSatakeParameter R r z ρ ↔ D.HasSatakeParameter R r z σ :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- It is enough to look at one uniformizer. -/
theorem hasSatakeParameter_iff {ϖ : R} {π : Kˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) :
    D.HasSatakeParameter R r z ρ ↔ ∃ θ : Subgroup.HeckeFunctionAlgebra G(R) A →ₐ[A] A,
      ρ.HasSphericalCharacter G(R) θ ∧ ∀ f, θ f = D.satakeSum R r z π f :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ ⟨fun h ↦ h ϖ π hϖ hπ, fun h _ _ hϖ' hπ' f ↦
    (h f).trans (D.satakeSum_eq_of_irreducible r z hϖ hπ hϖ' hπ' f)⟩

variable [IsFractionRing R K]

/-- **The Weyl group permutes the Satake parameters of a representation**, if `r` is a square root
of the residue cardinality. -/
theorem hasSatakeParameter_iff_of_weylGroup
    {z' : Multiplicative (Module.Dual ℤ D.weightLattice) →* Aˣ}
    (hr : (r : A) ^ 2 = Nat.card (ResidueField R)) (w : D.rootDatum.flip.weylGroup)
    (h : ∀ y, z' (ofAdd y) = z (ofAdd (w • y))) :
    D.HasSatakeParameter R r z' ρ ↔ D.HasSatakeParameter R r z ρ := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit R K
  simp_rw [hasSatakeParameter_iff hϖ hπ, D.satakeSum_eq_of_weylGroup hϖ hπ hr _ w h]

end HasSatakeParameter

end TauCeti.DynkinType.ChevalleyDatum
