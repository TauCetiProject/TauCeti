/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

import Mathlib.RingTheory.LocalRing.ResidueField.Instances

/-!
# Field-valued points and residue-field data

An algebra map to a field determines a prime ideal and an embedding of its
residue field. Conversely, these data determine the algebra map. For a map to the residue field
`κ(P)` of a prime `P` of the base, the embedding is an isomorphism
(`AlgHom.residueFieldMap_bijective`). In particular the residue field at a `k`-point of a
`k`-algebra is `k` (`AlgHom.algebraMap_residueField_bijective`).
The forward map from residue-field data is defined for any commutative target algebra.
A ring homomorphism to a field factors through a residue field
(`RingHom.exists_comp_algebraMap_residueField_eq`), and one to an algebraically closed field
extends to any product of algebraic extensions of all residue fields
(`RingHom.exists_comp_pi_algebraMap_residueField_eq`).

Surjectivity of the spectrum map and residue-field maps gives lifts of field-valued points.
Injectivity on spectra and purely inseparable residue extensions give uniqueness over reduced rings.

Over an algebraically closed field `k`, every residue field of an integral `k`-algebra is `k`
(`Ideal.algebraMap_residueField_bijective_of_isIntegral`), so the points of such an algebra with
values in a `k`-algebra that is a domain correspond to its primes
(`TauCeti.algHomEquivPrimeSpectrumOfIsIntegral`). As an application, an ideal `I` of a
commutative `k`-algebra with `A ⧸ I` finite-dimensional contains a finite product of kernels of
characters `A →ₐ[k] k` (`Ideal.exists_multiset_prod_ker_le_of_finiteDimensional`): the quotient is
Artinian, a finite product of its primes is zero, and each prime is the kernel of a character.

## References

* Stacks Project, Tag 04GW.
* Stacks Project, Lemma 59.55.3 (Tag 0959), for the role of these points in finite pushforward.
* Taylor Dupuy, Thomas Tucker, and Zhuoran Wang, pcfawd-formalization at `9a20b3f`,
  `lean/Pcf/Stacks/Abhyankar/StrictHenselizationConstruction.lean`,
  `PointedEtaleNeighborhood`.
* `grh-lean` (https://github.com/lsernau/grh-lean, commit
  `cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
  `src/Lib/Cohomology/ProperBaseChange/PlaceSpace.lean` (`exists_algebraMap_residueField_comp_eq`)
  and `src/Lib/Cohomology/Etale/ProperFunctors.lean` (`exists_comp_algClosureResidueProd_eq`),
  for `RingHom.exists_comp_algebraMap_residueField_eq` and
  `RingHom.exists_comp_pi_algebraMap_residueField_eq`; the second is stated here for any algebraic
  extensions of the residue fields.
-/

public section

namespace AlgHom

variable {R S Ω : Type*} [CommRing R] [CommRing S] [Field Ω] [Algebra R S] [Algebra R Ω]

local instance (point : S →ₐ[R] Ω) : (RingHom.ker (point : S →+* Ω)).IsPrime :=
  RingHom.ker_isPrime (point : S →+* Ω)

/-- The residue-field embedding induced by a field-valued point. -/
noncomputable def residueEmbedding (point : S →ₐ[R] Ω) :
    (RingHom.ker (point : S →+* Ω)).ResidueField →ₐ[R] Ω :=
  Ideal.ResidueField.liftₐ _ point le_rfl fun _ ↦ isUnit_iff_ne_zero.mpr

/-- The residue-field embedding recovers the original point. -/
@[simp]
theorem residueEmbedding_comp (point : S →ₐ[R] Ω) :
    (point.residueEmbedding).comp
      (IsScalarTower.toAlgHom R S (RingHom.ker (point : S →+* Ω)).ResidueField) = point :=
  Ideal.ResidueField.liftₐ_comp_toAlgHom _ _ _ _

/-- The residue-field embedding sends the class of `s` to the value of the point at `s`. -/
@[simp]
theorem residueEmbedding_algebraMap (point : S →ₐ[R] Ω) (s : S) :
    point.residueEmbedding (algebraMap S (RingHom.ker (point : S →+* Ω)).ResidueField s) =
      point s :=
  DFunLike.congr_fun point.residueEmbedding_comp s

/-- A field-valued point factors uniquely through the residue field of its kernel. -/
theorem existsUnique_residueEmbedding (point : S →ₐ[R] Ω) :
    ∃! embedding : (RingHom.ker (point : S →+* Ω)).ResidueField →ₐ[R] Ω,
      embedding.comp (IsScalarTower.toAlgHom R S (RingHom.ker (point : S →+* Ω)).ResidueField) =
        point :=
  ⟨point.residueEmbedding, point.residueEmbedding_comp, fun _ equality ↦
    Ideal.ResidueField.algHom_ext (equality.trans point.residueEmbedding_comp.symm)⟩

/-- The kernel of an `R`-algebra map to a field over the residue field `κ(P)` of a prime `P` of
`R`, for instance to `κ(P)` itself or to an algebraic closure of it, lies over `P`. -/
theorem comap_ker_eq_of_residueField {P : Ideal R} [P.IsPrime] [Algebra P.ResidueField Ω]
    [IsScalarTower R P.ResidueField Ω] (point : S →ₐ[R] Ω) :
    (RingHom.ker (point : S →+* Ω)).comap (algebraMap R S) = P := by
  ext r
  rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.coe_coe, AlgHom.commutes,
    IsScalarTower.algebraMap_apply R P.ResidueField Ω, map_eq_zero,
    Ideal.algebraMap_residueField_eq_zero]

/-- An `R`-algebra map from `S` to the residue field `κ(P)` of a prime `P` of `R` identifies
`κ(P)` with the residue field of `S` at its kernel. -/
theorem residueFieldMap_bijective {P : Ideal R} [P.IsPrime] (point : S →ₐ[R] P.ResidueField) :
    Function.Bijective (Ideal.ResidueField.map P (RingHom.ker (point : S →+* P.ResidueField))
      (algebraMap R S) point.comap_ker_eq_of_residueField.symm) := by
  let β := point.residueEmbedding
  have hβ : β.toRingHom.comp (Ideal.ResidueField.map P (RingHom.ker (point : S →+* P.ResidueField))
      (algebraMap R S) point.comap_ker_eq_of_residueField.symm) = RingHom.id _ :=
    Ideal.ResidueField.ringHom_ext <| RingHom.ext fun r ↦ by
      have h := DFunLike.congr_fun point.residueEmbedding_comp (algebraMap R S r)
      rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply] at h
      simp [Ideal.ResidueField.map_algebraMap, β, h]
  refine ⟨RingHom.injective _, fun y ↦ ⟨β y, β.toRingHom.injective ?_⟩⟩
  exact congr($hβ (β y))

/-- The residue field of a `k`-algebra at the kernel of a `k`-point is `k`. -/
theorem algebraMap_residueField_bijective {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (point : A →ₐ[k] k) :
    Function.Bijective (algebraMap k (RingHom.ker (point : A →+* k)).ResidueField) :=
  ⟨(algebraMap k _).injective, fun y ↦ ⟨point.residueEmbedding y,
    point.residueEmbedding.toRingHom.injective (by simp [AlgHom.commutes])⟩⟩

end AlgHom

namespace Ideal

/-- If a prime `p` of `R` is the kernel of a map `R → F` to a field, then `F` is an algebra over
the residue field `κ(p)`, compatibly with the algebra structures over `R`. For
`p = RingHom.ker (algebraMap R F)` the map `κ(p) → F` is `AlgHom.residueEmbedding`. -/
theorem exists_algebra_residueField_isScalarTower {R F : Type*} [CommRing R] [Field F]
    [Algebra R F] (p : Ideal R) [p.IsPrime] (hp : RingHom.ker (algebraMap R F) = p) :
    ∃ _ : Algebra p.ResidueField F, IsScalarTower R p.ResidueField F := by
  let : Algebra p.ResidueField F := (Ideal.ResidueField.lift p (algebraMap R F) hp.ge
    fun r hr ↦ isUnit_iff_ne_zero.mpr fun h ↦ hr (hp ▸ h)).toAlgebra
  exact ⟨_, .of_algebraMap_eq fun r ↦ (Ideal.ResidueField.lift_algebraMap _ _ _ _ r).symm⟩

end Ideal

namespace RingHom

/-- A ring homomorphism to a field factors through the residue field at a prime. -/
theorem exists_comp_algebraMap_residueField_eq {R F : Type*} [CommRing R] [Field F]
    (g : R →+* F) : ∃ (q : PrimeSpectrum R) (l : q.asIdeal.ResidueField →+* F),
      l.comp (algebraMap R q.asIdeal.ResidueField) = g := by
  let := g.toAlgebra
  have := RingHom.ker_isPrime g
  obtain ⟨_, _⟩ := Ideal.exists_algebra_residueField_isScalarTower (F := F) (RingHom.ker g) rfl
  exact ⟨⟨RingHom.ker g, this⟩, algebraMap _ F, (IsScalarTower.algebraMap_eq R _ F).symm⟩

/-- A ring homomorphism from `T` to an algebraically closed field extends to any product of
algebraic extensions `K q` of the residue fields of `T`, for instance of their algebraic
closures. -/
theorem exists_comp_pi_algebraMap_residueField_eq {T L : Type*} [CommRing T] [Field L]
    [IsAlgClosed L] {K : PrimeSpectrum T → Type*} [∀ q, Field (K q)]
    [∀ q, Algebra q.asIdeal.ResidueField (K q)]
    [∀ q, Algebra.IsAlgebraic q.asIdeal.ResidueField (K q)] (v : T →+* L) :
    ∃ g : (∀ q, K q) →+* L, g.comp (RingHom.pi fun q ↦ (algebraMap q.asIdeal.ResidueField
      (K q)).comp (algebraMap T q.asIdeal.ResidueField)) = v := by
  obtain ⟨q₀, l₀, hl₀⟩ := exists_comp_algebraMap_residueField_eq v
  let := l₀.toAlgebra
  let k : K q₀ →ₐ[q₀.asIdeal.ResidueField] L := IsAlgClosed.lift
  refine ⟨k.toRingHom.comp (Pi.evalRingHom _ q₀), RingHom.ext fun t ↦ ?_⟩
  exact (k.commutes _).trans (RingHom.congr_fun hl₀ t)

end RingHom

namespace RingHom

variable {R S T K : Type*} [CommRing R] [CommRing S] [CommRing T] [Field K]

variable {f : R →+* S}

section Existence

variable (hr : ∀ q : PrimeSpectrum S, Function.Surjective
    (Ideal.ResidueField.map (q.asIdeal.comap f) q.asIdeal f rfl))

include hr

/-- A point lifts when the spectrum map and all residue-field maps are surjective. -/
theorem comp_left_surjective_of_comap_surjective
    (hs : Function.Surjective (PrimeSpectrum.comap f)) :
    Function.Surjective (fun l : S →+* K ↦ l.comp f) := by
  intro g
  obtain ⟨p, k, hk⟩ := g.exists_comp_algebraMap_residueField_eq
  obtain ⟨q, rfl⟩ := hs p
  let r := Ideal.ResidueField.map (q.asIdeal.comap f) q.asIdeal f rfl
  let e := RingEquiv.ofBijective r ⟨r.injective, hr q⟩
  refine ⟨k.comp (e.symm.toRingHom.comp (algebraMap S q.asIdeal.ResidueField)), ?_⟩
  apply RingHom.ext
  intro x
  have he : e (algebraMap R (q.asIdeal.comap f).ResidueField x) =
      algebraMap S q.asIdeal.ResidueField (f x) :=
    Ideal.ResidueField.map_algebraMap _ _ f rfl x
  exact (congrArg k (e.symm_apply_eq.mpr he.symm)).trans (RingHom.congr_fun hk x)

end Existence

variable (hr : ∀ q : PrimeSpectrum S,
  (Ideal.ResidueField.map (q.asIdeal.comap f) q.asIdeal f rfl).IsPurelyInseparable)

include hr

/-- Two lifts to a field agree when contraction is injective and the induced
residue-field extensions are purely inseparable. -/
private theorem comp_left_injective_of_field (hi : Function.Injective (PrimeSpectrum.comap f)) :
    Function.Injective (fun l : S →+* K ↦ l.comp f) := by
  intro l m h
  obtain ⟨q, a, rfl⟩ := l.exists_comp_algebraMap_residueField_eq
  obtain ⟨p, b, rfl⟩ := m.exists_comp_algebraMap_residueField_eq
  have hp : q = p := by
    apply hi
    apply PrimeSpectrum.ext
    have hk := congrArg RingHom.ker h
    rw [← RingHom.comap_ker (a.comp _) f, ← RingHom.comap_ker (b.comp _) f,
      RingHom.ker_comp_of_injective _ a.injective, RingHom.ker_comp_of_injective _ b.injective,
      Ideal.ker_algebraMap_residueField, Ideal.ker_algebraMap_residueField] at hk
    exact hk
  subst p
  have hab : a = b := by
    let r := Ideal.ResidueField.map (q.asIdeal.comap f) q.asIdeal f rfl
    let := r.toAlgebra
    have : _root_.IsPurelyInseparable (q.asIdeal.comap f).ResidueField q.asIdeal.ResidueField :=
      hr q
    apply _root_.IsPurelyInseparable.injective_comp_algebraMap
      (q.asIdeal.comap f).ResidueField q.asIdeal.ResidueField K
    rw [RingHom.algebraMap_toAlgebra r]
    dsimp only [r]
    refine Ideal.ResidueField.ringHom_ext (RingHom.ext fun x ↦ ?_)
    simp only [RingHom.comp_apply, Ideal.ResidueField.map_algebraMap]
    exact RingHom.congr_fun h x
  exact congrArg (·.comp (algebraMap S q.asIdeal.ResidueField)) hab

/-- Two lifts to a reduced ring agree when contraction is injective and the induced
residue-field extensions are purely inseparable. -/
theorem comp_left_injective_of_comap_injective (hi : Function.Injective (PrimeSpectrum.comap f))
    [IsReduced T] :
    Function.Injective (fun l : S →+* T ↦ l.comp f) := by
  intro l m h
  apply RingHom.ext
  intro x
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  refine nilpotent_iff_mem_prime.mpr fun p hp ↦ ?_
  have : p.IsPrime := hp
  let k := algebraMap T p.ResidueField
  have he : k.comp l = k.comp m := comp_left_injective_of_field hr hi
    (by simpa only [RingHom.comp_assoc] using congrArg (k.comp ·) h)
  exact Ideal.algebraMap_residueField_eq_zero.mp
    ((map_sub k _ _).trans (sub_eq_zero.mpr (RingHom.congr_fun he x)))

omit hr

end RingHom

namespace Ideal

variable {R S Ω : Type*} [CommRing R] [CommRing S] [CommRing Ω]
  [Algebra R S] [Algebra R Ω]

/-- A residue-field embedding recovers the prime through its kernel. -/
@[simp]
theorem ker_residueEmbedding_comp (prime : Ideal S) [prime.IsPrime]
    [Nontrivial Ω] (embedding : prime.ResidueField →ₐ[R] Ω) :
    RingHom.ker (embedding.comp (IsScalarTower.toAlgHom R S prime.ResidueField) : S →+* Ω) =
      prime := by
  ext element
  simp

/-- Compatibility of residue embeddings is exactly compatibility of the associated points. -/
theorem residueEmbedding_comp_map_iff {T : Type*} [CommRing T] [Algebra R T]
    (sourcePrime : Ideal S) [sourcePrime.IsPrime] (targetPrime : Ideal T) [targetPrime.IsPrime]
    (sourceEmbedding : sourcePrime.ResidueField →ₐ[R] Ω)
    (targetEmbedding : targetPrime.ResidueField →ₐ[R] Ω) (morphism : S →ₐ[R] T)
    (hprime : sourcePrime = targetPrime.comap morphism.toRingHom) :
    targetEmbedding.comp (Ideal.ResidueField.mapₐ sourcePrime targetPrime morphism hprime) =
      sourceEmbedding ↔
    (targetEmbedding.comp (IsScalarTower.toAlgHom R T targetPrime.ResidueField)).comp morphism =
      sourceEmbedding.comp (IsScalarTower.toAlgHom R S sourcePrime.ResidueField) := by
  -- The residue-field map `κ(sourcePrime) → κ(targetPrime)` is compatible with `morphism`.
  have hmap : (Ideal.ResidueField.mapₐ sourcePrime targetPrime morphism hprime).comp
      (IsScalarTower.toAlgHom R S _) = (IsScalarTower.toAlgHom R T _).comp morphism :=
    AlgHom.ext fun _ ↦ by simp
  rw [Ideal.ResidueField.algHom_ext_iff, AlgHom.comp_assoc, hmap, AlgHom.comp_assoc]

end Ideal

namespace TauCeti.ResidueField

section CommRing

variable {R S Ω : Type*} [CommRing R] [CommRing S] [CommRing Ω] [Algebra R S] [Algebra R Ω]

/-- A prime and an algebra map from its residue field to the chosen algebra. -/
abbrev PointData (R S Ω : Type*) [CommRing R] [CommRing S] [CommRing Ω]
    [Algebra R S] [Algebra R Ω] :=
  Σ prime : PrimeSpectrum S, prime.asIdeal.ResidueField →ₐ[R] Ω

/-- The algebra-valued point associated with residue-field data. -/
noncomputable def PointData.toAlgHom (data : PointData R S Ω) : S →ₐ[R] Ω :=
  data.2.comp (IsScalarTower.toAlgHom R S data.1.asIdeal.ResidueField)

/-- Evaluate the point induced by residue-field data. -/
@[simp]
theorem PointData.toAlgHom_apply (data : PointData R S Ω) (element : S) :
    data.toAlgHom element = data.2 (algebraMap S data.1.asIdeal.ResidueField element) := by
  simp only [PointData.toAlgHom, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply]

end CommRing

section Nontrivial

variable {R S Ω : Type*} [CommRing R] [CommRing S] [CommRing Ω] [Nontrivial Ω]
  [Algebra R S] [Algebra R Ω]

/-- Residue-field data are determined by their algebra-valued point. -/
theorem PointData.toAlgHom_injective :
    Function.Injective (PointData.toAlgHom : PointData R S Ω → S →ₐ[R] Ω) := by
  rintro ⟨firstPrime, firstEmbedding⟩ ⟨secondPrime, secondEmbedding⟩ equality
  obtain rfl : firstPrime = secondPrime := PrimeSpectrum.ext <| by
    simpa only [PointData.toAlgHom, Ideal.ker_residueEmbedding_comp] using
      congr(RingHom.ker ($equality : S →+* Ω))
  exact congrArg _ (Ideal.ResidueField.algHom_ext equality)

end Nontrivial

section Field

variable {R S Ω : Type*} [CommRing R] [CommRing S] [Field Ω] [Algebra R S] [Algebra R Ω]

local instance (point : S →ₐ[R] Ω) : (RingHom.ker (point : S →+* Ω)).IsPrime :=
  RingHom.ker_isPrime (point : S →+* Ω)

/-- Residue-field data determine the point bijectively. -/
theorem PointData.toAlgHom_bijective :
    Function.Bijective (PointData.toAlgHom : PointData R S Ω → S →ₐ[R] Ω) :=
  ⟨PointData.toAlgHom_injective, fun point ↦
    ⟨⟨⟨RingHom.ker (point : S →+* Ω), inferInstance⟩, point.residueEmbedding⟩,
      point.residueEmbedding_comp⟩⟩

/-- Field-valued points are equivalent to a prime and a residue-field embedding. -/
noncomputable def pointDataEquiv : PointData R S Ω ≃ (S →ₐ[R] Ω) :=
  Equiv.ofBijective PointData.toAlgHom PointData.toAlgHom_bijective

/-- The forward correspondence is the point induced by the residue-field embedding. -/
@[simp]
theorem pointDataEquiv_apply (data : PointData R S Ω) :
    pointDataEquiv data = data.toAlgHom :=
  Equiv.ofBijective_apply _ _ _

/-- The inverse correspondence assigns a point its kernel and residue-field embedding. -/
@[simp]
theorem pointDataEquiv_symm_apply (point : S →ₐ[R] Ω) :
    pointDataEquiv.symm point =
      ⟨⟨RingHom.ker (point : S →+* Ω), inferInstance⟩, point.residueEmbedding⟩ := by
  apply pointDataEquiv.injective
  simp only [Equiv.apply_symm_apply, pointDataEquiv_apply, PointData.toAlgHom,
    AlgHom.residueEmbedding_comp]

end Field

variable {R S Ω : Type*} [CommRing R] [CommRing S] [CommRing Ω] [Nontrivial Ω]
  [Algebra R S] [Algebra R Ω]

/-- Compatibility of induced points is compatibility of the prime and residue-field maps. -/
theorem PointData.toAlgHom_comp_iff {T : Type*} [CommRing T] [Algebra R T]
    (source : PointData R S Ω) (target : PointData R T Ω) (morphism : S →ₐ[R] T) :
    target.toAlgHom.comp morphism = source.toAlgHom ↔
      ∃ hprime : source.1.asIdeal = target.1.asIdeal.comap morphism.toRingHom,
        target.2.comp (Ideal.ResidueField.mapₐ source.1.asIdeal target.1.asIdeal morphism hprime) =
          source.2 := by
  refine ⟨fun equality ↦ ?_, fun ⟨hprime, equality⟩ ↦
    (Ideal.residueEmbedding_comp_map_iff _ _ _ _ _ hprime).mp equality⟩
  -- The kernels of the two sides give the comparison of primes.
  have hkernel := congr(RingHom.ker ($equality : S →+* Ω))
  rw [← AlgHom.comap_ker] at hkernel
  have hprime : source.1.asIdeal = target.1.asIdeal.comap morphism.toRingHom := by
    simpa only [PointData.toAlgHom, Ideal.ker_residueEmbedding_comp, AlgHom.toRingHom_eq_coe]
      using hkernel.symm
  exact ⟨hprime, (Ideal.residueEmbedding_comp_map_iff _ _ _ _ _ hprime).mpr equality⟩

end TauCeti.ResidueField

namespace Ideal

/-- The residue field of an integral algebra over an algebraically closed field at any prime is
the base field. -/
theorem algebraMap_residueField_bijective_of_isIntegral {k A : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] [Algebra.IsIntegral k A] (p : Ideal A) [p.IsPrime] :
    Function.Bijective (algebraMap k p.ResidueField) := by
  have : Algebra.IsAlgebraic k p.ResidueField :=
    Algebra.IsAlgebraic.trans k (A ⧸ p) p.ResidueField
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

end Ideal

namespace TauCeti

/-- A prime `p` of an integral algebra `A` over an algebraically closed field `k` determines a
unique point of `A` with values in any `k`-algebra `Ω` that is a domain: the residue map
`A → κ(p)` followed by the identification `κ(p) ≃ k`
(`Ideal.algebraMap_residueField_bijective_of_isIntegral`), that is, the point
`TauCeti.ResidueField.PointData.toAlgHom` of this residue-field datum. The correspondence sends
a point to its kernel. For a test field `Ω` this identifies the geometric points over the base
used in the stalk computation for finite pushforward, Stacks Project, Lemma 59.55.3
(Tag 0959). The construction generalizes, and is modelled on, Mathlib's
`Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum` for `k`-points of finite split algebras. -/
noncomputable def algHomEquivPrimeSpectrumOfIsIntegral (k A Ω : Type*) [Field k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] [Algebra.IsIntegral k A] [CommRing Ω] [IsDomain Ω]
    [Algebra k Ω] :
    (A →ₐ[k] Ω) ≃ PrimeSpectrum A where
  toFun f := ⟨RingHom.ker (f : A →+* Ω), RingHom.ker_isPrime (f : A →+* Ω)⟩
  invFun p := ResidueField.PointData.toAlgHom ⟨p, (Algebra.ofId k Ω).comp
    (AlgEquiv.ofBijective (Algebra.ofId k _)
      (Ideal.algebraMap_residueField_bijective_of_isIntegral p.asIdeal)).symm.toAlgHom⟩
  left_inv f := by
    have : (RingHom.ker (f : A →+* Ω)).IsPrime := RingHom.ker_isPrime (f : A →+* Ω)
    refine AlgHom.ext fun a ↦ ?_
    set e := AlgEquiv.ofBijective (Algebra.ofId k (RingHom.ker (f : A →+* Ω)).ResidueField)
      (Ideal.algebraMap_residueField_bijective_of_isIntegral (RingHom.ker (f : A →+* Ω)))
    set c := e.symm (algebraMap A (RingHom.ker (f : A →+* Ω)).ResidueField a)
    -- `a` differs from the scalar `c` by an element of the kernel of `f`.
    have hc : a - algebraMap k A c ∈ RingHom.ker (f : A →+* Ω) := by
      rw [← Ideal.algebraMap_residueField_eq_zero, map_sub,
        ← IsScalarTower.algebraMap_apply, sub_eq_zero]
      exact (e.apply_symm_apply _).symm
    rw [RingHom.mem_ker, RingHom.coe_coe, map_sub, sub_eq_zero, AlgHom.commutes] at hc
    simp only [ResidueField.PointData.toAlgHom_apply, AlgHom.comp_apply, Algebra.ofId_apply]
    exact hc.symm
  right_inv p := PrimeSpectrum.ext (Ideal.ker_residueEmbedding_comp _ _)

variable {k A Ω : Type*} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
  [Algebra.IsIntegral k A] [CommRing Ω] [IsDomain Ω] [Algebra k Ω]

/-- The prime associated with a point of an integral algebra is its kernel. -/
@[simp]
theorem algHomEquivPrimeSpectrumOfIsIntegral_apply_asIdeal (f : A →ₐ[k] Ω) :
    (algHomEquivPrimeSpectrumOfIsIntegral k A Ω f).asIdeal = RingHom.ker (f : A →+* Ω) :=
  (rfl)

/-- The point associated with a prime `p` is the residue map `A → κ(p)` followed by the
identification `κ(p) ≃ k` and the structure map `k → Ω`. -/
@[simp]
theorem algHomEquivPrimeSpectrumOfIsIntegral_symm_apply (p : PrimeSpectrum A) (a : A) :
    (algHomEquivPrimeSpectrumOfIsIntegral k A Ω).symm p a =
      algebraMap k Ω ((AlgEquiv.ofBijective (Algebra.ofId k p.asIdeal.ResidueField)
        (Ideal.algebraMap_residueField_bijective_of_isIntegral p.asIdeal)).symm
          (algebraMap A p.asIdeal.ResidueField a)) := by
  simp only [algHomEquivPrimeSpectrumOfIsIntegral, Equiv.coe_fn_symm_mk,
    ResidueField.PointData.toAlgHom_apply, AlgHom.comp_apply, Algebra.ofId_apply,
    AlgEquiv.coe_toAlgHom]

/-- Precomposition of points acts on the corresponding primes by contraction. -/
@[simp]
theorem algHomEquivPrimeSpectrumOfIsIntegral_comp {B : Type*} [CommRing B] [Algebra k B]
    [Algebra.IsIntegral k B] (f : A →ₐ[k] B) (b : B →ₐ[k] Ω) :
    algHomEquivPrimeSpectrumOfIsIntegral k A Ω (b.comp f) =
      PrimeSpectrum.comap f.toRingHom (algHomEquivPrimeSpectrumOfIsIntegral k B Ω b) := by
  apply PrimeSpectrum.ext
  simp only [algHomEquivPrimeSpectrumOfIsIntegral_apply_asIdeal, PrimeSpectrum.comap_asIdeal,
    ← AlgHom.comap_ker, AlgHom.toRingHom_eq_coe]

/-- Changing the test algebra along a `k`-algebra map does not change the corresponding prime. -/
@[simp]
theorem algHomEquivPrimeSpectrumOfIsIntegral_comp_left {Ω' : Type*} [CommRing Ω'] [IsDomain Ω']
    [Algebra k Ω'] (g : Ω →ₐ[k] Ω') (f : A →ₐ[k] Ω) :
    algHomEquivPrimeSpectrumOfIsIntegral k A Ω' (g.comp f) =
      algHomEquivPrimeSpectrumOfIsIntegral k A Ω f := by
  rw [← Equiv.eq_symm_apply]
  conv_lhs => rw [← (algHomEquivPrimeSpectrumOfIsIntegral k A Ω).symm_apply_apply f]
  ext a
  simp only [AlgHom.comp_apply, algHomEquivPrimeSpectrumOfIsIntegral_symm_apply, AlgHom.commutes]

end TauCeti

namespace Ideal

/-- Over an algebraically closed field, an ideal of finite codimension in a commutative algebra
contains a finite product of kernels of characters, with repetitions. No finiteness of the algebra
is assumed. -/
theorem exists_multiset_prod_ker_le_of_finiteDimensional {k A : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] (I : Ideal A) [FiniteDimensional k (A ⧸ I)] :
    ∃ s : Multiset (A →ₐ[k] k),
      (s.map fun χ : A →ₐ[k] k ↦ RingHom.ker (χ : A →+* k)).prod ≤ I := by
  have : IsNoetherianRing (A ⧸ I) := isNoetherian_of_tower k inferInstance
  obtain ⟨s, hs⟩ := PrimeSpectrum.exists_primeSpectrum_prod_le (A ⧸ I) ⊥
  -- Every prime ideal `p` of `A / I` is the kernel of a character.
  let e := TauCeti.algHomEquivPrimeSpectrumOfIsIntegral k (A ⧸ I) k
  let ψ (p : PrimeSpectrum (A ⧸ I)) : A →ₐ[k] k := (e.symm p).comp (Ideal.Quotient.mkₐ k I)
  have hψ (p) : (RingHom.ker (ψ p : A →+* k)).map (Ideal.Quotient.mk I) = p.asIdeal := by
    have : RingHom.ker (ψ p : A →+* k) = p.asIdeal.comap (Ideal.Quotient.mk I) := by
      ext a
      rw [Ideal.mem_comap, ← congrArg PrimeSpectrum.asIdeal (e.apply_symm_apply p),
        TauCeti.algHomEquivPrimeSpectrumOfIsIntegral_apply_asIdeal]
      simp [ψ, RingHom.mem_ker]
    rw [this, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  refine ⟨s.map ψ, ?_⟩
  have hle : ((s.map ψ).map fun χ : A →ₐ[k] k ↦ RingHom.ker (χ : A →+* k)).prod.map
      (Ideal.Quotient.mk I) ≤ ⊥ := by
    rw [← Ideal.mapHom_apply, map_multiset_prod, Multiset.map_map, Multiset.map_map]
    simpa only [Function.comp_def, Ideal.mapHom_apply, hψ] using hs
  intro a ha
  exact Ideal.Quotient.eq_zero_iff_mem.1 (hle (Ideal.mem_map_of_mem _ ha))

end Ideal
