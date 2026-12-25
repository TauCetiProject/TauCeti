/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Charpoly
public import TauCeti.RepresentationTheory.SkinnerUrbanDatum.Basic
import TauCeti.Algebra.Polynomial.Degree.Map
import TauCeti.LinearAlgebra.Charpoly.Trace
import TauCeti.RepresentationTheory.Intertwining

/-!
# Local data of the Skinner–Urban lattice datum

Skinner and Urban's lattice construction (Skinner–Urban, §4.5) produces Galois extension classes
satisfying an ordinary local condition at a subgroup `D` of `G`, in the applications a
decomposition group at a place above `p`. Its input, besides a lattice datum
`TauCeti.IsSkinnerUrbanDatum c ν χ ρ σ I`, is a pair of `D`-stable free summands with free
quotients:

* `V⁺ ⊆ V`, a subrepresentation of the restriction of `ρ` to `D`, with quotient `V⁻ = V ⧸ V⁺`;
* `M⁺ ⊆ M`, a subrepresentation of the restriction of `σ` to `D`, with quotient `M⁻ = M ⧸ M⁺`;

such that for every `x` in the group algebra of `D` the characteristic polynomial of `x` on `M⁺`
has coefficients in `R` and is congruent modulo `I` to `Ch(V⁺, x) · (X - χ(x))`, where `χ(x)` is
the image of `x` under the algebra map extending `χ`. `TauCeti.IsSkinnerUrbanLocalDatum` records
this congruence.

Together with the congruences for all of `M`, the congruence for the plus parts gives the one for
the minus parts, with the companion character `χ' = ν χ⁻ᶜ` in place of `χ`:

* at the level of traces, the trace congruence `tr σ ≡ χ' + tr ρ + χ` of the lattice datum, in
  its form on the group algebra
  (`TauCeti.IsSkinnerUrbanDatum.exists_algebraMap_eq_trace_asAlgebraHom_and_sub_mem`), gives
  `tr(x | M⁻) ≡ tr(x | V⁻) + χ'(x)` modulo `I`
  (`TauCeti.IsSkinnerUrbanLocalDatum.exists_algebraMap_eq_trace_quotient_and_sub_mem`);
* at the level of characteristic polynomials, wherever the characteristic polynomial of `x` on
  `M` is congruent to `(X - χ'(x)) · Ch(V, x) · (X - χ(x))` modulo `I`, that of `x` on `M⁻` has
  coefficients in `R` and is congruent to `Ch(V⁻, x) · (X - χ'(x))`
  (`TauCeti.IsSkinnerUrbanLocalDatum.exists_map_eq_charpoly_quotient`). The proof divides by the
  monic characteristic polynomial of `M⁺` in `R[X]` and cancels the monic polynomial
  `Ch(V⁺, x) · (X - χ(x))` in `(R ⧸ I)[X]`.

The plus congruence also forces the rank of `M⁺` to be one more than that of `V⁺`
(`TauCeti.IsSkinnerUrbanLocalDatum.finrank_eq_add_one`).

The local data depend on the plus parts only up to equivalence of representations of `D`
(`TauCeti.IsSkinnerUrbanLocalDatum.congr`), so they transport along equivalences `ρ ≃ ρ'` and
`σ ≃ σ'` carrying the chosen plus parts onto each other
(`TauCeti.IsSkinnerUrbanLocalDatum.congr_of_map_eq`), as the lattice datum itself does along
`TauCeti.IsSkinnerUrbanDatum.congr`.

## Conventions

As in `TauCeti.RepresentationTheory.ResiduallyDisjoint`, the characteristic polynomial is Mathlib's
monic `det (X - f)`, and Skinner–Urban's congruence `Ch(M⁺, x, T) ≡ Ch(V⁺, x, T)(1 - T χ(x))` of
the reciprocal polynomials `det (1 - T f)` is read as the congruence of monic polynomials
`Ch(M⁺, x) ≡ Ch(V⁺, x) · (X - χ(x))`. Since the ranks of `M⁺` and `V⁺` are `d + 1` and `d`, the two
readings are equivalent: reversing a polynomial of degree `d + 1` commutes with reduction
modulo `I`.

An element `x` of `A[D]` acts on `M` through `A → R → S`. Skinner–Urban let `x` range over `R[D]`;
the projectors that their Lemma 4.1.3 produces lie in the group algebra over `A`
(`Representation.IsResiduallyDisjoint.exists_asAlgebraHom`), and over `A[D]` both sides of the
congruence are defined without base-changing `V⁺` to `R`.

Freeness and finiteness of `V⁺`, `V⁻`, `M⁺` and `M⁻` are typeclass assumptions, as is freeness of
`V` in `TauCeti.IsSkinnerUrbanDatum`.

## Main definitions

* `TauCeti.IsSkinnerUrbanLocalDatum`: the congruence of characteristic polynomials of the plus
  parts `M⁺` and `V⁺` at a subgroup `D`.

## Main results

* `TauCeti.IsSkinnerUrbanLocalDatum.exists_map_eq_charpoly_of`: the plus congruence at an element
  of `D`.
* `TauCeti.IsSkinnerUrbanLocalDatum.finrank_eq_add_one`: `M⁺` has rank one more than `V⁺`.
* `TauCeti.IsSkinnerUrbanLocalDatum.exists_monic_map_eq_charpoly`: the plus congruence with a
  monic lift of `Ch(M⁺, x)` to `R`.
* `TauCeti.IsSkinnerUrbanLocalDatum.exists_algebraMap_eq_trace_and_sub_mem`: the trace congruence
  of the plus parts.
* `TauCeti.IsSkinnerUrbanLocalDatum.exists_algebraMap_eq_trace_quotient_and_sub_mem`: the trace
  congruence of the minus parts.
* `TauCeti.IsSkinnerUrbanLocalDatum.exists_map_eq_charpoly_quotient`: the congruence of
  characteristic polynomials of the minus parts.
* `TauCeti.IsSkinnerUrbanLocalDatum.congr` and
  `TauCeti.IsSkinnerUrbanLocalDatum.congr_of_map_eq`: transport of local data along equivalences
  of the plus parts, and along equivalences of the representations matching the plus parts.

## References

* C. Skinner, E. Urban, *The Iwasawa main conjectures for GL₂*, Invent. Math. 195 (2014),
  §4.2.3 and §4.5.
* X. Wan, *The Iwasawa main conjecture for Hilbert modular forms*, Forum Math. Sigma 3 (2015),
  §9.2.1.
-/

public section

open Polynomial Representation

namespace TauCeti

section Local

variable {G : Type*} [Group G] {D : Subgroup G}
  {A R S : Type*} [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra R S]
  {V M : Type*} [AddCommGroup V] [Module A V] [AddCommGroup M] [Module S M]

/-- The **local data** of a Skinner–Urban lattice datum at a subgroup `D` of `G` (Skinner–Urban,
§4.5): for subrepresentations `V⁺` of the restriction of `ρ` to `D` and `M⁺` of the restriction of
`σ` to `D`, both free of finite rank, every `x ∈ A[D]` acts on `M⁺` with characteristic polynomial
the image of a polynomial `P` over `R` such that `P ≡ Ch(V⁺, x) · (X - χ(x))` modulo `I`. Here
`χ(x)` is the image of `x` under the algebra map `A[D] → A` extending `χ`, and `x` acts on the
`S`-module `M` through `A → R → S`. -/
structure IsSkinnerUrbanLocalDatum (χ : G →* Aˣ) (I : Ideal R) {ρ : Representation A G V}
    {σ : Representation S G M} (Vp : Subrepresentation (ρ.comp D.subtype))
    (Mp : Subrepresentation (σ.comp D.subtype)) [Module.Free A Vp.toSubmodule]
    [Module.Finite A Vp.toSubmodule] [Module.Free S Mp.toSubmodule]
    [Module.Finite S Mp.toSubmodule] : Prop where
  /-- Every `x ∈ A[D]` acts on `M⁺` with characteristic polynomial the image of a polynomial over
  `R` congruent to `Ch(V⁺, x) · (X - χ(x))` modulo `I`. -/
  exists_map_eq_charpoly (x : MonoidAlgebra A D) : ∃ P : R[X],
    P.map (algebraMap R S) = (Mp.toRepresentation.asAlgebraHom
      (MonoidAlgebra.mapRingHom D ((algebraMap R S).comp (algebraMap A R)) x)).charpoly ∧
    P.map (Ideal.Quotient.mk I) = ((Vp.toRepresentation.asAlgebraHom x).charpoly *
      (X - C (MonoidAlgebra.lift A A D ((Units.coeHom A).comp (χ.comp D.subtype)) x))).map
        (algebraMap A (R ⧸ I))

namespace IsSkinnerUrbanLocalDatum

variable {χ : G →* Aˣ} {I : Ideal R} {ρ : Representation A G V} {σ : Representation S G M}
  {Vp : Subrepresentation (ρ.comp D.subtype)} {Mp : Subrepresentation (σ.comp D.subtype)}
  [Module.Free A Vp.toSubmodule] [Module.Finite A Vp.toSubmodule] [Module.Free S Mp.toSubmodule]
  [Module.Finite S Mp.toSubmodule]

/-- **The plus congruence at an element of `D`**: `d ∈ D` acts on `M⁺` with characteristic
polynomial the image of a polynomial over `R` congruent to `Ch(V⁺, d) · (X - χ(d))` modulo `I`. -/
theorem exists_map_eq_charpoly_of (hl : IsSkinnerUrbanLocalDatum χ I Vp Mp) (d : D) :
    ∃ P : R[X], P.map (algebraMap R S) = (Mp.toRepresentation d).charpoly ∧
      P.map (Ideal.Quotient.mk I) =
        ((Vp.toRepresentation d).charpoly * (X - C (χ d : A))).map (algebraMap A (R ⧸ I)) := by
  simpa [MonoidAlgebra.lift_single] using hl.exists_map_eq_charpoly (MonoidAlgebra.of A D d)

/-- **The plus congruence with a monic lift**: the polynomial over `R` lifting `Ch(M⁺, x)` is monic,
since `R → S` is injective. -/
theorem exists_monic_map_eq_charpoly (hl : IsSkinnerUrbanLocalDatum χ I Vp Mp)
    (hRS : Function.Injective (algebraMap R S)) (x : MonoidAlgebra A D) :
    ∃ P : R[X], P.Monic ∧ P.map (algebraMap R S) = (Mp.toRepresentation.asAlgebraHom
        (MonoidAlgebra.mapRingHom D ((algebraMap R S).comp (algebraMap A R)) x)).charpoly ∧
      P.map (Ideal.Quotient.mk I) = ((Vp.toRepresentation.asAlgebraHom x).charpoly *
        (X - C (MonoidAlgebra.lift A A D ((Units.coeHom A).comp (χ.comp D.subtype)) x))).map
          (algebraMap A (R ⧸ I)) :=
  let ⟨P, hPS, hPI⟩ := hl.exists_map_eq_charpoly x
  ⟨P, monic_of_injective hRS (hPS ▸ LinearMap.charpoly_monic _), hPS, hPI⟩

/-- The right-hand side `Ch(V⁺, x) · (X - χ(x))` of the plus congruence is monic. -/
private theorem monic_charpoly_mul_X_sub_C {W : Type*} [AddCommGroup W] [Module A W]
    [Module.Free A W] [Module.Finite A W] (f : W →ₗ[A] W) (a : A) :
    (f.charpoly * (X - C a)).Monic :=
  (LinearMap.charpoly_monic f).mul (monic_X_sub_C a)

/-- **The rank of `M⁺` is one more than that of `V⁺`.** The monic polynomials `Ch(M⁺, x)` and
`Ch(V⁺, x) · (X - χ(x))` are congruent modulo the proper ideal `I`, so they have the same degree. -/
theorem finrank_eq_add_one (hl : IsSkinnerUrbanLocalDatum χ I Vp Mp)
    (hRS : Function.Injective (algebraMap R S)) (hI : I ≠ ⊤) :
    Module.finrank S Mp.toSubmodule = Module.finrank A Vp.toSubmodule + 1 := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have : Nontrivial A := (algebraMap A (R ⧸ I)).domain_nontrivial
  have : Nontrivial R := (Ideal.Quotient.mk I).domain_nontrivial
  have : Nontrivial S := hRS.nontrivial
  obtain ⟨P, hP, hPS, hPI⟩ := hl.exists_monic_map_eq_charpoly hRS 0
  have hdeg := hP.natDegree_eq_of_map_eq (monic_charpoly_mul_X_sub_C _ _) hPI
  have hPdeg := congrArg natDegree hPS
  simp only [natDegree_map_eq_of_injective hRS, LinearMap.charpoly_natDegree] at hPdeg
  simpa only [hPdeg, (LinearMap.charpoly_monic _).natDegree_mul (monic_X_sub_C _),
    natDegree_X_sub_C, LinearMap.charpoly_natDegree] using hdeg

/-- **The trace congruence of the plus parts**: the trace of `x ∈ A[D]` on `M⁺` lies in `R` and is
congruent to `tr(x | V⁺) + χ(x)` modulo `I`. -/
theorem exists_algebraMap_eq_trace_and_sub_mem (hl : IsSkinnerUrbanLocalDatum χ I Vp Mp)
    (hRS : Function.Injective (algebraMap R S)) (x : MonoidAlgebra A D) :
    ∃ t : R, algebraMap R S t = LinearMap.trace S Mp.toSubmodule (Mp.toRepresentation.asAlgebraHom
        (MonoidAlgebra.mapRingHom D ((algebraMap R S).comp (algebraMap A R)) x)) ∧
      t - algebraMap A R (LinearMap.trace A Vp.toSubmodule (Vp.toRepresentation.asAlgebraHom x) +
        MonoidAlgebra.lift A A D ((Units.coeHom A).comp (χ.comp D.subtype)) x) ∈ I := by
  obtain ⟨P, hP, hPS, hPI⟩ := hl.exists_monic_map_eq_charpoly hRS x
  refine ⟨-P.nextCoeff, ?_, ?_⟩
  · rw [LinearMap.trace_eq_neg_charpoly_nextCoeff, ← hPS, nextCoeff_map hRS, map_neg]
  convert I.neg_mem (Ideal.Quotient.eq.1 <| (hP.map_nextCoeff_eq_of_map_eq
    (monic_charpoly_mul_X_sub_C _ _) hPI).trans (Ideal.Quotient.mk_algebraMap _ _ _).symm) using 1
  simp only [LinearMap.trace_eq_neg_charpoly_nextCoeff,
    (LinearMap.charpoly_monic _).nextCoeff_mul (monic_X_sub_C _), nextCoeff_X_sub_C, map_add,
    map_neg]
  ring

section Transport

variable {V' M' : Type*} [AddCommGroup V'] [Module A V'] [AddCommGroup M'] [Module S M']
  {ρ' : Representation A G V'} {σ' : Representation S G M'}
  {Vp' : Subrepresentation (ρ'.comp D.subtype)} {Mp' : Subrepresentation (σ'.comp D.subtype)}
  [Module.Free A Vp'.toSubmodule] [Module.Finite A Vp'.toSubmodule]
  [Module.Free S Mp'.toSubmodule] [Module.Finite S Mp'.toSubmodule]

/-- **Transport of local data along equivalences of the plus parts**: the congruence only involves
the representations of `D` on `V⁺` and `M⁺`, so it holds for any plus parts `V'⁺ ≃ V⁺` and
`M'⁺ ≃ M⁺` equivalent to them as representations of `D`, with the same `χ` and `I`. -/
theorem congr (hl : IsSkinnerUrbanLocalDatum χ I Vp Mp)
    (e : Vp.toRepresentation.Equiv Vp'.toRepresentation)
    (f : Mp.toRepresentation.Equiv Mp'.toRepresentation) :
    IsSkinnerUrbanLocalDatum χ I Vp' Mp' where
  exists_map_eq_charpoly x := by
    rw [← e.charpoly_asAlgebraHom_eq, ← f.charpoly_asAlgebraHom_eq]
    exact hl.exists_map_eq_charpoly x

/-- **Transport of local data along equivalences of the representations** `ρ ≃ ρ'` and `σ ≃ σ'`
of `D` carrying the chosen plus parts `V⁺` and `M⁺` onto `V'⁺` and `M'⁺`. Equivalences of the
representations of `G` apply through `Representation.Equiv.res`. Together with
`TauCeti.IsSkinnerUrbanDatum.congr` this transports a lattice datum with its local data, and with
them their trace and characteristic-polynomial congruences. -/
theorem congr_of_map_eq (hl : IsSkinnerUrbanLocalDatum χ I Vp Mp)
    (e : Representation.Equiv (ρ.comp D.subtype) (ρ'.comp D.subtype))
    (f : Representation.Equiv (σ.comp D.subtype) (σ'.comp D.subtype))
    (hV : Vp.toSubmodule.map e.toLinearEquiv.toLinearMap = Vp'.toSubmodule)
    (hM : Mp.toSubmodule.map f.toLinearEquiv.toLinearMap = Mp'.toSubmodule) :
    IsSkinnerUrbanLocalDatum χ I Vp' Mp' :=
  hl.congr (e.ofSubrepresentations Vp Vp' hV) (f.ofSubrepresentations Mp Mp' hM)

end Transport

section Minus

variable [Module.Free A (V ⧸ Vp.toSubmodule)] [Module.Free S (M ⧸ Mp.toSubmodule)]

/-- **The congruence of characteristic polynomials of the minus parts.** Let `x ∈ A[D]` act on `M`
with characteristic polynomial the image of a polynomial over `R` congruent modulo `I` to
`(X - ψ(x)) · Ch(V, x) · (X - χ(x))`, for a character `ψ` (in the lattice datum, the companion
`χ' = ν χ⁻ᶜ`). Then `x` acts on `M⁻ = M ⧸ M⁺` with characteristic polynomial the image of a
polynomial over `R` congruent to `Ch(V⁻, x) · (X - ψ(x))` modulo `I`, where `V⁻ = V ⧸ V⁺`. -/
theorem exists_map_eq_charpoly_quotient (hl : IsSkinnerUrbanLocalDatum χ I Vp Mp)
    (hRS : Function.Injective (algebraMap R S)) [Module.Free A V] [Module.Finite A V]
    [Module.Free S M] [Module.Finite S M] {ψ : G →* Aˣ} {x : MonoidAlgebra A D}
    (hx : ∃ P : R[X], P.map (algebraMap R S) = (Representation.asAlgebraHom (σ.comp D.subtype)
        (MonoidAlgebra.mapRingHom D ((algebraMap R S).comp (algebraMap A R)) x)).charpoly ∧
      P.map (Ideal.Quotient.mk I) =
        ((X - C (MonoidAlgebra.lift A A D ((Units.coeHom A).comp (ψ.comp D.subtype)) x)) *
          (Representation.asAlgebraHom (ρ.comp D.subtype) x).charpoly *
          (X - C (MonoidAlgebra.lift A A D ((Units.coeHom A).comp (χ.comp D.subtype)) x))).map
            (algebraMap A (R ⧸ I))) :
    ∃ Q : R[X], Q.map (algebraMap R S) = (Mp.quotient.asAlgebraHom
        (MonoidAlgebra.mapRingHom D ((algebraMap R S).comp (algebraMap A R)) x)).charpoly ∧
      Q.map (Ideal.Quotient.mk I) = ((Vp.quotient.asAlgebraHom x).charpoly *
        (X - C (MonoidAlgebra.lift A A D ((Units.coeHom A).comp (ψ.comp D.subtype)) x))).map
          (algebraMap A (R ⧸ I)) := by
  obtain ⟨P, hPS, hPI⟩ := hx
  obtain ⟨Pp, hPp, hPpS, hPpI⟩ := hl.exists_monic_map_eq_charpoly hRS x
  -- `Ch(M⁺, x)` divides `Ch(M, x)` in `S[X]`, hence its lift `Pp` divides `P` in `R[X]`.
  obtain ⟨Q, rfl⟩ : Pp ∣ P := by
    refine (map_dvd_map _ hRS hPp).1 ⟨(Mp.quotient.asAlgebraHom
      (MonoidAlgebra.mapRingHom D ((algebraMap R S).comp (algebraMap A R)) x)).charpoly, ?_⟩
    rw [hPS, hPpS, Mp.charpoly_asAlgebraHom_eq_mul_quotient]
  refine ⟨Q, ?_, ?_⟩
  · refine (hPp.map (algebraMap R S)).isRegular.left ?_
    dsimp only
    rw [← Polynomial.map_mul, hPS, Mp.charpoly_asAlgebraHom_eq_mul_quotient, hPpS]
  · -- Cancel the monic polynomial `Pp ≡ Ch(V⁺, x) · (X - χ(x))` in `(R ⧸ I)[X]`.
    refine (hPp.map (Ideal.Quotient.mk I)).isRegular.left ?_
    dsimp only
    rw [← Polynomial.map_mul, hPI, Vp.charpoly_asAlgebraHom_eq_mul_quotient, hPpI,
      ← Polynomial.map_mul]
    congr 1
    ring

end Minus

end IsSkinnerUrbanLocalDatum

end Local

section Minus

variable {H : Type*} [Group H] {G : Subgroup H} [G.Normal] {D : Subgroup G}
  {A R S : Type*} [CommRing A] [IsLocalRing A] [CommRing R] [CommRing S] [Algebra A R]
  [Algebra R S]
  {V M : Type*} [AddCommGroup V] [Module A V] [Module.Free A V] [Module.Finite A V]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
  {c : H} {ν : H →* Aˣ} {χ : G →* Aˣ} {ρ : Representation A G V} {σ : Representation S G M}
  {I : Ideal R} {Vp : Subrepresentation (ρ.comp D.subtype)}
  {Mp : Subrepresentation (σ.comp D.subtype)}
  [Module.Free A Vp.toSubmodule] [Module.Finite A Vp.toSubmodule] [Module.Free S Mp.toSubmodule]
  [Module.Finite S Mp.toSubmodule] [Module.Free A (V ⧸ Vp.toSubmodule)]
  [Module.Free S (M ⧸ Mp.toSubmodule)]

/-- **The trace congruence of the minus parts.** For a lattice datum with local data at `D`, the
trace of `x ∈ A[D]` on `M⁻ = M ⧸ M⁺` lies in `R` and is congruent to `tr(x | V⁻) + χ'(x)` modulo
`I`, where `V⁻ = V ⧸ V⁺` and `χ' = ν χ⁻ᶜ` is the companion character. -/
theorem IsSkinnerUrbanLocalDatum.exists_algebraMap_eq_trace_quotient_and_sub_mem
    (h : IsSkinnerUrbanDatum c ν χ ρ σ I) (hl : IsSkinnerUrbanLocalDatum χ I Vp Mp)
    (x : MonoidAlgebra A D) :
    ∃ t : R, algebraMap R S t = LinearMap.trace S (M ⧸ Mp.toSubmodule) (Mp.quotient.asAlgebraHom
        (MonoidAlgebra.mapRingHom D ((algebraMap R S).comp (algebraMap A R)) x)) ∧
      t - algebraMap A R (LinearMap.trace A (V ⧸ Vp.toSubmodule) (Vp.quotient.asAlgebraHom x) +
        MonoidAlgebra.lift A A D
          ((Units.coeHom A).comp ((companionCharacter c ν χ).comp D.subtype)) x) ∈ I := by
  obtain ⟨e⟩ := h.nonempty_linearEquiv
  have := Module.Finite.equiv e.symm
  obtain ⟨t, ht, htI⟩ := h.exists_algebraMap_eq_trace_asAlgebraHom_and_sub_mem D.subtype x
  obtain ⟨u, hu, huI⟩ := hl.exists_algebraMap_eq_trace_and_sub_mem h.algebraMap_injective x
  refine ⟨t - u, ?_, ?_⟩
  · rw [map_sub, ht, hu, Mp.trace_asAlgebraHom_eq_add_quotient, add_sub_cancel_left]
  · convert I.sub_mem htI huI using 1
    rw [Vp.trace_asAlgebraHom_eq_add_quotient]
    simp only [map_add]
    ring

end Minus

end TauCeti
