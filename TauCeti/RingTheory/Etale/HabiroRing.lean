/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.FrobeniusLift
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Map
public import TauCeti.RingTheory.Polynomial.Cyclotomic.PadicHabiroRing
import TauCeti.Algebra.Algebra.Hom
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Naturality
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Injective
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.LocalDetection
import TauCeti.RingTheory.Smooth.Epi

/-!
# The arithmetic Habiro ring of an étale `ℤ`-algebra

Let `R` be a formally étale `ℤ`-algebra, such as `𝓞_K[1/Δ]` for a number field `K` whose
discriminant divides `Δ`. For a positive integer `m` let `A_m(R) = R[X]/(Φ_m)`, with root `ζ_m`. An
element of the **arithmetic Habiro ring** `H_R` is a family `(f_m)_{m ≥ 1}` of power series
`f_m ∈ A_m(R)⟦x⟧`, where `x` stands for `q - ζ_m`, which satisfies for every prime `p` and every
`m ≥ 1` the gluing equation

`f_m(x + ζ_{pm} - ζ_m) = φ_p(f_{pm}(x))` in `A_{pm}(R̂_p)⟦x⟧`.

Here `R̂_p` is the `p`-adic completion of `R`, and `φ_p` is its unique Frobenius lift
`TauCeti.DeltaRing.IsFrobeniusLift.completedEtaleFrobenius`, extended to `A_{pm}(R̂_p)` by fixing
the root. The left side is the convergent re-expansion `TauCeti.cyclotomicReexpand`. The Frobenius
is on the side of the larger order: `f_m` is re-expanded without a twist.

The equations are imposed at all primes. At a prime that is invertible in `R` the completion is
zero and the equation is empty
(`TauCeti.mem_arithmeticHabiroRing_iff_forall_prime_not_isUnit`), so for `R = 𝓞_K[1/Δ]` only the
primes not dividing `Δ` matter (`TauCeti.mem_arithmeticHabiroRing_iff_of_isUnit`).

At a single prime `p` the equations are those of `TauCeti.padicHabiroRing p φ_p`, over `R̂_p`. When
`R` is étale over `ℤ`, `φ_p` is bijective. Then the components of order prime to `p` determine the
image of a family over `R̂_p` in all orders (`TauCeti.arithmeticHabiroRing.toLocal_eq_toLocal_iff`),
and the Frobenius can be removed from the equations
(`TauCeti.mem_arithmeticHabiroRing_iff_padicTwist_mem_padicHabiroRing`). So a family belongs to
`H_R` exactly when for every `p` its twisted image over `R̂_p` is the Taylor family of an element of
the completion of `R̂_p[q]` at all cyclotomic polynomials
(`TauCeti.mem_arithmeticHabiroRing_iff_exists_taylorAt_eq_padicTwist`).

Constant families do not give `H_R` the structure of an `R`-algebra in general: the family with all
components `a` belongs to `H_R` exactly when every `φ_p` fixes the image of `a`
(`TauCeti.algebraMap_mem_arithmeticHabiroRing_iff`), so they do precisely when every `φ_p` fixes the
image of `R`. If a ring `A` is epi over `ℤ`, such as a localization of `ℤ`, and `R` is an
`A`-algebra, then the constant families from `A` belong to `H_R` and make it an `A`-algebra
(`TauCeti.arithmeticHabiroRing.constAlgebra`). Write `A[q]^ℕ` for the completion of `A[q]` at all
cyclotomic polynomials; for `A = ℤ` it is the classical Habiro ring. Taylor expansion at the roots
`ζ_m` is then a ring homomorphism `A[q]^ℕ → H_R`
(`TauCeti.arithmeticHabiroRing.ofCycloCompletion`).

If `R` itself is epi over `ℤ`, for instance `R = ℤ[1/Δ]`, then every `φ_p` is the identity, and
Taylor expansion is an isomorphism `R[q]^ℕ ≃ H_R`
(`TauCeti.arithmeticHabiroRing.cycloCompletionEquiv`). For injectivity one uses that `R` is
torsion-free. For surjectivity, a family in `H_R` is over each `R̂_p` the Taylor family of an
element of `R̂_p[q]^ℕ`, and these elements glue, because the image of the Taylor map is cut out by
divisibility conditions, which can be tested in the `R̂_p`. The coefficients are localized before
completing: `ℤ[1/Δ][q]^ℕ` is in general not the localization `ℤ[q]^ℕ[1/Δ]`.

## Main definitions

* `TauCeti.arithmeticHabiroRing R`: the arithmetic Habiro ring `H_R`, a subring of
  `TauCeti.TaylorProduct R`.
* `TauCeti.arithmeticHabiroRing.taylor m`: the component `H_R →+* A_m(R)⟦x⟧`.
* `TauCeti.arithmeticHabiroRing.constAlgebra R A`: the `A`-algebra structure on `H_R` given by the
  constant families, for `A` epi over `ℤ`.
* `TauCeti.arithmeticHabiroRing.toPadic R p`, `TauCeti.arithmeticHabiroRing.toLocal R p`: the image
  of `H_R` in the families over `R̂_p` glued along `φ_p`, and its components of order prime to `p`.
* `TauCeti.arithmeticHabiroRing.map g`: the ring homomorphism `H_R →+* H_S` induced by
  `g : R →+* S`.
* `TauCeti.arithmeticHabiroRing.ofCycloCompletion R A`: Taylor expansion `A[q]^ℕ →+* H_R`, for `A`
  epi over `ℤ`.
* `TauCeti.arithmeticHabiroRing.cycloCompletionEquiv R`: Taylor expansion as an isomorphism
  `R[q]^ℕ ≃+* H_R`, for `R` epi over `ℤ`.
* `TauCeti.arithmeticHabiroRing.q R`: the element `q` of `H_R`, with component `ζ_m + x` in order
  `m`.

## Main results

* `TauCeti.mem_arithmeticHabiroRing_iff`: membership is the system of gluing equations.
* `TauCeti.mem_arithmeticHabiroRing_iff_forall_prime_not_isUnit`,
  `TauCeti.mem_arithmeticHabiroRing_iff_of_isUnit`: primes invertible in `R` can be left out.
* `TauCeti.mem_arithmeticHabiroRing_iff_padicTwist_mem_padicHabiroRing`: for `R` étale over `ℤ`,
  the Frobenius can be removed from the gluing equations at `p` by applying `φ_p ^ v_p(m)` to the
  component of order `m`.
* `TauCeti.mem_arithmeticHabiroRing_iff_exists_taylorAt_eq_padicTwist`: for `R` étale over `ℤ`, the
  elements of `H_R` are the families whose twisted images over all `R̂_p` are Taylor families.
* `TauCeti.constants_mem_arithmeticHabiroRing_iff`: the families of constants in `H_R`, where the
  constant may depend on the order.
* `TauCeti.algebraMap_mem_arithmeticHabiroRing_iff`: the constant families in `H_R`.
* `TauCeti.taylorAt_mem_arithmeticHabiroRing`: Taylor families of elements of a cyclotomic
  completion of `A[q]` belong to `H_R` if the constant families from `A` do.
* `TauCeti.mem_arithmeticHabiroRing_iff_exists_taylorAt`: for `R` epi over `ℤ`, the elements of
  `H_R` are the Taylor families of the elements of `R[q]^ℕ`.
* `TauCeti.arithmeticHabiroRing.ext`: an element of `H_R` is determined by its components.
* `TauCeti.arithmeticHabiroRing.map_ofCycloCompletion`,
  `TauCeti.arithmeticHabiroRing.ofCycloCompletion_map`: naturality of the map `A[q]^ℕ →+* H_R` in
  `R` and in `A`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2 (2025), §1.3–1.4, Definition 1.1 and (13)–(15), pp. 5–7, and Proposition 5.3,
  p. 65.
-/

public section

open Polynomial Ideal

namespace TauCeti

open DeltaRing

variable (R : Type*) [CommRing R] [Algebra.FormallyEtale ℤ R]

/-- The **arithmetic Habiro ring** `H_R` of a formally étale `ℤ`-algebra `R`: the subring of the
families `(f_m)` in `∏_m A_m(R)⟦x⟧` such that for every prime `p` and every edge `m → n = p * m` the
re-expansion of `f_m` around `ζ_n` over the `p`-adic completion of `R` is the image of `f_n` under
the Frobenius lift of that completion. See `mem_arithmeticHabiroRing_iff`. -/
noncomputable def arithmeticHabiroRing : Subring (TaylorProduct R) :=
  ⨅ (p : ℕ) (_ : Fact p.Prime),
    (padicHabiroRing p (isFrobeniusLift_id_int.completedEtaleFrobenius (p := p) R)).comap
      (TaylorProduct.map (algebraMap R _))

variable {R}

/-- A family belongs to the arithmetic Habiro ring exactly when for every prime `p` its image over
the `p`-adic completion of `R` is glued along the Frobenius of that completion. -/
theorem mem_arithmeticHabiroRing_iff_map_mem_padicHabiroRing {f : TaylorProduct R} :
    f ∈ arithmeticHabiroRing R ↔ ∀ (p : ℕ) [Fact p.Prime],
      TaylorProduct.map (algebraMap R (AdicCompletion (span {(p : R)}) R)) f ∈
        padicHabiroRing p (isFrobeniusLift_id_int.completedEtaleFrobenius R) := by
  simp only [arithmeticHabiroRing, Subring.mem_iInf, Subring.mem_comap]

/-- **The gluing equations.** A family belongs to the arithmetic Habiro ring exactly when for every
prime `p` and every edge `m → n = p * m` the re-expansion of its component of order `m` is the
Frobenius twist of its component of order `n`, over the `p`-adic completion of `R`. -/
theorem mem_arithmeticHabiroRing_iff {f : TaylorProduct R} :
    f ∈ arithmeticHabiroRing R ↔ ∀ (p : ℕ) [Fact p.Prime] ⦃m n : ℕ+⦄ (h : (n : ℕ) = p * m),
      cyclotomicReexpand (AdicCompletion (span {(p : R)}) R) p h
          (TaylorProduct.map (algebraMap R _) f m) =
        TaylorProduct.map (isFrobeniusLift_id_int.completedEtaleFrobenius R)
          (TaylorProduct.map (algebraMap R (AdicCompletion (span {(p : R)}) R)) f) n := by
  simp only [mem_arithmeticHabiroRing_iff_map_mem_padicHabiroRing, mem_padicHabiroRing_iff]

omit [Algebra.FormallyEtale ℤ R] in
/-- If `p` is invertible in `R`, the `p`-adic completion of `R` is zero, and with it the ring
`A_n(R̂_p)⟦x⟧` in which the gluing equations at `p` are stated. -/
theorem subsingleton_powerSeries_adjoinRoot_cyclotomic_adicCompletion {p : ℕ}
    (hu : IsUnit (p : R)) (n : ℕ) :
    Subsingleton (PowerSeries (AdjoinRoot (cyclotomic n (AdicCompletion (span {(p : R)}) R)))) :=
  have : Subsingleton (AdicCompletion (span {(p : R)}) R) :=
    subsingleton_adicCompletion_iff.mpr (span_singleton_eq_top.mpr hu)
  Module.subsingleton (AdicCompletion (span {(p : R)}) R) _

/-- A prime `p` that is invertible in `R` imposes no gluing condition, as the `p`-adic completion of
`R` is then zero. -/
theorem mem_arithmeticHabiroRing_iff_forall_prime_not_isUnit {f : TaylorProduct R} :
    f ∈ arithmeticHabiroRing R ↔ ∀ (p : ℕ) [Fact p.Prime] ⦃m n : ℕ+⦄ (h : (n : ℕ) = p * m),
      ¬IsUnit (p : R) →
      cyclotomicReexpand (AdicCompletion (span {(p : R)}) R) p h
          (TaylorProduct.map (algebraMap R _) f m) =
        TaylorProduct.map (isFrobeniusLift_id_int.completedEtaleFrobenius R)
          (TaylorProduct.map (algebraMap R (AdicCompletion (span {(p : R)}) R)) f) n := by
  refine mem_arithmeticHabiroRing_iff.trans
    ⟨fun hf p _ m n h _ ↦ hf p h, fun hf p _ m n h ↦ ?_⟩
  by_cases hu : IsUnit (p : R)
  · have := subsingleton_powerSeries_adjoinRoot_cyclotomic_adicCompletion hu n
    exact Subsingleton.elim _ _
  · exact hf p h hu

/-- If an integer `Δ` is invertible in `R`, only the gluing equations at the primes that do not
divide `Δ` matter. -/
theorem mem_arithmeticHabiroRing_iff_of_isUnit {Δ : ℤ} (hΔ : IsUnit (Δ : R))
    {f : TaylorProduct R} :
    f ∈ arithmeticHabiroRing R ↔ ∀ (p : ℕ) [Fact p.Prime] ⦃m n : ℕ+⦄ (h : (n : ℕ) = p * m),
      ¬(p : ℤ) ∣ Δ →
      cyclotomicReexpand (AdicCompletion (span {(p : R)}) R) p h
          (TaylorProduct.map (algebraMap R _) f m) =
        TaylorProduct.map (isFrobeniusLift_id_int.completedEtaleFrobenius R)
          (TaylorProduct.map (algebraMap R (AdicCompletion (span {(p : R)}) R)) f) n := by
  refine ⟨fun hf p _ m n h _ ↦ mem_arithmeticHabiroRing_iff.mp hf p h, fun hf ↦
    mem_arithmeticHabiroRing_iff_forall_prime_not_isUnit.mpr fun p _ m n h hu ↦
      hf p h fun hp ↦ hu ?_⟩
  simpa using isUnit_of_dvd_unit (map_dvd (Int.castRingHom R) hp) hΔ

/-- **Untwisted gluing.** Let `R` be étale over `ℤ`. A family belongs to the arithmetic Habiro ring
exactly when for every prime `p`, over the `p`-adic completion of `R` with its Frobenius `φ_p`, the
family with component `φ_p ^ v_p(m) (f_m)` in order `m` satisfies the gluing equations at `p`
without Frobenius. -/
theorem mem_arithmeticHabiroRing_iff_padicTwist_mem_padicHabiroRing {R : Type*} [CommRing R]
    [Algebra.Etale ℤ R] {f : TaylorProduct R} :
    f ∈ arithmeticHabiroRing R ↔ ∀ (p : ℕ) [Fact p.Prime],
      TaylorProduct.padicTwist p (isFrobeniusLift_id_int.completedEtaleFrobenius R)
          (TaylorProduct.map (algebraMap R (AdicCompletion (span {(p : R)}) R)) f) ∈
        padicHabiroRing p (RingHom.id _) :=
  mem_arithmeticHabiroRing_iff_map_mem_padicHabiroRing.trans <| forall₂_congr fun p _ ↦
    (padicTwist_mem_padicHabiroRing_iff
      (IsFrobeniusLift.completedEtaleFrobenius_bijective_of_etale_int p R).injective).symm

/-- **Local characterization.** Let `R` be étale over `ℤ`. A family belongs to the arithmetic Habiro
ring exactly when for every prime `p`, over the `p`-adic completion `R̂_p` of `R` with its Frobenius
`φ_p`, the family with component `φ_p ^ v_p(m) (f_m)` in order `m` consists of the Taylor expansions
at the roots `ζ_m` of an element of the completion of `R̂_p[q]` at all cyclotomic polynomials. -/
theorem mem_arithmeticHabiroRing_iff_exists_taylorAt_eq_padicTwist {R : Type*} [CommRing R]
    [Algebra.Etale ℤ R] {f : TaylorProduct R} :
    f ∈ arithmeticHabiroRing R ↔ ∀ (p : ℕ) [Fact p.Prime],
      ∃ x : CycloCompletion (AdicCompletion (span {(p : R)}) R) {n | 0 < n},
        ∀ m : ℕ+, CycloCompletion.taylorAt m.pos _ (aeval_root_cyclotomic _ _ m) x =
          TaylorProduct.padicTwist p (isFrobeniusLift_id_int.completedEtaleFrobenius R)
            (TaylorProduct.map (algebraMap R (AdicCompletion (span {(p : R)}) R)) f) m := by
  simp only [mem_arithmeticHabiroRing_iff_padicTwist_mem_padicHabiroRing,
    mem_padicHabiroRing_id_iff_exists_taylorAt]

/-- **Functoriality in the coefficients.** A ring homomorphism `g : R →+* S` between formally étale
`ℤ`-algebras, applied to all coefficients, carries the arithmetic Habiro ring of `R` into that of
`S`. -/
theorem map_mem_arithmeticHabiroRing {S : Type*} [CommRing S] [Algebra.FormallyEtale ℤ S]
    (g : R →+* S) {f : TaylorProduct R} (hf : f ∈ arithmeticHabiroRing R) :
    TaylorProduct.map g f ∈ arithmeticHabiroRing S := by
  rw [mem_arithmeticHabiroRing_iff_map_mem_padicHabiroRing] at hf ⊢
  intro p hp
  have hG := AdicCompletion.mapₐ_comp_algebraMap g.toIntAlgHom (span_natCast_le_comap (n := p))
  simpa only [TaylorProduct.map_map, hG, RingHom.toIntAlgHom_toRingHom] using
    map_mem_padicHabiroRing (isFrobeniusLift_id_int.completedEtaleFrobenius_comp_mapₐ g.toIntAlgHom
      span_natCast_le_comap) (hf p)

/-- **Families of constants.** The family with the constant component `a m` in each order `m`
satisfies the gluing equations exactly when for every prime `p` and every edge `m → n = p * m` the
completed Frobenius at `p` sends `a n` to `a m`. -/
theorem constants_mem_arithmeticHabiroRing_iff {a : ℕ+ → R} :
    TaylorProduct.constants R a ∈ arithmeticHabiroRing R ↔
      ∀ (p : ℕ) [Fact p.Prime] ⦃m n : ℕ+⦄, (n : ℕ) = p * m →
        isFrobeniusLift_id_int.completedEtaleFrobenius (p := p) R (algebraMap R _ (a n)) =
          algebraMap R _ (a m) := by
  rw [mem_arithmeticHabiroRing_iff]
  refine forall₂_congr fun p hp ↦ forall₃_congr fun m n hmn ↦ ?_
  simp only [TaylorProduct.map_constants, TaylorProduct.constants_apply, Function.comp_apply,
    AlgHom.commutes]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  -- Compare the reduced coordinates of degree zero at the order `n`.
  have key (x : AdicCompletion (span {(p : R)}) R) := TaylorProduct.coord_algebraMap n 0 0 x
  simp only [TaylorProduct.coord_apply, Pi.algebraMap_apply, and_self, ite_true] at key
  have := congr((AdjoinRoot.isAdjoinRootMonic _ (cyclotomic.monic (n : ℕ) _)).coeff
    (PowerSeries.coeff 0 $h) 0)
  rwa [key, key, eq_comm] at this

/-- **Constant families.** The constant family of `a : R` satisfies the gluing equations exactly
when every completed Frobenius fixes `a`. So `R` does not embed into its arithmetic Habiro ring by
constant families in general. -/
theorem algebraMap_mem_arithmeticHabiroRing_iff {a : R} :
    algebraMap R (TaylorProduct R) a ∈ arithmeticHabiroRing R ↔ ∀ (p : ℕ) [Fact p.Prime],
      isFrobeniusLift_id_int.completedEtaleFrobenius (p := p) R (algebraMap R _ a) =
        algebraMap R _ a := by
  rw [← TaylorProduct.constants_const, constants_mem_arithmeticHabiroRing_iff]
  exact forall₂_congr fun p hp ↦
    ⟨fun h ↦ h (m := 1) (n := ⟨p, hp.out.pos⟩) (by simp), fun h _ _ _ ↦ h⟩

/-- If the constant family of `a : R` satisfies the gluing equations, then `a ^ p ≡ a` modulo `p`
for every prime `p`. -/
theorem pow_sub_self_mem_of_algebraMap_mem_arithmeticHabiroRing {a : R}
    (ha : algebraMap R (TaylorProduct R) a ∈ arithmeticHabiroRing R) (p : ℕ) [Fact p.Prime] :
    a ^ p - a ∈ span {(p : R)} := by
  have h := (isFrobeniusLift_id_int.isFrobeniusLift_completedEtaleFrobenius (p := p) R).dvd_sub_pow
    (algebraMap R _ a)
  rw [algebraMap_mem_arithmeticHabiroRing_iff.mp ha p, ← map_pow, ← map_sub] at h
  rw [← neg_sub, neg_mem_iff, mem_span_singleton, ← pow_one (p : R),
    ← AdicCompletion.natCast_pow_dvd_algebraMap_iff, pow_one]
  exact h

/-- If `A` is epi over `ℤ`, for instance a localization of `ℤ`, the constant families from `A`
belong to the arithmetic Habiro ring of every formally étale `ℤ`-algebra which is an `A`-algebra. -/
theorem algebraMap_algebraMap_mem_arithmeticHabiroRing {A : Type*} [CommRing A] [Algebra A R]
    [Algebra.IsEpi ℤ A] (a : A) :
    algebraMap R (TaylorProduct R) (algebraMap A R a) ∈ arithmeticHabiroRing R :=
  algebraMap_mem_arithmeticHabiroRing_iff.mpr fun p _ ↦ by
    have h : ((isFrobeniusLift_id_int.completedEtaleFrobenius (p := p) R).comp
        (algebraMap R _)).comp (algebraMap A R) = (algebraMap R _).comp (algebraMap A R) :=
      Algebra.IsEpi.ringHom_ext (R := ℤ) (Subsingleton.elim _ _)
    exact RingHom.congr_fun h a

/-- **Taylor families glue.** Let `R` be an `A`-algebra such that the constant families from `A`
belong to the arithmetic Habiro ring of `R`. Then so does the family of Taylor expansions at the
roots `ζ_m` of every element of the completion of `A[q]` at all cyclotomic polynomials. The
hypothesis holds if `A` is epi over `ℤ`, see `algebraMap_algebraMap_mem_arithmeticHabiroRing`. -/
theorem taylorAt_mem_arithmeticHabiroRing {A : Type*} [CommRing A] [Algebra A R]
    (hA : ∀ a : A, algebraMap R (TaylorProduct R) (algebraMap A R a) ∈ arithmeticHabiroRing R)
    (x : CycloCompletion A {n | 0 < n}) :
    (fun m : ℕ+ ↦ CycloCompletion.taylorAt m.pos _ (aeval_root_cyclotomic A R m) x) ∈
      arithmeticHabiroRing R := by
  rw [mem_arithmeticHabiroRing_iff]
  intro p hp m n hmn
  let B := AdicCompletion (span {(p : R)}) R
  let φ : R →ₐ[A] B :=
    { (isFrobeniusLift_id_int.completedEtaleFrobenius (p := p) R).comp (algebraMap R B) with
      commutes' := fun a ↦ by
        have := algebraMap_mem_arithmeticHabiroRing_iff.mp (hA a) p
        simpa [IsScalarTower.algebraMap_apply A R B] using this }
  rw [TaylorProduct.map_map, TaylorProduct.map_apply, TaylorProduct.map_apply]
  -- Extension of coefficients along an `A`-algebra map preserves Taylor expansions.
  have h1 := CycloCompletion.map_taylorAt_root (S := {n | 0 < n}) m.pos
    (IsScalarTower.toAlgHom A R B) x
  have h2 := CycloCompletion.map_taylorAt_root (S := {n | 0 < n}) n.pos φ x
  refine (congr(cyclotomicReexpand B p hmn $h1)).trans (Eq.trans ?_ h2.symm)
  exact cyclotomicReexpand_taylorAt p hmn m.pos n.pos x

/-- **The image of Taylor expansion.** Let `R` be a formally étale `ℤ`-algebra which is epi over
`ℤ`, for instance `ℤ[1/Δ]`. A family belongs to the arithmetic Habiro ring of `R` exactly when it
consists of the Taylor expansions at the roots `ζ_m` of an element of the completion of `R[q]` at
all cyclotomic polynomials. -/
theorem mem_arithmeticHabiroRing_iff_exists_taylorAt [Algebra.IsEpi ℤ R] {f : TaylorProduct R} :
    f ∈ arithmeticHabiroRing R ↔ ∃ x : CycloCompletion R {n | 0 < n},
      ∀ m : ℕ+, CycloCompletion.taylorAt m.pos _ (aeval_root_cyclotomic R R m) x = f m := by
  have := Algebra.IsEpi.isTorsionFree_of_formallySmooth ℤ R
  -- As every completed Frobenius is the identity, the gluing equations say that `f` is a Taylor
  -- family over every `p`-adic completion.
  simp only [mem_arithmeticHabiroRing_iff_map_mem_padicHabiroRing,
    IsFrobeniusLift.completedEtaleFrobenius_eq_id, mem_padicHabiroRing_id_iff_exists_taylorAt,
    CycloCompletion.exists_forall_taylorAt_eq_iff_forall_adicCompletion]

namespace arithmeticHabiroRing

/-- The **component of order `m`** of an element of the arithmetic Habiro ring, its Taylor expansion
at `ζ_m`. Its constant coefficient is the value at `ζ_m`. -/
noncomputable def taylor (m : ℕ+) :
    arithmeticHabiroRing R →+* PowerSeries (AdjoinRoot (cyclotomic (m : ℕ) R)) :=
  (Pi.evalRingHom _ m).comp (arithmeticHabiroRing R).subtype

@[simp]
theorem taylor_apply (m : ℕ+) (f : arithmeticHabiroRing R) :
    taylor m f = (f : TaylorProduct R) m :=
  (rfl)

/-- An element of the arithmetic Habiro ring is determined by its components. -/
@[ext]
theorem ext {f g : arithmeticHabiroRing R} (h : ∀ m, taylor m f = taylor m g) : f = g :=
  Subtype.ext (funext fun m ↦ by simpa using h m)

section Constants

variable (R) (A : Type*) [CommRing A] [Algebra A R] [Algebra.IsEpi ℤ A]

/-- The `A`-algebra structure on the arithmetic Habiro ring of an `A`-algebra `R` given by the
constant families, for a ring `A` that is epi over `ℤ`, such as `ℤ[1/Δ]`. It is not an instance, as
for `A = ℤ` there is already the canonical `ℤ`-algebra structure. -/
@[implicit_reducible]
noncomputable def constAlgebra : Algebra A (arithmeticHabiroRing R) :=
  (((algebraMap R (TaylorProduct R)).comp (algebraMap A R)).codRestrict _
    algebraMap_algebraMap_mem_arithmeticHabiroRing).toAlgebra

/-- The structure map of `constAlgebra` sends `a` to the constant family of the image of `a`. -/
theorem coe_algebraMap_constAlgebra (a : A) :
    letI := constAlgebra R A
    (algebraMap A (arithmeticHabiroRing R) a : TaylorProduct R) =
      algebraMap R _ (algebraMap A R a) :=
  (rfl)

end Constants

section Local

variable (R) (p : ℕ) [Fact p.Prime]

/-- Extension of coefficients from the arithmetic Habiro ring of `R` to the `p`-adic completion of
`R`, with values in the ring of families glued along the Frobenius of that completion. -/
noncomputable def toPadic : arithmeticHabiroRing R →+*
    padicHabiroRing p (isFrobeniusLift_id_int.completedEtaleFrobenius (p := p) R) :=
  (TaylorProduct.map (algebraMap R _)).restrict _ _ fun _ hf ↦
    mem_arithmeticHabiroRing_iff_map_mem_padicHabiroRing.mp hf p

variable {R}

@[simp]
theorem coe_toPadic (f : arithmeticHabiroRing R) :
    (toPadic R p f : TaylorProduct (AdicCompletion (span {(p : R)}) R)) =
      TaylorProduct.map (algebraMap R _) f :=
  (rfl)

variable (R) in
/-- The **local components at `p`** of an element of the arithmetic Habiro ring: its components of
order prime to `p`, with coefficients in the `p`-adic completion of `R`. -/
noncomputable def toLocal :
    arithmeticHabiroRing R →+* LocalHabiroRing (AdicCompletion (span {(p : R)}) R) p :=
  (padicHabiroRing.toLocal p _).comp (toPadic R p)

@[simp]
theorem toLocal_apply (f : arithmeticHabiroRing R) (m : {m : ℕ+ // ¬p ∣ (m : ℕ)}) :
    toLocal R p f m = TaylorProduct.map (algebraMap R _) (f : TaylorProduct R) m := by
  rw [toLocal, RingHom.comp_apply, padicHabiroRing.toLocal_apply, coe_toPadic]

/-- For `R` étale over `ℤ`, the local components at `p` of an element of the arithmetic Habiro ring
determine all of its components over the `p`-adic completion of `R`. -/
theorem toLocal_eq_toLocal_iff {R : Type*} [CommRing R] [Algebra.Etale ℤ R]
    {f g : arithmeticHabiroRing R} :
    toLocal R p f = toLocal R p g ↔ toPadic R p f = toPadic R p g :=
  (padicHabiroRing.toLocal_injective
    (IsFrobeniusLift.completedEtaleFrobenius_bijective_of_etale_int p R).injective).eq_iff

end Local

section Map

variable {S T : Type*} [CommRing S] [Algebra.FormallyEtale ℤ S] [CommRing T]
  [Algebra.FormallyEtale ℤ T]

/-- The ring homomorphism between arithmetic Habiro rings induced by a homomorphism of formally
étale `ℤ`-algebras, applied to all coefficients. -/
noncomputable def map (g : R →+* S) : arithmeticHabiroRing R →+* arithmeticHabiroRing S :=
  (TaylorProduct.map g).restrict _ _ fun _ ↦ map_mem_arithmeticHabiroRing g

@[simp]
theorem coe_map (g : R →+* S) (f : arithmeticHabiroRing R) :
    (map g f : TaylorProduct S) = TaylorProduct.map g f :=
  (rfl)

@[simp]
theorem map_id : map (RingHom.id R) = RingHom.id (arithmeticHabiroRing R) :=
  RingHom.ext fun f ↦ Subtype.ext <| by simp

/-- Successive changes of coefficients compose. -/
theorem map_comp (g : S →+* T) (g' : R →+* S) : map (g.comp g') = (map g).comp (map g') :=
  RingHom.ext fun f ↦ Subtype.ext <| by simp

/-- Extension of coefficients to the `p`-adic completion is natural in the étale `ℤ`-algebra: a
homomorphism `g : R →+* S` acts through the homomorphism of `p`-adic completions that it induces. -/
theorem toPadic_map (p : ℕ) [Fact p.Prime] (g : R →+* S) (f : arithmeticHabiroRing R) :
    toPadic S p (map g f) = padicHabiroRing.map
      (AdicCompletion.mapₐ g.toIntAlgHom (span_natCast_le_comap (n := p)) : _ →+* _)
      (isFrobeniusLift_id_int.completedEtaleFrobenius_comp_mapₐ g.toIntAlgHom _)
      (toPadic R p f) := by
  have hG := AdicCompletion.mapₐ_comp_algebraMap g.toIntAlgHom (span_natCast_le_comap (n := p))
  exact Subtype.ext <| by
    simp only [coe_toPadic, coe_map, padicHabiroRing.coe_map, TaylorProduct.map_map, hG,
      RingHom.toIntAlgHom_toRingHom]

/-- The local components at `p` are natural in the étale `ℤ`-algebra: a homomorphism `g : R →+* S`
acts on them through the homomorphism of `p`-adic completions that it induces. -/
theorem toLocal_map (p : ℕ) [Fact p.Prime] (g : R →+* S) (f : arithmeticHabiroRing R) :
    toLocal S p (map g f) = LocalHabiroRing.map p
      (AdicCompletion.mapₐ g.toIntAlgHom (span_natCast_le_comap (n := p)) : _ →+* _)
      (toLocal R p f) := by
  rw [toLocal, RingHom.comp_apply, toPadic_map, padicHabiroRing.toLocal_map, toLocal,
    RingHom.comp_apply]

end Map

section OfCycloCompletion

variable (R) (A : Type*) [CommRing A] [Algebra.IsEpi ℤ A] [Algebra A R]

/-- **Taylor expansion into the arithmetic Habiro ring.** Let `A` be epi over `ℤ`, for instance `ℤ`
or a localization of `ℤ`. The completion of `A[q]` at all cyclotomic polynomials maps to the
arithmetic Habiro ring of every formally étale `ℤ`-algebra `R` which is an `A`-algebra, by Taylor
expansion at the roots `ζ_m`. For `A = ℤ` the source is the classical Habiro ring. -/
noncomputable def ofCycloCompletion : CycloCompletion A {n | 0 < n} →+* arithmeticHabiroRing R :=
  (RingHom.pi fun m : ℕ+ ↦ (CycloCompletion.taylorAt (S := {n | 0 < n}) m.pos _
    (aeval_root_cyclotomic A R m)).toRingHom).codRestrict _
      (taylorAt_mem_arithmeticHabiroRing algebraMap_algebraMap_mem_arithmeticHabiroRing)

variable {R A}

/-- The component of order `m` of the image of `x` is the Taylor expansion of `x` at `ζ_m`. -/
@[simp]
theorem coe_ofCycloCompletion_apply (x : CycloCompletion A {n | 0 < n}) (m : ℕ+) :
    (ofCycloCompletion R A x : TaylorProduct R) m =
      CycloCompletion.taylorAt m.pos _ (aeval_root_cyclotomic A R m) x :=
  (rfl)

/-- Taylor expansion into the arithmetic Habiro ring is natural in the étale `ℤ`-algebra. -/
@[simp]
theorem map_ofCycloCompletion {S : Type*} [CommRing S] [Algebra.FormallyEtale ℤ S] [Algebra A S]
    (g : R →+* S) (x : CycloCompletion A {n | 0 < n}) :
    map g (ofCycloCompletion R A x) = ofCycloCompletion S A x := by
  have hg : g.comp (algebraMap A R) = algebraMap A S :=
    Algebra.IsEpi.ringHom_ext (R := ℤ) (Subsingleton.elim _ _)
  exact Subtype.ext <| funext fun m ↦ by
    rw [coe_map, TaylorProduct.map_apply]
    exact CycloCompletion.map_taylorAt_root m.pos
      ({ g with commutes' := RingHom.congr_fun hg } : R →ₐ[A] S) x

/-- Taylor expansion into the arithmetic Habiro ring is natural in the ring `A` of coefficients of
the cyclotomic completion. For `A = ℤ` this compares the classical Habiro ring with the completion
over a localization of `ℤ`. -/
@[simp]
theorem ofCycloCompletion_map {A' : Type*} [CommRing A'] [Algebra.IsEpi ℤ A'] [Algebra A' R]
    (g : A →+* A') (x : CycloCompletion A {n | 0 < n}) :
    ofCycloCompletion R A' (CycloCompletion.map g _ x) = ofCycloCompletion R A x := by
  let _ : Algebra A A' := g.toAlgebra
  have : IsScalarTower A A' R :=
    .of_algebraMap_eq' (Algebra.IsEpi.ringHom_ext (R := ℤ) (Subsingleton.elim _ _))
  exact Subtype.ext <| funext fun m ↦
    CycloCompletion.taylorAt_map_algebraMap m.pos (aeval_root_cyclotomic A' R m) x

end OfCycloCompletion

section CycloCompletionEquiv

variable [Algebra.IsEpi ℤ R]

variable (R) in
/-- For `R` epi over `ℤ`, Taylor expansion from the completion of `R[q]` at all cyclotomic
polynomials to the arithmetic Habiro ring of `R` is bijective. -/
theorem ofCycloCompletion_bijective : Function.Bijective (ofCycloCompletion R R) := by
  have := Algebra.IsEpi.isTorsionFree_of_formallySmooth ℤ R
  refine ⟨fun x y h ↦ CycloCompletion.eq_of_forall_taylorAt_eq fun m ↦ ?_, fun f ↦ ?_⟩
  · simpa using congr(($h : TaylorProduct R) m)
  · obtain ⟨x, hx⟩ := mem_arithmeticHabiroRing_iff_exists_taylorAt.mp f.property
    exact ⟨x, Subtype.ext (funext hx)⟩

variable (R) in
/-- **The arithmetic Habiro ring of a localization of `ℤ`.** For a formally étale `ℤ`-algebra `R`
which is epi over `ℤ`, for instance `ℤ[1/Δ]`, Taylor expansion at the roots `ζ_m` is an isomorphism
from the completion of `R[q]` at all cyclotomic polynomials to the arithmetic Habiro ring of `R`. -/
noncomputable def cycloCompletionEquiv :
    CycloCompletion R {n | 0 < n} ≃+* arithmeticHabiroRing R :=
  .ofBijective (ofCycloCompletion R R) (ofCycloCompletion_bijective R)

@[simp]
theorem cycloCompletionEquiv_apply (x : CycloCompletion R {n | 0 < n}) :
    cycloCompletionEquiv R x = ofCycloCompletion R R x :=
  (rfl)

/-- The Taylor expansions of the element of the completion that corresponds to `f` are the
components of `f`. -/
@[simp]
theorem taylorAt_cycloCompletionEquiv_symm (f : arithmeticHabiroRing R) (m : ℕ+) :
    CycloCompletion.taylorAt (S := {n | 0 < n}) m.pos _ (aeval_root_cyclotomic R R m)
      ((cycloCompletionEquiv R).symm f) = (f : TaylorProduct R) m := by
  rw [← coe_ofCycloCompletion_apply, ← cycloCompletionEquiv_apply, RingEquiv.apply_symm_apply]

/-- The isomorphism with the cyclotomic completion is natural in the étale epi algebra. -/
theorem map_cycloCompletionEquiv {S : Type*} [CommRing S] [Algebra.FormallyEtale ℤ S]
    [Algebra.IsEpi ℤ S] (g : R →+* S) (x : CycloCompletion R {n | 0 < n}) :
    map g (cycloCompletionEquiv R x) = cycloCompletionEquiv S (CycloCompletion.map g _ x) := by
  let _ : Algebra R S := g.toAlgebra
  rw [cycloCompletionEquiv_apply, cycloCompletionEquiv_apply, map_ofCycloCompletion,
    ofCycloCompletion_map]

/-- The arithmetic Habiro ring of `ℤ` is a domain, as it is the classical Habiro ring. -/
instance isDomain_int : IsDomain (arithmeticHabiroRing ℤ) :=
  (cycloCompletionEquiv ℤ).symm.toMulEquiv.isDomain _

end CycloCompletionEquiv

variable (R) in
/-- The element `q` of the arithmetic Habiro ring, the image of the variable of `ℤ[q]`. Its
component of order `m` is `ζ_m + x`. -/
noncomputable def q : arithmeticHabiroRing R :=
  ofCycloCompletion R ℤ (CycloCompletion.fromPoly ℤ _ X)

variable (R) in
/-- The element `q` of `H_R` is the image of the variable of `ℤ[q]`. -/
@[simp]
theorem ofCycloCompletion_fromPoly_X :
    ofCycloCompletion R ℤ (CycloCompletion.fromPoly ℤ _ X) = q R := (rfl)

@[simp]
theorem coe_q_apply (m : ℕ+) : (q R : TaylorProduct R) m =
    PowerSeries.X + PowerSeries.C (AdjoinRoot.root (cyclotomic (m : ℕ) R)) := by
  rw [q, coe_ofCycloCompletion_apply, CycloCompletion.taylorAt_fromPoly]
  simp

@[simp]
theorem map_q {S : Type*} [CommRing S] [Algebra.FormallyEtale ℤ S] (g : R →+* S) :
    map g (q R) = q S :=
  map_ofCycloCompletion g _

end arithmeticHabiroRing

end TauCeti
