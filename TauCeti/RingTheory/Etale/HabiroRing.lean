/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.FrobeniusLift
public import TauCeti.RingTheory.Polynomial.Cyclotomic.PadicHabiroRing
import TauCeti.Algebra.Algebra.Hom
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Naturality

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
(`TauCeti.mem_arithmeticHabiroRing_iff_padicTwist_mem_padicHabiroRing`).

Constant families do not give `H_R` the structure of an `R`-algebra in general: the family with all
components `a` belongs to `H_R` exactly when every `φ_p` fixes the image of `a`
(`TauCeti.algebraMap_mem_arithmeticHabiroRing_iff`), so they do precisely when every `φ_p` fixes the
image of `R`. Over `R = ℤ` every `φ_p` is the identity.
For every `R` the classical Habiro ring, the completion of `ℤ[q]` at all cyclotomic polynomials,
maps to `H_R` by Taylor expansion at the roots `ζ_m`
(`TauCeti.arithmeticHabiroRing.ofCycloCompletion`).

## Main definitions

* `TauCeti.arithmeticHabiroRing R`: the arithmetic Habiro ring `H_R`, a subring of
  `TauCeti.TaylorProduct R`.
* `TauCeti.arithmeticHabiroRing.taylor m`: the component `H_R →+* A_m(R)⟦x⟧`.
* `TauCeti.arithmeticHabiroRing.toPadic R p`, `TauCeti.arithmeticHabiroRing.toLocal R p`: the image
  of `H_R` in the families over `R̂_p` glued along `φ_p`, and its components of order prime to `p`.
* `TauCeti.arithmeticHabiroRing.map g`: the ring homomorphism `H_R →+* H_S` induced by
  `g : R →+* S`.
* `TauCeti.arithmeticHabiroRing.ofCycloCompletion R`: Taylor expansion from the classical Habiro
  ring to `H_R`.
* `TauCeti.arithmeticHabiroRing.q R`: the element `q` of `H_R`, with component `ζ_m + x` in order
  `m`.

## Main results

* `TauCeti.mem_arithmeticHabiroRing_iff`: membership is the system of gluing equations.
* `TauCeti.mem_arithmeticHabiroRing_iff_forall_prime_not_isUnit`,
  `TauCeti.mem_arithmeticHabiroRing_iff_of_isUnit`: primes invertible in `R` can be left out.
* `TauCeti.mem_arithmeticHabiroRing_iff_padicTwist_mem_padicHabiroRing`: for `R` étale over `ℤ`,
  the Frobenius can be removed from the gluing equations at `p` by applying `φ_p ^ v_p(m)` to the
  component of order `m`.
* `TauCeti.algebraMap_mem_arithmeticHabiroRing_iff`: the constant families in `H_R`.
* `TauCeti.taylorAt_mem_arithmeticHabiroRing`: Taylor families of elements of a cyclotomic
  completion of `A[q]` belong to `H_R` if the constant families from `A` do.
* `TauCeti.arithmeticHabiroRing.ext`: an element of `H_R` is determined by its components.
* `TauCeti.arithmeticHabiroRing.map_ofCycloCompletion`: naturality in `R` of the map from the
  classical Habiro ring.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2 (2025), §1.3–1.4, Definition 1.1 and (13)–(15), pp. 5–7.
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

/-- **Constant families.** The constant family of `a : R` satisfies the gluing equations exactly
when every completed Frobenius fixes `a`. So `R` does not embed into its arithmetic Habiro ring by
constant families in general. -/
theorem algebraMap_mem_arithmeticHabiroRing_iff {a : R} :
    algebraMap R (TaylorProduct R) a ∈ arithmeticHabiroRing R ↔ ∀ (p : ℕ) [Fact p.Prime],
      isFrobeniusLift_id_int.completedEtaleFrobenius (p := p) R (algebraMap R _ a) =
        algebraMap R _ a := by
  rw [mem_arithmeticHabiroRing_iff]
  refine forall_congr' fun p ↦ forall_congr' fun hp ↦ ?_
  simp only [TaylorProduct.map_algebraMap, Pi.algebraMap_apply, AlgHom.commutes]
  refine ⟨fun h ↦ ?_, fun h m n _ ↦ by rw [h]⟩
  -- Compare the reduced coordinates of degree zero at the order `p`.
  let n : ℕ+ := ⟨p, hp.out.pos⟩
  have key (x : AdicCompletion (span {(p : R)}) R) := TaylorProduct.coord_algebraMap n 0 0 x
  simp only [TaylorProduct.coord_apply, Pi.algebraMap_apply, and_self, ite_true] at key
  have := congr((AdjoinRoot.isAdjoinRootMonic _ (cyclotomic.monic (n : ℕ) _)).coeff
    (PowerSeries.coeff 0 $(h (m := 1) (n := n) (by simp [n]))) 0)
  rwa [key, key, eq_comm] at this

/-- **Taylor families glue.** Let `R` be an `A`-algebra such that the constant families from `A`
belong to the arithmetic Habiro ring of `R`. Then so does the family of Taylor expansions at the
roots `ζ_m` of every element of the completion of `A[q]` at all cyclotomic polynomials. For `A = ℤ`
the hypothesis holds, see `arithmeticHabiroRing.ofCycloCompletion`. -/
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

variable (R) in
/-- **Taylor expansion of the classical Habiro ring.** The completion of `ℤ[q]` at all cyclotomic
polynomials maps to the arithmetic Habiro ring of every formally étale `ℤ`-algebra `R`, by Taylor
expansion at the roots `ζ_m`. -/
noncomputable def ofCycloCompletion : CycloCompletion ℤ {n | 0 < n} →+* arithmeticHabiroRing R :=
  (RingHom.pi fun m : ℕ+ ↦ (CycloCompletion.taylorAt (S := {n | 0 < n}) m.pos _
    (aeval_root_cyclotomic ℤ R m)).toRingHom).codRestrict _ fun x ↦
      taylorAt_mem_arithmeticHabiroRing (fun a ↦ by simp) x

/-- The component of order `m` of the image of `x` is the Taylor expansion of `x` at `ζ_m`. -/
@[simp]
theorem coe_ofCycloCompletion_apply (x : CycloCompletion ℤ {n | 0 < n}) (m : ℕ+) :
    (ofCycloCompletion R x : TaylorProduct R) m =
      CycloCompletion.taylorAt m.pos _ (aeval_root_cyclotomic ℤ R m) x :=
  (rfl)

/-- Taylor expansion of the classical Habiro ring is natural in the étale `ℤ`-algebra. -/
@[simp]
theorem map_ofCycloCompletion {S : Type*} [CommRing S] [Algebra.FormallyEtale ℤ S] (g : R →+* S)
    (x : CycloCompletion ℤ {n | 0 < n}) :
    map g (ofCycloCompletion R x) = ofCycloCompletion S x :=
  Subtype.ext <| funext fun m ↦ by
    rw [coe_map, TaylorProduct.map_apply]
    exact CycloCompletion.map_taylorAt_root m.pos g.toIntAlgHom x

variable (R) in
/-- The element `q` of the arithmetic Habiro ring, the image of the variable of `ℤ[q]`. Its
component of order `m` is `ζ_m + x`. -/
noncomputable def q : arithmeticHabiroRing R :=
  ofCycloCompletion R (CycloCompletion.fromPoly ℤ _ X)

variable (R) in
/-- The element `q` of `H_R` is the image of the variable of `ℤ[q]`. -/
@[simp]
theorem ofCycloCompletion_fromPoly_X :
    ofCycloCompletion R (CycloCompletion.fromPoly ℤ _ X) = q R := (rfl)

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
