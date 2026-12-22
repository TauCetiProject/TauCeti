/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.FrobeniusLift
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Reexpansion
public import TauCeti.RingTheory.Polynomial.Cyclotomic.TaylorProduct
import TauCeti.RingTheory.Ideal.Maps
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
zero and the equation is empty (`TauCeti.mem_arithmeticHabiroRing_iff_of_not_isUnit`), so for
`R = 𝓞_K[1/Δ]` only the primes not dividing `Δ` matter
(`TauCeti.mem_arithmeticHabiroRing_iff_of_isUnit`).

The ring `H_R` is not an `R`-algebra by constant families: the family with all components `a`
belongs to `H_R` only if every `φ_p` fixes `a`
(`TauCeti.algebraMap_mem_arithmeticHabiroRing_iff`). Over `R = ℤ` every `φ_p` is the identity.
For every `R` the classical Habiro ring, the completion of `ℤ[q]` at all cyclotomic polynomials,
maps to `H_R` by Taylor expansion at the roots `ζ_m`
(`TauCeti.arithmeticHabiroRing.ofCycloCompletion`).

## Main definitions

* `TauCeti.arithmeticHabiroRing R`: the arithmetic Habiro ring `H_R`, a subring of
  `TauCeti.TaylorProduct R`.
* `TauCeti.arithmeticHabiroRing.taylor m`: the component `H_R →+* A_m(R)⟦x⟧`.
* `TauCeti.arithmeticHabiroRing.map g`: the ring homomorphism `H_R →+* H_S` induced by
  `g : R →+* S`.
* `TauCeti.arithmeticHabiroRing.ofCycloCompletion R`: Taylor expansion from the classical Habiro
  ring to `H_R`.

## Main results

* `TauCeti.mem_arithmeticHabiroRing_iff`: membership is the system of gluing equations.
* `TauCeti.mem_arithmeticHabiroRing_iff_of_not_isUnit`,
  `TauCeti.mem_arithmeticHabiroRing_iff_of_isUnit`: primes invertible in `R` can be left out.
* `TauCeti.algebraMap_mem_arithmeticHabiroRing_iff`: the constant families in `H_R`.
* `TauCeti.taylorAt_mem_arithmeticHabiroRing`: Taylor families of elements of a cyclotomic
  completion of `A[q]` belong to `H_R` if the constant families from `A` do.
* `TauCeti.arithmeticHabiroRing.ext`: an element of `H_R` is determined by its components.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2 (2025), §1.3–1.4, Definition 1.1 and (13), pp. 5–7.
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
  ⨅ (p : ℕ) (_ : Fact p.Prime) (m : ℕ+) (n : ℕ+) (h : (n : ℕ) = p * m),
    RingHom.eqLocus
      (((cyclotomicReexpand (AdicCompletion (span {(p : R)}) R) p h).toRingHom.comp
        (Pi.evalRingHom _ m)).comp (TaylorProduct.map (algebraMap R _)))
      ((Pi.evalRingHom _ n).comp
        (TaylorProduct.map
          ((isFrobeniusLift_id_int.completedEtaleFrobenius (p := p) R).comp (algebraMap R _))))

variable {R}

/-- **The gluing equations.** A family belongs to the arithmetic Habiro ring exactly when for every
prime `p` and every edge `m → n = p * m` the re-expansion of its component of order `m` is the
Frobenius twist of its component of order `n`, over the `p`-adic completion of `R`. -/
theorem mem_arithmeticHabiroRing_iff {f : TaylorProduct R} :
    f ∈ arithmeticHabiroRing R ↔ ∀ (p : ℕ) [Fact p.Prime] ⦃m n : ℕ+⦄ (h : (n : ℕ) = p * m),
      cyclotomicReexpand (AdicCompletion (span {(p : R)}) R) p h
          (TaylorProduct.map (algebraMap R _) f m) =
        TaylorProduct.map (isFrobeniusLift_id_int.completedEtaleFrobenius R)
          (TaylorProduct.map (algebraMap R (AdicCompletion (span {(p : R)}) R)) f) n := by
  simp only [arithmeticHabiroRing, Subring.mem_iInf, RingHom.mem_eqLocus, TaylorProduct.map_map]
  rfl

/-- A prime `p` that is invertible in `R` imposes no gluing condition, as the `p`-adic completion of
`R` is then zero. -/
theorem mem_arithmeticHabiroRing_iff_of_not_isUnit {f : TaylorProduct R} :
    f ∈ arithmeticHabiroRing R ↔ ∀ (p : ℕ) [Fact p.Prime] ⦃m n : ℕ+⦄ (h : (n : ℕ) = p * m),
      ¬IsUnit (p : R) →
      cyclotomicReexpand (AdicCompletion (span {(p : R)}) R) p h
          (TaylorProduct.map (algebraMap R _) f m) =
        TaylorProduct.map (isFrobeniusLift_id_int.completedEtaleFrobenius R)
          (TaylorProduct.map (algebraMap R (AdicCompletion (span {(p : R)}) R)) f) n := by
  refine mem_arithmeticHabiroRing_iff.trans
    ⟨fun hf p _ m n h _ ↦ hf p h, fun hf p _ m n h ↦ ?_⟩
  by_cases hu : IsUnit (p : R)
  · have : Subsingleton (AdicCompletion (span {(p : R)}) R) := by
      rw [span_singleton_eq_top.mpr hu]
      exact IsHausdorff.subsingleton (R := R) inferInstance
    have := Module.subsingleton (AdicCompletion (span {(p : R)}) R)
      (PowerSeries (AdjoinRoot (cyclotomic n (AdicCompletion (span {(p : R)}) R))))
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
    mem_arithmeticHabiroRing_iff_of_not_isUnit.mpr fun p _ m n h hu ↦ hf p h fun hp ↦ hu ?_⟩
  simpa using isUnit_of_dvd_unit (map_dvd (Int.castRingHom R) hp) hΔ

/-- **Functoriality in the coefficients.** A ring homomorphism `g : R →+* S` between formally étale
`ℤ`-algebras, applied to all coefficients, carries the arithmetic Habiro ring of `R` into that of
`S`. -/
theorem map_mem_arithmeticHabiroRing {S : Type*} [CommRing S] [Algebra.FormallyEtale ℤ S]
    (g : R →+* S) {f : TaylorProduct R} (hf : f ∈ arithmeticHabiroRing R) :
    TaylorProduct.map g f ∈ arithmeticHabiroRing S := by
  rw [mem_arithmeticHabiroRing_iff] at hf ⊢
  intro p hp m n h
  -- The map of `p`-adic completions induced by `g`.
  let G : AdicCompletion (span {(p : R)}) R →+* AdicCompletion (span {(p : S)}) S :=
    AdicCompletion.liftOfComplete (J := span {(p : AdicCompletion (span {(p : S)}) S)})
      ((algebraMap S _).comp g) (map_span_natCast _ p).le
  have hG : (algebraMap S (AdicCompletion (span {(p : S)}) S)).comp g = G.comp (algebraMap R _) :=
    RingHom.ext fun r ↦ (AdicCompletion.liftOfComplete_algebraMap _ _ r).symm
  have hφ : (isFrobeniusLift_id_int.completedEtaleFrobenius S).comp G =
      G.comp (isFrobeniusLift_id_int.completedEtaleFrobenius R) :=
    RingHom.ext fun x ↦ (isFrobeniusLift_id_int.semiconj_completedEtaleFrobenius_of_semiconj
      isFrobeniusLift_id_int (f := RingHom.id ℤ) (fun _ ↦ rfl) (Subsingleton.elim _ _) x).symm
  have key := congr(PowerSeries.map
    (AdjoinRoot.map G _ _ (map_cyclotomic n G).symm.dvd) $(hf p h))
  rw [map_cyclotomicReexpand, ← TaylorProduct.map_apply, ← TaylorProduct.map_apply] at key
  simpa only [TaylorProduct.map_map, ← RingHom.comp_assoc, hG, hφ] using key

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
  -- Extension of coefficients along an `A`-algebra map preserves Taylor expansions.
  have hmap (g : R →ₐ[A] B) (k : ℕ+) :
      TaylorProduct.map (g : R →+* B)
        (fun m : ℕ+ ↦ CycloCompletion.taylorAt m.pos _ (aeval_root_cyclotomic A R m) x) k =
        CycloCompletion.taylorAt (S := {n | 0 < n}) k.pos _ (aeval_root_cyclotomic A B k) x := by
    let G : AdjoinRoot (cyclotomic (k : ℕ) R) →ₐ[A] AdjoinRoot (cyclotomic (k : ℕ) B) :=
      { AdjoinRoot.map (g : R →+* B) _ _ (map_cyclotomic (k : ℕ) (g : R →+* B)).symm.dvd with
        commutes' := fun a ↦ by
          simp [IsScalarTower.algebraMap_apply A R (AdjoinRoot (cyclotomic (k : ℕ) R)),
            IsScalarTower.algebraMap_apply A B (AdjoinRoot (cyclotomic (k : ℕ) B)),
            AdjoinRoot.algebraMap_eq] }
    have hG : G (AdjoinRoot.root _) = AdjoinRoot.root _ :=
      AdjoinRoot.map_root _ _ _ (map_cyclotomic (k : ℕ) (g : R →+* B)).symm.dvd
    rw [TaylorProduct.map_apply]
    refine (CycloCompletion.taylorAt_algHom_apply (S := {n | 0 < n}) k.pos
      (aeval_root_cyclotomic A R k) G x).symm.trans ?_
    simp only [hG]
  let φ : R →ₐ[A] B :=
    { (isFrobeniusLift_id_int.completedEtaleFrobenius (p := p) R).comp (algebraMap R B) with
      commutes' := fun a ↦ by
        have := algebraMap_mem_arithmeticHabiroRing_iff.mp (hA a) p
        simpa [IsScalarTower.algebraMap_apply A R B] using this }
  have h1 := hmap (IsScalarTower.toAlgHom A R B) m
  have h2 := hmap φ n
  rw [TaylorProduct.map_map]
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

end arithmeticHabiroRing

end TauCeti
