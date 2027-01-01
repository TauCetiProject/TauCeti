/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Lying over along an integral ring homomorphism

An integral ring homomorphism `g : S →+* T` lifts each prime ideal of `S` containing its kernel
to a prime ideal of `T`. This is Mathlib's `Ideal.exists_ideal_over_prime_of_isIntegral` stated
directly for `g`, so callers need not install an algebra structure.

Along an integral algebra, maximal ideals contract to maximal ideals, so the extension of an
ideal contained in the Jacobson radical of the contraction of an ideal `J` is contained in the
Jacobson radical of `J`.

For an integral algebra `S` over a local ring `R`, every maximal ideal of `S` therefore lies over
the maximal ideal of `R`. For local `S` this includes `maximalIdeal S`, for which Mathlib's
instance needs `IsLocalHom (algebraMap R S)`; an example is the integral closure of a local ring in
a field whenever that closure is local.

Incomparability over the zero ideal: an ideal of a `P`-algebra `B` lying over the zero ideal of `P`
is minimal as soon as it contains a minimal prime `p` with `B ⧸ p` algebraic over `P`.
Separately, along an integral algebra a prime lying over a prime minimal over an ideal `I` is
minimal over the extension of `I`. Lying over the zero ideal of a domain gives a domain quotient
of an injective integral algebra that is still injective, the usual reduction to domains.

An ideal lying over a maximal ideal is contained in a maximal ideal lying over it; this needs no
integrality.

## Main results

* `Ideal.exists_isMaximal_le_and_under_eq`: an ideal over a maximal ideal `P` lies in a maximal
  ideal over `P`.
* `Prime.dvd_of_algebraMap_dvd_algebraMap_pow`: if a prime element `p` of a ring divides a power of
  `d` in an integral extension, then `p` divides `d` in the ring.
* `Ideal.exists_comap_eq_of_isIntegral`: a prime of `S` containing the kernel of `g` is the
  contraction along `g` of a prime of `T`.
* `Ideal.primesOver_eq_singleton_under_of_primesOver_eq_singleton`: a prime alone above `p` in
  `T` contracts to a prime alone above `p` in any intermediate ring over which `T` is integral.
* `Ideal.comap_eq_maximalIdeal_of_isIntegral`: along an integral algebra over a local ring, every
  maximal ideal contracts to the maximal ideal.
* `Ideal.liesOver_maximalIdeal_of_isIntegral`: for an integral algebra `S` over a local ring `R`,
  every maximal ideal of `S` lies over `maximalIdeal R`.
* `TauCeti.Ring.radical_map_maximalIdeal_eq_jacobson`: over a local ring with maximal ideal `m`, the
  Jacobson radical of an integral algebra `A` is the radical of `m A`.
* `TauCeti.radical_map_maximalIdeal_of_isIntegral`: along an integral algebra of local
  rings, the radical of the extended maximal ideal is the maximal ideal of the target.
* `Ideal.map_le_jacobson_of_isIntegral`: along an integral algebra, the extension of an ideal in
  the Jacobson radical of an ideal `K` lies in the Jacobson radical of any ideal `J` above `K`.
* `Ideal.map_le_ringJacobson_of_isIntegral`: along an integral algebra, not necessarily
  commutative, the extension of an ideal in the Jacobson radical of the source lies in the Jacobson
  radical of the target.
* `Ideal.mem_minimalPrimes_of_under_eq_bot_of_isAlgebraic_quotient`: an ideal over the zero ideal
  is minimal when it contains a minimal prime with algebraic quotient.
* `Ideal.mem_minimalPrimes_map_of_liesOver`: along an integral algebra, a prime over a prime
  minimal over `I` is minimal over `I S`.
* `Ideal.exists_isPrime_algebraMap_quotient_injective`: an injective integral algebra over a
  domain has a prime lying over the zero ideal.
* `AlgHom.injective_of_isIntegral`: every `R₀`-algebra homomorphism from an integral domain
  integral over `R₀` into a faithful `R₀`-algebra is injective.

## References

* Ported from T. Dupuy, T. Tucker and Z. Wang,
  [pcfawd-formalization](https://github.com/tdupu/pcfawd-formalization) at commit
  `a39c3781b9850b9f3d5cbc9920322a3b8e365ef2` (Apache-2.0),
  `lean/Pcf/Stacks/Purity/FiniteAlgebraIdempotents.lean`: `map_le_jacobson_of_isIntegral`
  generalises the algebra form of its `Pcf.Stacks.map_le_jacobson_bot_of_le_jacobson_of_isIntegral`
  from the zero ideals to arbitrary ideals.
-/

public section

namespace Ideal

variable {S T : Type*} [CommRing S] [CommRing T]

/-- An ideal `Q` of an algebra lying over a maximal ideal `P` of the base is contained in a maximal
ideal lying over `P`. The algebra need not be integral. -/
theorem exists_isMaximal_le_and_under_eq {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    {P : Ideal R} [hP : P.IsMaximal] {Q : Ideal S} (hQP : Q.under R = P) :
    ∃ M : Ideal S, M.IsMaximal ∧ Q ≤ M ∧ M.under R = P := by
  obtain ⟨M, hM, hQM⟩ := exists_le_maximal Q fun h ↦
    hP.ne_top (by rw [← hQP, h, under, comap_top])
  exact ⟨M, hM, hQM, (hP.eq_of_le (comap_ne_top _ hM.ne_top) (hQP ▸ comap_mono hQM)).symm⟩

/-- Lying over along an integral ring homomorphism `g : S →+* T`: a prime `P` of `S`
containing the kernel of `g` is the contraction along `g` of a prime of `T`. -/
theorem exists_comap_eq_of_isIntegral (P : Ideal S) [P.IsPrime]
    (g : S →+* T) (hg : g.IsIntegral) (hP : RingHom.ker g ≤ P) :
    ∃ Q : Ideal T, Q.IsPrime ∧ Q.comap g = P := by
  algebraize [g]
  obtain ⟨Q, -, hQ, hQP⟩ := exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal T)
    (by rwa [under_def, RingHom.algebraMap_toAlgebra, ← RingHom.ker_eq_comap_bot])
  exact ⟨Q, hQ, hQP⟩

/-- If `P` is the only prime of `T` above an ideal `p` of `R`, then `P.under S` is the only prime
of `S` above `p`, for any intermediate ring `S` over which `T` is integral and faithful. -/
theorem primesOver_eq_singleton_under_of_primesOver_eq_singleton {R : Type*} [CommRing R]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [Algebra.IsIntegral S T]
    [FaithfulSMul S T] {p : Ideal R} {P : Ideal T} (h : p.primesOver T = {P}) :
    p.primesOver S = {P.under S} := by
  obtain ⟨_, _⟩ : P ∈ p.primesOver T := h ▸ Set.mem_singleton P
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨inferInstance, inferInstance⟩, ?_⟩
  rintro Q ⟨_, _⟩
  obtain ⟨⟨Q', _, _⟩⟩ := nonempty_primesOver (S := T) Q
  have : Q'.LiesOver p := .trans Q' Q p
  have hQ' : Q' = P := Set.mem_singleton_iff.mp <| h ▸ ⟨inferInstance, inferInstance⟩
  rw [LiesOver.over (P := Q') (p := Q), hQ']

/-- Along an integral algebra `S → T`, let `K` be an ideal of `S` contained in the contraction of
an ideal `J` of `T`. Then the extension to `T` of an ideal of `S` contained in the Jacobson radical
of `K` is contained in the Jacobson radical of `J`. Taking `K = J.under S` gives the sharpest
form; taking `K` and `J` to be `⊥` gives the statement for the Jacobson radicals of the rings. -/
theorem map_le_jacobson_of_isIntegral [Algebra S T] [Algebra.IsIntegral S T] {I K : Ideal S}
    {J : Ideal T} (hKJ : K ≤ J.under S) (hI : I ≤ K.jacobson) :
    I.map (algebraMap S T) ≤ J.jacobson :=
  le_sInf fun M ⟨hJM, _⟩ ↦ map_le_iff_le_comap.mpr <| hI.trans <|
    sInf_le ⟨hKJ.trans (comap_mono hJM), IsMaximal.under S M⟩

/-- Along an integral algebra `S → B`, not necessarily commutative, the extension of an ideal in
the Jacobson radical of `S` lies in the Jacobson radical of `B`. For `x` in the ideal and `y ∈ B`,
the element `1 + y x` is the image of a unit of the commutative integral `S`-algebra
`S[X] ⧸ (p)`, where `p` is a monic polynomial killing `y`; there `x` lies in the Jacobson radical by
`map_le_jacobson_of_isIntegral`. -/
theorem map_le_ringJacobson_of_isIntegral {B : Type*} [Ring B] [Algebra S B]
    [Algebra.IsIntegral S B] {I : Ideal S} (hI : I ≤ Ring.jacobson S) :
    I.map (algebraMap S B) ≤ Ring.jacobson B := by
  refine map_le_iff_le_comap.mpr fun x hx ↦
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mpr fun y ↦ ?_
  obtain ⟨p, hp, hpy⟩ := Algebra.IsIntegral.isIntegral (R := S) y
  have := hp.finite_adjoinRoot
  let f : AdjoinRoot p →ₐ[S] B := Quotient.liftₐ _ (Polynomial.aeval y) fun q hq ↦ by
    obtain ⟨r, rfl⟩ := mem_span_singleton'.mp hq
    rw [map_mul, Polynomial.aeval_def (R := S) y p, hpy, mul_zero]
  have hxJ : algebraMap S (AdjoinRoot p) x ∈ Ring.jacobson (AdjoinRoot p) :=
    jacobson_bot (R := AdjoinRoot p) ▸ map_le_jacobson_of_isIntegral bot_le
      (hI.trans_eq jacobson_bot.symm) (mem_map_of_mem _ hx)
  have hfy : f (AdjoinRoot.root p) = y := Polynomial.aeval_X y
  have := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hxJ (AdjoinRoot.root p)).map f
  rwa [map_add, map_one, map_mul, AlgHom.commutes, hfy] at this

/-- Along an integral algebra over a local ring, every maximal ideal contracts to the maximal
ideal. -/
theorem comap_eq_maximalIdeal_of_isIntegral {R : Type*} [CommRing R] [IsLocalRing R]
    [Algebra R S] [Algebra.IsIntegral R S] (P : Ideal S) [P.IsMaximal] :
    P.comap (algebraMap R S) = IsLocalRing.maximalIdeal R :=
  IsLocalRing.eq_maximalIdeal (IsMaximal.under R P)

/-- For an integral algebra `S` over a local ring `R`, every maximal ideal of `S` lies over the
maximal ideal of `R`. In particular, when `S` is local, so does `maximalIdeal S`; unlike Mathlib's
instance for that case, this needs no `IsLocalHom (algebraMap R S)`: the contraction of a maximal
ideal is maximal by integrality. -/
instance liesOver_maximalIdeal_of_isIntegral {R : Type*} [CommRing R] [IsLocalRing R]
    [Algebra R S] [Algebra.IsIntegral R S] (P : Ideal S) [P.IsMaximal] :
    P.LiesOver (IsLocalRing.maximalIdeal R) :=
  ⟨(comap_eq_maximalIdeal_of_isIntegral P).symm⟩

/-- **An ideal over zero above an algebraic component is minimal.** Let `B` be a `P`-algebra, `p` a
minimal prime of `B` with `B ⧸ p` algebraic over `P`, and `q ≥ p` an ideal of `B` lying over the
zero ideal of `P`. Then `q = p`, so `q` is a minimal prime: an ideal strictly above `p` contains a
nonzero element of `B ⧸ p` algebraic over `P`, and hence a nonzero element of `P`. -/
theorem mem_minimalPrimes_of_under_eq_bot_of_isAlgebraic_quotient {P B : Type*} [CommRing P]
    [CommRing B] [Algebra P B] {p : Ideal B} (hp : p ∈ minimalPrimes B)
    [Algebra.IsAlgebraic P (B ⧸ p)] {q : Ideal B} (hpq : p ≤ q) (hq : q.under P = ⊥) :
    q ∈ minimalPrimes B := by
  have := hp.1.1
  -- The image of `q` in `B ⧸ p` lies over the zero ideal of `P`, like `q`.
  have hq' : (q.map (Quotient.mk p)).under P = ⊥ := by
    rw [← under_under (B := B), under, under, Quotient.algebraMap_eq, comap_map_mk hpq]
    exact hq
  suffices q ≤ p from (le_antisymm this hpq) ▸ hp
  intro d hd
  by_contra hdp
  -- The image of `d` in the domain `B ⧸ p` is nonzero and algebraic over `P`.
  have hd0 : Quotient.mk p d ≠ 0 := by rwa [ne_eq, Quotient.eq_zero_iff_mem]
  exact under_ne_bot_of_algebraic_mem hd0 (mem_map_of_mem _ hd)
    (Algebra.IsAlgebraic.isAlgebraic _) hq'

/-- **Primes over a minimal prime are minimal.** Along an integral algebra `R → S`, a prime `Q` of
`S` lying over a prime `P` minimal over an ideal `I` of `R` is minimal over `I S`. -/
theorem mem_minimalPrimes_map_of_liesOver {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] {I P : Ideal R} (hP : P ∈ I.minimalPrimes) (Q : Ideal S) [Q.IsPrime]
    [Q.LiesOver P] : Q ∈ (I.map (algebraMap R S)).minimalPrimes := by
  -- A prime between `I S` and `Q` contracts to a prime between `I` and `P`, hence to `P`, and `Q`
  -- is minimal over `P S` by incomparability.
  obtain rfl := Q.over_def P
  refine ⟨⟨‹_›, map_le_of_le_comap hP.1.2⟩, fun Q' hQ' hQ'Q ↦ ?_⟩
  have : Q'.IsPrime := hQ'.1
  have hle : Q.under R ≤ Q'.under R :=
    hP.2 ⟨comap_isPrime Q' _, le_comap_of_map_le hQ'.2⟩ (comap_mono hQ'Q)
  exact (IsIntegral.mem_minimalPrimes_map_under Q).2 ⟨this, map_le_of_le_comap hle⟩ hQ'Q

/-- An integral algebra `S` over a domain `R` with injective structure map has a prime `q` lying
over the zero ideal: the domain `S ⧸ q` is still an `R`-algebra with injective structure map. -/
theorem exists_isPrime_algebraMap_quotient_injective {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [Algebra R S] [Algebra.IsIntegral R S] (h : Function.Injective (algebraMap R S)) :
    ∃ q : Ideal S, q.IsPrime ∧ Function.Injective (algebraMap R (S ⧸ q)) := by
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 h
  obtain ⟨q, -, hq, hqR⟩ := exists_ideal_over_prime_of_isIntegral (⊥ : Ideal R) (⊥ : Ideal S)
    (under_bot R S).le
  refine ⟨q, hq, (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_⟩
  rw [← Quotient.mk_algebraMap, Quotient.eq_zero_iff_mem, ← mem_under, hqR] at ha
  exact mem_bot.1 ha

end Ideal

/-- **The Jacobson radical of an integral algebra over a local ring.** Let `R` be a local ring with
maximal ideal `m` and `A` a commutative integral `R`-algebra. The Jacobson radical of `A` is the
radical of `m A`. -/
theorem TauCeti.Ring.radical_map_maximalIdeal_eq_jacobson (R A : Type*) [CommRing R]
    [IsLocalRing R] [CommRing A] [Algebra R A] [Algebra.IsIntegral R A] :
    ((IsLocalRing.maximalIdeal R).map (algebraMap R A)).radical = Ring.jacobson A := by
  refine le_antisymm ((Ring.isRadical_jacobson A).radical_le_iff.mpr
    (Ideal.map_le_ringJacobson_of_isIntegral (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge)) ?_
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun p ⟨hmp, hp⟩ ↦ ?_
  have hm : IsLocalRing.maximalIdeal R = p.under R :=
    (IsLocalRing.maximalIdeal.isMaximal R).eq_of_le (hp.comap _).ne_top
      (Ideal.map_le_iff_le_comap.mp hmp)
  have : (p.under R).IsMaximal := hm ▸ IsLocalRing.maximalIdeal.isMaximal R
  have : p.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under p this
  exact Ring.jacobson_le_of_isMaximal p

/-- Along an integral algebra `R → S` of local rings, the radical of the extended maximal ideal
`𝔪_R S` is `𝔪_S`: the closed point of `Spec S` is the unique prime over `𝔪_R`. -/
theorem TauCeti.radical_map_maximalIdeal_of_isIntegral {R S : Type*} [CommRing R]
    [IsLocalRing R] [CommRing S] [IsLocalRing S] [Algebra R S] [Algebra.IsIntegral R S] :
    ((IsLocalRing.maximalIdeal R).map (algebraMap R S)).radical =
      IsLocalRing.maximalIdeal S :=
  (Ring.radical_map_maximalIdeal_eq_jacobson R S).trans (IsLocalRing.ringJacobson_eq_maximalIdeal S)

/-- An integral algebra over a local ring is local exactly when the radical of the
extended maximal ideal is maximal. -/
theorem TauCeti.isLocalRing_iff_isMaximal_radical_map_maximalIdeal {R B : Type*}
    [CommRing R] [IsLocalRing R] [CommRing B] [Algebra R B] [Algebra.IsIntegral R B] :
    IsLocalRing B ↔ ((IsLocalRing.maximalIdeal R).map (algebraMap R B)).radical.IsMaximal := by
  constructor
  · intro h
    rw [radical_map_maximalIdeal_of_isIntegral]
    exact IsLocalRing.maximalIdeal.isMaximal B
  · intro h
    refine .of_unique_max_ideal ⟨_, h, fun P hP ↦ (h.eq_of_le hP.ne_top ?_).symm⟩
    exact hP.isPrime.radical_le_iff.mpr (Ideal.map_le_iff_le_comap.mpr
      (Ideal.comap_eq_maximalIdeal_of_isIntegral P).ge)

/-- Every `R₀`-algebra homomorphism from an integral domain `R` integral over `R₀` into a faithful
`R₀`-algebra `S` is injective. -/
theorem AlgHom.injective_of_isIntegral {R₀ R S : Type*} [CommRing R₀] [CommRing R] [IsDomain R]
    [Algebra R₀ R] [Algebra.IsIntegral R₀ R] [Ring S] [Algebra R₀ S] [FaithfulSMul R₀ S]
    (φ : R →ₐ[R₀] S) : Function.Injective φ := by
  have : Nontrivial R₀ := RingHom.domain_nontrivial (algebraMap R₀ R)
  exact (RingHom.injective_iff_ker_eq_bot (φ : R →+* S)).mpr <|
    (RingHom.ker_eq_comap_bot (φ : R →+* S)).trans (Ideal.eq_bot_of_liesOver_bot R₀ _)

/-- If a prime element `p` of `B` divides a power of `d` in an integral extension `A` of `B`, then
`p` divides `d` in `B`. -/
theorem Prime.dvd_of_algebraMap_dvd_algebraMap_pow {B A : Type*} [CommRing B] [CommRing A]
    [Algebra B A] [Algebra.IsIntegral B A] [FaithfulSMul B A] {p d : B} (hp : Prime p) {n : ℕ}
    (h : algebraMap B A p ∣ algebraMap B A d ^ n) : p ∣ d := by
  -- A prime ideal of `A` above the prime ideal `(p)` of `B` contains `d`.
  have hP : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  obtain ⟨⟨Q, hQ, hQp⟩⟩ := Ideal.nonempty_primesOver (S := A) (Ideal.span {p})
  have hpQ : p ∈ Q.under B := by
    rw [← hQp.over]
    exact Ideal.mem_span_singleton_self p
  rw [← Ideal.mem_span_singleton, hQp.over]
  exact hQ.mem_of_pow_mem n (Q.mem_of_dvd h hpQ)
