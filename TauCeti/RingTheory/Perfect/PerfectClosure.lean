/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsPerfectClosure
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.Algebra.CharP.Frobenius.Flat
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.IsPRadical.Basic
import TauCeti.RingTheory.RingHom.Flat

/-!
# Perfect closures of flat algebras over a perfect ring

Let `A` be a perfect ring of exponential characteristic `p`, let `K` be a flat `A`-algebra, and let
`K → L` be a perfect closure of `K` in the sense of Mathlib's `IsPerfectClosure`, for instance
Mathlib's colimit perfection `PerfectClosure K p`. Then `L` is flat over `A`.

The main example is the perfect polynomial algebra `A[X_s ^ (1 / p ^ ∞) : s ∈ σ]`, the perfection
`PerfectClosure (MvPolynomial σ A) p`, which is therefore flat over `A`. Every map of perfect
rings `A → B` factors through the perfect polynomial algebra on the elements of `B`, followed by a
surjection onto `B` whose kernel is radical. Together these reduce statements about arbitrary maps
of perfect rings, such as the vanishing of `Tor_i^A(B, C)` for perfect `A`-algebras `B` and `C`
and `i > 0`, to quotients of perfect rings by radical ideals.

Over a base which is not perfect, flatness of Frobenius takes the place of perfectness: if the
Frobenius endomorphism of `K` is flat, then every perfect closure `K → L` is flat. For instance
the perfection of a regular ring of characteristic `p` is flat over it, by Kunz's theorem.

## Main results

* `PerfectRing.lift_surjective`: the lift of `j : K →+* M` along a `p`-radical map to a perfect
  ring is surjective when every element of `M` has a `p ^ n`-th power in the image of `j`; for
  instance, the perfection of a surjective ring map is surjective.
* `Module.Flat.of_isPerfectClosure`: a perfect closure of a flat algebra over a perfect ring is
  flat.
* `IsPerfectClosure.injective_of_flat_frobenius`: a perfect closure of a ring with flat
  Frobenius is injective.
* `RingHom.Flat.of_isPerfectClosure`: a perfect closure of a ring with flat Frobenius is flat
  over it.
* `RingHom.Flat.perfectClosureOf_comp`: the colimit perfection of a flat algebra over a perfect
  ring is flat.
* `TauCeti.flat_perfectClosureOf_comp_C`: the perfect polynomial algebra
  `PerfectClosure (MvPolynomial σ A) p` is flat over a perfect ring `A`.
* `TauCeti.exists_surjective_perfectClosure_mvPolynomial`: every map of perfect rings
  `A → B` factors through a perfect polynomial algebra over `A`, followed by a surjection with
  radical kernel.
* `TauCeti.exists_ringHom_perfectClosure_polynomial`: evaluation on the perfection of a polynomial
  ring `S[X]`, with values in a perfect ring.
* `Ideal.exists_ringHom_perfectField_ker_eq`: every prime ideal of a ring with `p = 0` is the
  kernel of a map to a perfect field of characteristic `p`.
* `TauCeti.exists_ringHom_perfectField`: every nonzero ring with `p = 0` has a map to such a field.
* `PrimeSpectrum.exists_ringHom_perfectField_comap_bot_eq`: every point of the spectrum of such a
  ring comes from a perfect field of characteristic `p`.
* `PrimeSpectrum.funext_of_forall_perfectField`: so functions on this spectrum are equal if they
  agree at the points defined by maps to perfect fields.
* `TauCeti.eq_zero_of_forall_map_perfectField_eq_zero`: an element of a reduced ring of
  characteristic `p` is zero if it vanishes in every perfect field.
* `RingHom.le_ker_iff_forall_perfectField`, `Ideal.eq_top_iff_forall_perfectField`: maps to such
  fields detect whether an ideal lies in the kernel of a map to a reduced ring, and whether it is
  the unit ideal.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*,
  Invent. Math. 209 (2017), Lemma 3.16 and its proof.
* [Stacks Project, Tag 00HK](https://stacks.math.columbia.edu/tag/00HK), the equational
  criterion for flatness.
-/

public section

open Module

universe u

section Lift

variable {K L M : Type*} [CommRing K] [CommRing L] [CommRing M] (i : K →+* L) (j : K →+* M)
  (p : ℕ) [ExpChar K p] [ExpChar L p] [PerfectRing L p] [ExpChar M p] [PerfectRing M p]
  [IsPRadical i p]

/-- Let `i : K →+* L` be `p`-radical with `L` perfect. If every element of the perfect ring `M`
has a `p ^ n`-th power in the image of `j : K →+* M`, then the lift `L →+* M` of `j` is
surjective. For instance, the perfection of a surjective ring map is surjective. -/
theorem PerfectRing.lift_surjective (hj : ∀ x : M, ∃ (n : ℕ) (y : K), j y = x ^ p ^ n) :
    Function.Surjective (PerfectRing.lift i j p) := fun x ↦ by
  obtain ⟨n, y, hy⟩ := hj x
  refine ⟨(iterateFrobeniusEquiv L p n).symm (i y), ?_⟩
  rw [PerfectRing.lift_apply i j p _ n y ((iterateFrobeniusEquiv L p n).apply_symm_apply _).symm,
    hy]
  exact (iterateFrobeniusEquiv M p n).symm_apply_apply x

end Lift

namespace Module.Flat

variable {A K L : Type*} [CommRing A] [CommRing K] [CommRing L] [Algebra A K] [Algebra A L]
  [Algebra K L] [IsScalarTower A K L] (p : ℕ) [ExpChar A p] [PerfectRing A p]
  [ExpChar L p] [PerfectRing L p] [IsPerfectClosure (algebraMap K L) p]

include p in
/-- A perfect closure of a flat algebra over a perfect ring is flat: if `A` is a perfect ring of
exponential characteristic `p`, `K` is a flat `A`-algebra and `K → L` is a perfect closure of `K`,
then `L` is a flat `A`-module. -/
theorem of_isPerfectClosure [Module.Flat A K] : Module.Flat A L := by
  -- We use the equational criterion for flatness. A relation `∑ fⱼ zⱼ = 0` in `L` becomes, after
  -- raising it to a power `p ^ N`, a relation `∑ fⱼ ^ p ^ N yⱼ = 0` in `K` with `zⱼ ^ p ^ N` the
  -- image of `yⱼ`, since the kernel of `K → L` consists of `p`-nilpotent elements. Flatness of
  -- `K` makes this relation trivial, and the `p ^ N`-th roots, which exist in `A` and in `L`, of
  -- the coefficients and generators of that trivialization trivialize the original relation.
  -- `K` lies between `A` and `L`, so it has exponential characteristic `p` as well.
  have : ExpChar K p := by
    cases ‹ExpChar L p› with
    | zero => have := (algebraMap K L).charZero; exact .zero
    | prime hp =>
      have hA := (expChar_prime_iff (R := A) hp).1 ‹ExpChar A p›
      have : CharP K p := by
        refine ⟨fun n ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
        · refine (CharP.cast_eq_zero_iff L p n).1 ?_
          rw [← map_natCast (algebraMap K L), h, map_zero]
        · rw [← map_natCast (algebraMap A K), (CharP.cast_eq_zero_iff A p n).2 h, map_zero]
      exact .prime hp
  refine of_forall_isTrivialRelation fun {l f z} hfz ↦ ?_
  obtain ⟨n, y, hy⟩ := IsPRadical.pow_mem_of_finite (algebraMap K L) p z
  -- The `p ^ n`-th power of the relation is the image of `∑ fⱼ ^ p ^ n • yⱼ`, which is therefore
  -- `p`-nilpotent.
  have hker : ∑ j, f j ^ p ^ n • y j ∈ pNilradical K p := by
    refine IsPRadical.ker_le (algebraMap K L) p ?_
    rw [RingHom.mem_ker, map_sum]
    simp_rw [algebraMap.coe_smul, hy, ← smul_pow, ← sum_pow_char_pow, hfz,
      zero_pow (expChar_pow_pos L p n).ne']
  obtain ⟨k, hk⟩ := mem_pNilradical.1 hker
  -- A relation in `K` between the `p ^ k`-th powers of the `yⱼ`, which flatness trivializes.
  have hrel : ∑ j, f j ^ p ^ (n + k) • y j ^ p ^ k = 0 := by
    rw [← hk, sum_pow_char_pow]
    simp_rw [smul_pow, ← pow_mul, ← pow_add]
  obtain ⟨m, a, w, hyw, ha⟩ := isTrivialRelation_of_sum_smul_eq_zero (R := A) (M := K) hrel
  simp only at hyw ha
  -- Taking `p ^ (n + k)`-th roots of this trivialization trivializes the relation in `L`.
  have hA (x : A) : (iterateFrobeniusEquiv A p (n + k)).symm x ^ p ^ (n + k) = x := by
    rw [← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]
  have hL (x : L) : (iterateFrobeniusEquiv L p (n + k)).symm x ^ p ^ (n + k) = x := by
    rw [← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]
  refine ⟨m, fun j i ↦ (iterateFrobeniusEquiv A p (n + k)).symm (a j i),
    fun i ↦ (iterateFrobeniusEquiv L p (n + k)).symm (algebraMap K L (w i)), fun j ↦ ?_,
    fun i ↦ ?_⟩
  · apply (iterateFrobeniusEquiv L p (n + k)).injective
    simp_rw [iterateFrobeniusEquiv_def, sum_pow_char_pow, smul_pow, hA, hL,
      ← algebraMap.coe_smul, ← map_sum, ← hyw, map_pow, hy, ← pow_mul, ← pow_add]
  · apply (iterateFrobeniusEquiv A p (n + k)).injective
    simp_rw [iterateFrobeniusEquiv_def, sum_pow_char_pow, mul_pow, hA,
      zero_pow (expChar_pow_pos A p (n + k)).ne']
    exact ha i

end Module.Flat

section FlatFrobenius

variable {K L : Type*} [CommRing K] [CommRing L] (i : K →+* L) (p : ℕ) [ExpChar K p]
  [ExpChar L p] [PerfectRing L p] [IsPerfectClosure i p]

/-- A perfect closure of a ring with flat Frobenius is injective: its kernel is the
`p`-nilradical, which vanishes because flat Frobenius is injective. -/
theorem IsPerfectClosure.injective_of_flat_frobenius (hF : (frobenius K p).Flat) :
    Function.Injective i :=
  (RingHom.injective_iff_ker_eq_bot _).2 <| by
    rw [IsPerfectClosure.ker_eq i p,
      pNilradical_eq_bot_of_frobenius_inj K p (TauCeti.injective_frobenius_of_flat p hF)]

/-- A perfect closure of a ring with flat Frobenius is flat: if `K` has exponential characteristic
`p` and its Frobenius endomorphism is flat, then every perfect closure `i : K →+* L` is flat. -/
theorem RingHom.Flat.of_isPerfectClosure (hF : (frobenius K p).Flat) : i.Flat := by
  -- We use the equational criterion for flatness. A relation `∑ fⱼ zⱼ = 0` in `L` becomes, after
  -- raising it to a power `p ^ N`, a relation `∑ fⱼ ^ p ^ N yⱼ = 0` in `K`, that is, a relation
  -- for the `N`-th iterate of Frobenius. That iterate is flat, so the relation is trivial, and
  -- the `p ^ N`-th roots in `L` of the elements of that trivialization trivialize the original
  -- relation; the coefficients stay in `K`.
  algebraize [i]
  refine Module.Flat.of_forall_isTrivialRelation fun {l f z} hfz ↦ ?_
  simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra] at hfz
  obtain ⟨n, y, hy⟩ := IsPRadical.pow_mem_of_finite i p z
  -- The `p ^ n`-th power of the relation is the image of `∑ fⱼ ^ p ^ n yⱼ`, which is therefore
  -- `p`-nilpotent.
  have hker : ∑ j, f j ^ p ^ n * y j ∈ pNilradical K p := by
    refine IsPRadical.ker_le i p ?_
    rw [RingHom.mem_ker, map_sum]
    simp only [map_mul, map_pow, hy, ← mul_pow, ← sum_pow_char_pow, hfz,
      zero_pow (expChar_pow_pos L p n).ne']
  obtain ⟨k, hk⟩ := mem_pNilradical.1 hker
  have hrel : ∑ j, iterateFrobenius K p (n + k) (f j) * y j ^ p ^ k = 0 := by
    rw [← hk, sum_pow_char_pow]
    simp_rw [iterateFrobenius_def, mul_pow, ← pow_mul, ← pow_add]
  obtain ⟨m, a, w, hyw, ha⟩ :=
    (TauCeti.flat_iterateFrobenius p hF (n + k)).exists_eq_sum_mul_of_sum_mul_eq_zero hrel
  have hL (x : L) : (iterateFrobeniusEquiv L p (n + k)).symm x ^ p ^ (n + k) = x := by
    rw [← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]
  refine ⟨m, a, fun i' ↦ (iterateFrobeniusEquiv L p (n + k)).symm (i (w i')), fun j ↦ ?_, ha⟩
  simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  apply (iterateFrobeniusEquiv L p (n + k)).injective
  simp_rw [iterateFrobeniusEquiv_def, sum_pow_char_pow, mul_pow, hL, ← map_pow, ← map_mul,
    ← map_sum, pow_add, pow_mul, ← hy, ← map_pow, hyw, iterateFrobenius_def]
  simp only [← pow_mul, ← pow_add]

end FlatFrobenius

section PerfectClosure

variable {A K : Type*} [CommRing A] [CommRing K] (p : ℕ) [Fact p.Prime] [ExpChar A p]
  [PerfectRing A p] [CharP K p]

/-- The colimit perfection of a flat algebra over a perfect ring is flat: if `f : A →+* K` is flat
and `A` is perfect of exponential characteristic `p`, then `A → PerfectClosure K p` is flat. -/
theorem RingHom.Flat.perfectClosureOf_comp {f : A →+* K} (hf : f.Flat) :
    ((PerfectClosure.of K p).comp f).Flat := by
  algebraize [f, PerfectClosure.of K p, (PerfectClosure.of K p).comp f]
  -- `algebraMap K (PerfectClosure K p)` is `PerfectClosure.of K p` by `algebraize`.
  have : IsPerfectClosure (algebraMap K (PerfectClosure K p)) p := PerfectClosure.isPRadical K p
  exact Module.Flat.of_isPerfectClosure (K := K) p

end PerfectClosure

namespace TauCeti

/-- The perfect polynomial algebra `A[X_s ^ (1 / p ^ ∞) : s ∈ σ]`, the colimit perfection of
`MvPolynomial σ A`, is flat over a perfect ring `A` of characteristic `p`. -/
theorem flat_perfectClosureOf_comp_C (A σ : Type*) [CommRing A] (p : ℕ)
    [Fact p.Prime] [CharP A p] [PerfectRing A p] :
    ((PerfectClosure.of (MvPolynomial σ A) p).comp MvPolynomial.C).Flat :=
  RingHom.Flat.perfectClosureOf_comp p <| by
    rw [← MvPolynomial.algebraMap_eq, RingHom.flat_algebraMap_iff]
    infer_instance

/-- Every map `f : A →+* B` to a perfect ring of characteristic `p` factors through the perfect
polynomial algebra over `A` on the elements of `B`: there is a surjection
`PerfectClosure (MvPolynomial B A) p →+* B` with radical kernel which restricts to `f` on `A`. -/
theorem exists_surjective_perfectClosure_mvPolynomial {A B : Type*} [CommRing A]
    [CommRing B] (p : ℕ) [Fact p.Prime] [CharP A p] [CharP B p] [PerfectRing B p] (f : A →+* B) :
    ∃ g : PerfectClosure (MvPolynomial B A) p →+* B, Function.Surjective g ∧
      g.comp ((PerfectClosure.of (MvPolynomial B A) p).comp MvPolynomial.C) = f ∧
      (RingHom.ker g).IsRadical := by
  let g := PerfectRing.lift (PerfectClosure.of (MvPolynomial B A) p)
    (MvPolynomial.eval₂Hom f id) p
  have hg (x : MvPolynomial B A) : g (PerfectClosure.of _ p x) = MvPolynomial.eval₂Hom f id x :=
    PerfectRing.lift_comp_apply _ _ p x
  have hsurj : Function.Surjective g := fun b ↦
    ⟨PerfectClosure.of _ p (MvPolynomial.X b), by rw [hg, MvPolynomial.eval₂Hom_X', id]⟩
  have := isReduced_of_perfectRing B p
  exact ⟨g, hsurj, RingHom.ext fun a ↦ by simp [hg],
    (RingHom.ker_isRadical_iff_reduced_of_surjective hsurj).2 this⟩

/-- **Evaluation on the perfection of `S[X]`.** Let `φ : S →+* K` be a map to a perfect ring, where
`S` and `K` have characteristic `p`. For every `c : K` there is a map from the perfection of
`S[X]` to `K` which restricts to `φ` on `S` and sends `X` to `c`. -/
theorem exists_ringHom_perfectClosure_polynomial {S K : Type*} [CommRing S] [CommRing K] (p : ℕ)
    [Fact p.Prime] [CharP S p] [CharP K p] [PerfectRing K p] (φ : S →+* K) (c : K) :
    ∃ ψ : PerfectClosure (Polynomial S) p →+* K,
      ψ.comp ((PerfectClosure.of (Polynomial S) p).comp Polynomial.C) = φ ∧
        ψ (PerfectClosure.of (Polynomial S) p Polynomial.X) = c := by
  let ψ : PerfectClosure (Polynomial S) p →+* K :=
    PerfectRing.lift (PerfectClosure.of (Polynomial S) p) (Polynomial.eval₂RingHom φ c) p
  have h (q : Polynomial S) : ψ (PerfectClosure.of _ p q) = q.eval₂ φ c :=
    PerfectRing.lift_comp_apply _ _ p q
  exact ⟨ψ, RingHom.ext fun s ↦ by simp [h], by simp [h]⟩

/-- Every prime ideal `P` of a ring `A` with `p = 0` is the kernel of a ring map from `A` to a
perfect field of characteristic `p` in the universe of `A`, namely the perfection of the residue
field of `P`. -/
theorem _root_.Ideal.exists_ringHom_perfectField_ker_eq {A : Type u} [CommRing A] (P : Ideal A)
    [P.IsPrime] {p : ℕ} [Fact p.Prime] (hp : (p : A) = 0) :
    ∃ (K : Type u) (_ : Field K) (_ : CharP K p) (_ : PerfectRing K p) (φ : A →+* K),
      RingHom.ker φ = P := by
  have : CharP P.ResidueField p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr <| by
    rw [← map_natCast (algebraMap A P.ResidueField), hp, map_zero]
  refine ⟨PerfectClosure P.ResidueField p, inferInstance, inferInstance, inferInstance,
    (PerfectClosure.of P.ResidueField p).comp (algebraMap A P.ResidueField), ?_⟩
  rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.ker_algebraMap_residueField]

/-- Every nonzero ring with `p = 0` has a map to a perfect field of characteristic `p`. -/
theorem exists_ringHom_perfectField {A : Type u} [CommRing A] [Nontrivial A] {p : ℕ}
    [Fact p.Prime] (hp : (p : A) = 0) :
    ∃ (K : Type u) (_ : Field K) (_ : CharP K p) (_ : PerfectRing K p), Nonempty (A →+* K) :=
  let ⟨𝔪, _⟩ := Ideal.exists_maximal A
  let ⟨K, i₁, i₂, i₃, φ, _⟩ := 𝔪.exists_ringHom_perfectField_ker_eq hp
  ⟨K, i₁, i₂, i₃, ⟨φ⟩⟩

/-- Every point of the spectrum of a ring `A` with `p = 0` is the image of the point of `Spec K`
under a map from `A` to a perfect field `K` of characteristic `p`. -/
theorem _root_.PrimeSpectrum.exists_ringHom_perfectField_comap_bot_eq {A : Type u} [CommRing A]
    (x : PrimeSpectrum A) {p : ℕ} [Fact p.Prime] (hp : (p : A) = 0) :
    ∃ (K : Type u) (_ : Field K) (_ : CharP K p) (_ : PerfectRing K p) (φ : A →+* K),
      PrimeSpectrum.comap φ ⊥ = x :=
  let ⟨K, i₁, i₂, i₃, φ, hφ⟩ := x.asIdeal.exists_ringHom_perfectField_ker_eq hp
  ⟨K, i₁, i₂, i₃, φ, PrimeSpectrum.ext hφ⟩

/-- **Perfect fields detect equality of functions on the spectrum.** Two functions on the spectrum
of a ring `A` with `p = 0` are equal as soon as they agree at the points defined by maps from `A` to
perfect fields of characteristic `p`. The perfect fields may be taken in the universe of `A`. -/
theorem _root_.PrimeSpectrum.funext_of_forall_perfectField {A : Type u} [CommRing A] {p : ℕ}
    [Fact p.Prime] (hp : (p : A) = 0) {X : Sort*} {f g : PrimeSpectrum A → X}
    (h : ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A →+* K),
      f (PrimeSpectrum.comap φ ⊥) = g (PrimeSpectrum.comap φ ⊥)) : f = g := by
  ext x
  obtain ⟨K, _, _, _, φ, rfl⟩ := x.exists_ringHom_perfectField_comap_bot_eq hp
  exact h φ

/-- **Perfect fields detect elements of a reduced ring.** In a reduced ring `A` with `p = 0`, an
element which vanishes under every ring map from `A` to a perfect field of characteristic `p` is
zero. The perfect fields may be taken in the universe of `A`: the perfections of the residue fields
of `A` suffice. -/
theorem eq_zero_of_forall_map_perfectField_eq_zero {A : Type u} [CommRing A] [IsReduced A] (p : ℕ)
    [Fact p.Prime] (hp : (p : A) = 0) {a : A}
    (h : ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A →+* K), φ a = 0) :
    a = 0 := by
  refine (nilpotent_iff_mem_prime.mpr fun P hP ↦ ?_).eq_zero
  obtain ⟨K, _, _, _, φ, rfl⟩ := P.exists_ringHom_perfectField_ker_eq hp
  exact h φ

/-- **Perfect fields detect the kernel of a map to a reduced ring.** For a ring map `f : A → B` to a
reduced ring with `p = 0`, an ideal of `A` is contained in the kernel of `f` exactly when it is
contained in the kernels of the composites of `f` with the maps from `B` to perfect fields of
characteristic `p`. -/
theorem _root_.RingHom.le_ker_iff_forall_perfectField {A : Type*} {B : Type u} [Semiring A]
    [CommRing B] [IsReduced B] {p : ℕ} [Fact p.Prime] (hp : (p : B) = 0) (f : A →+* B)
    {I : Ideal A} :
    I ≤ RingHom.ker f ↔ ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : B →+* K),
      I ≤ RingHom.ker (φ.comp f) := by
  refine ⟨fun h K _ _ _ φ a ha ↦ ?_, fun h a ha ↦
    eq_zero_of_forall_map_perfectField_eq_zero p hp fun K _ _ _ φ ↦ h φ ha⟩
  rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp (h ha), map_zero]

/-- **Perfect fields detect proper ideals.** An ideal of a ring `A` with `p = 0` is the unit ideal
exactly when it is not contained in the kernel of any map from `A` to a perfect field of
characteristic `p`. -/
theorem _root_.Ideal.eq_top_iff_forall_perfectField {A : Type u} [CommRing A] {p : ℕ}
    [Fact p.Prime] (hp : (p : A) = 0) {J : Ideal A} :
    J = ⊤ ↔ ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A →+* K),
      ¬ J ≤ RingHom.ker φ := by
  refine ⟨fun h K _ _ _ φ hle ↦ RingHom.ker_ne_top φ (top_le_iff.mp (h.ge.trans hle)), fun h ↦ ?_⟩
  by_contra hJ
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hJ
  obtain ⟨K, _, _, _, φ, hφ⟩ := 𝔪.exists_ringHom_perfectField_ker_eq hp
  exact h φ (hle.trans hφ.ge)

end TauCeti
