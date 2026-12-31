/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.WithConv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.Localization.GenericFinitePresentation

/-!
# Generic lifting of algebraically closed points

Let `f : A →ₐ[k] B` be an algebra homomorphism of finite presentation into a domain `B`, and let
`K` be an algebraically closed field over `k`. The kernel of `f` is a prime ideal, whose zero locus
is the closure of the image of `Spec B` in `Spec A`. A *generic* `K`-point of this closure lifts to
`B`: there is an element `a` outside the kernel of `f`, independent of `K`, such that every
`K`-point of `A` that vanishes on the kernel of `f` and does not vanish at `a` is the restriction of
a `K`-point of `B`.
Moreover the lift can be chosen away from the zero locus of any prescribed nonzero element of `B`.

By Chevalley's theorem the image of `Spec B` in `Spec A` is constructible, hence a finite union of
sets `V(g₁, …, gₙ) \ V(a)`. One of them contains the image of the generic point of `Spec B`, which
is the kernel of `f`, and therefore contains every prime in `V(ker f) \ V(a)`. A point whose kernel
lies in the image lifts by the Nullstellensatz.

If the image of `Spec B` in `Spec A` is closed, then every `K`-point of `A` that vanishes on the
kernel of `f` lifts to `B`. Here it is enough that `f` is of finite type, and `B` need not be a
domain.

For rational points over an algebraically closed field `k` this is recorded through the predicate
`Set.ContainsBasicOpenPoints S J` on a set `S` of rational points of `A` and an ideal `J` of
`A`: there is an element `g` outside `J` such that `S` contains every rational point which vanishes
on `J` and not at `g`. A set containing the image of the rational points of `Spec B` satisfies it
for the kernel of `f`.

## Main declarations

* `AlgHom.exists_comp_eq_of_isClosed_range_comap`: if the image is closed, all points that vanish on
  the kernel lift.
* `AlgHom.exists_notMem_ker_forall_exists_comp_eq`: generic points of the closure of the image
  lift.
* `AlgHom.exists_notMem_ker_forall_exists_comp_eq_and_apply_ne_zero`: the lift can be chosen with
  a nonzero value at a prescribed nonzero element.
* `Set.ContainsBasicOpenPoints`: a set of rational points contains the rational points of a
  basic open subset of the zero locus of an ideal, with its unfolding
  `Set.containsBasicOpenPoints_iff`.
* `AlgHom.containsBasicOpenPoints_ker`: over an algebraically closed field, a set of rational
  points containing the image of `Spec B` contains the rational points of a basic open subset of
  the closure of the image.
* `TauCeti.exists_ne_zero_smul_pow_eq_zero_of_forall_algHom_apply_eq_zero`: an element of a
  finite-type algebra over a domain that vanishes at every geometric generic point is nilpotent up
  to a nonzero element of the base.
* `TauCeti.exists_ne_zero_forall_exists_algHom_apply_ne_zero`: for a finite-type extension of
  domains, points of the base outside a hypersurface extend.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, Section 4.3 and Theorem 4.4.
* A. Borel, *Linear Algebraic Groups*, AG.10.2.
-/

public section

open WithConv

universe u v w x

namespace Set

variable {k : Type u} {A : Type v} [CommSemiring k] [Semiring A] [Algebra k A]

/-- A set `S` of rational points of a `k`-algebra `A` *contains basic open points* of an ideal `J`
if there is an element `g` outside `J` such that every rational point which vanishes on `J` and
not at `g` belongs to `S`. When `k` is a field and `A` is a commutative ring, this says that `S`
contains the rational points of the basic open subset of the closed subscheme cut out by `J` on
which `g` does not vanish. When moreover `J` is prime, this open subset is dense. -/
def ContainsBasicOpenPoints (S : Set (WithConv (A →ₐ[k] k))) (J : Ideal A) : Prop :=
  ∃ g ∉ J, ∀ z : WithConv (A →ₐ[k] k),
    J ≤ RingHom.ker (z.ofConv : A →+* k) → z.ofConv g ≠ 0 → z ∈ S

/-- A set of rational points contains basic open points of `J` exactly when it contains every
rational point vanishing on `J` and not at `g`, for some `g` outside `J`. -/
theorem containsBasicOpenPoints_iff {S : Set (WithConv (A →ₐ[k] k))} {J : Ideal A} :
    S.ContainsBasicOpenPoints J ↔ ∃ g ∉ J, ∀ z : WithConv (A →ₐ[k] k),
      J ≤ RingHom.ker (z.ofConv : A →+* k) → z.ofConv g ≠ 0 → z ∈ S :=
  Iff.rfl

/-- Containing basic open points of an ideal is monotone in the set of points. -/
theorem ContainsBasicOpenPoints.mono {S T : Set (WithConv (A →ₐ[k] k))} {J : Ideal A}
    (h : S.ContainsBasicOpenPoints J) (hST : S ⊆ T) : T.ContainsBasicOpenPoints J :=
  h.imp fun _ hg ↦ ⟨hg.1, fun z hz hzg ↦ hST (hg.2 z hz hzg)⟩

end Set

namespace AlgHom

variable {k : Type u} {A : Type v} {B : Type w}
variable [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- **Lifting of points to a map with closed image.** Let `f : A →ₐ[k] B` be of finite type, and
suppose that the image of the spectrum of `B` in the spectrum of `A` is closed. Then every point of
`A` with values in an algebraically closed field that vanishes on the kernel of `f` lifts to a point
of `B`. -/
theorem exists_comp_eq_of_isClosed_range_comap {K : Type x} [Field K] [Algebra k K] [IsAlgClosed K]
    (f : A →ₐ[k] B) (hft : f.FiniteType)
    (hf : IsClosed (Set.range (PrimeSpectrum.comap f.toRingHom))) (p : A →ₐ[k] K)
    (hp : RingHom.ker (f : A →+* B) ≤ RingHom.ker (p : A →+* K)) :
    ∃ q : B →ₐ[k] K, q.comp f = p := by
  -- The kernel of `p` is in the closure of the image, so it is in the image.
  obtain ⟨P, hP⟩ : (⟨RingHom.ker p.toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum A) ∈
      Set.range (PrimeSpectrum.comap f.toRingHom) := by
    rwa [← hf.closure_eq, PrimeSpectrum.closure_range_comap, PrimeSpectrum.mem_zeroLocus,
      SetLike.coe_subset_coe]
  exact exists_comp_eq_of_comap_eq_ker f hft p P hP

variable [IsDomain B]

/-- **Generic lifting of points.** Let `f : A →ₐ[k] B` be of finite presentation with `B` a
domain. There is an element `a` outside the kernel of `f` such that, for every algebraically
closed field `K` over `k`, every `K`-valued point of `A` that vanishes on the kernel of `f` and not
at `a` lifts to a point of `B`. The element `a` does not depend on `K`. -/
theorem exists_notMem_ker_forall_exists_comp_eq (f : A →ₐ[k] B) (hf : f.FinitePresentation) :
    ∃ a ∉ RingHom.ker (f : A →+* B), ∀ {K : Type x} [Field K] [Algebra k K] [IsAlgClosed K]
      (p : A →ₐ[k] K), RingHom.ker (f : A →+* B) ≤ RingHom.ker (p : A →+* K) → p a ≠ 0 →
        ∃ q : B →ₐ[k] K, q.comp f = p := by
  obtain ⟨S, hS⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr
    (PrimeSpectrum.isConstructible_range_comap hf)
  -- The image of the generic point of `Spec B` lies in one of the basic constructible pieces.
  have hgen : PrimeSpectrum.comap f.toRingHom ⟨⊥, Ideal.isPrime_bot⟩ ∈ S.toSet :=
    hS ▸ Set.mem_range_self _
  obtain ⟨C, hC, hg, ha⟩ := Set.mem_iUnion₂.mp hgen
  -- The image of the generic point is the preimage of the zero ideal, which is the kernel of `f`
  -- by the definition of `RingHom.ker`.
  have hker : (PrimeSpectrum.comap f.toRingHom ⟨⊥, Ideal.isPrime_bot⟩).asIdeal =
      RingHom.ker (f : A →+* B) := rfl
  rw [PrimeSpectrum.mem_zeroLocus, hker] at hg
  rw [PrimeSpectrum.mem_zeroLocus, hker, Set.singleton_subset_iff] at ha
  refine ⟨C.f, ha, fun {K} _ _ _ p hp hpa ↦ ?_⟩
  have hmem : (⟨RingHom.ker p.toRingHom, RingHom.ker_isPrime p.toRingHom⟩ : PrimeSpectrum A) ∈
      Set.range (PrimeSpectrum.comap f.toRingHom) :=
    hS ▸ Set.mem_biUnion hC ⟨(PrimeSpectrum.mem_zeroLocus _ _).mpr (hg.trans hp),
      fun h ↦ hpa (h (Set.mem_singleton _))⟩
  obtain ⟨P, hP⟩ := hmem
  exact exists_comp_eq_of_comap_eq_ker f (RingHom.FiniteType.of_finitePresentation hf) p P hP

/-- **Generic lifting of points away from a hypersurface.** Let `f : A →ₐ[k] B` be of finite
presentation with `B` a domain, and let `t` be a nonzero element of `B`. There is an element `a`
outside the kernel of `f` such that, for every algebraically closed field `K` over `k`, every
`K`-valued point of `A` that vanishes on the kernel of `f` and not at `a` lifts to a point of `B`
that does not vanish at `t`. The element `a` does not depend on `K`. -/
theorem exists_notMem_ker_forall_exists_comp_eq_and_apply_ne_zero (f : A →ₐ[k] B)
    (hf : f.FinitePresentation) {t : B} (ht : t ≠ 0) :
    ∃ a ∉ RingHom.ker (f : A →+* B), ∀ {K : Type x} [Field K] [Algebra k K] [IsAlgClosed K]
      (p : A →ₐ[k] K), RingHom.ker (f : A →+* B) ≤ RingHom.ker (p : A →+* K) → p a ≠ 0 →
        ∃ q : B →ₐ[k] K, q.comp f = p ∧ q t ≠ 0 := by
  -- Apply the generic lifting to the composite with the localization away from `t`.
  have : IsDomain (Localization.Away t) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  let ι : B →ₐ[k] Localization.Away t := IsScalarTower.toAlgHom k B (Localization.Away t)
  have hι : Function.Injective ι :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  have hfp : (ι.comp f).FinitePresentation :=
    RingHom.FinitePresentation.comp (RingHom.finitePresentation_algebraMap.mpr
      (IsLocalization.Away.finitePresentation t)) hf
  have hker : RingHom.ker (ι.comp f : A →+* Localization.Away t) = RingHom.ker (f : A →+* B) :=
    RingHom.ker_comp_of_injective f.toRingHom (f := ι.toRingHom) hι
  obtain ⟨a, ha, h⟩ := exists_notMem_ker_forall_exists_comp_eq (ι.comp f) hfp
  refine ⟨a, hker ▸ ha, fun {K} _ _ _ p hp hpa ↦ ?_⟩
  obtain ⟨q, hq⟩ := h p (hker ▸ hp) hpa
  -- The image of `t` in the localization is a unit, so no point of the localization vanishes
  -- at it.
  have hunit : IsUnit (ι t) := by
    rw [IsScalarTower.toAlgHom_apply]
    exact IsLocalization.Away.algebraMap_isUnit t
  exact ⟨q.comp ι, (comp_assoc q ι f).trans hq, (hunit.map q).ne_zero⟩

/-- Let `φ : A →ₐ[k] B` be of finite presentation over an algebraically closed field `k`, with `B`
a domain. If every rational point in the image of `Spec B ⟶ Spec A` lies in `S`, then `S` contains
basic open points of the kernel of `φ`, which cuts out the closure of the image. -/
theorem containsBasicOpenPoints_ker {k : Type u} {A : Type v} {B : Type w} [Field k]
    [IsAlgClosed k] [CommRing A] [Algebra k A] [CommRing B] [IsDomain B] [Algebra k B]
    (φ : A →ₐ[k] B) (hφ : φ.FinitePresentation) {S : Set (WithConv (A →ₐ[k] k))}
    (hS : ∀ b : B →ₐ[k] k, toConv (b.comp φ) ∈ S) :
    S.ContainsBasicOpenPoints (RingHom.ker (φ : A →+* B)) := by
  obtain ⟨a, ha, h⟩ := φ.exists_notMem_ker_forall_exists_comp_eq hφ
  refine ⟨a, ha, fun z hz hza ↦ ?_⟩
  obtain ⟨b, hb⟩ := h z.ofConv hz hza
  simpa [hb] using hS b

end AlgHom

namespace TauCeti

open TensorProduct

private theorem exists_ne_zero_smul_pow_eq_zero_aux {A S L : Type*} (K : Type*)
    [CommRing A] [IsDomain A] [CommRing S] [Algebra A S] [Algebra.FiniteType A S]
    [Field L] [IsAlgClosed L] [Algebra A L] [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra K L] [IsScalarTower A K L] {x : S}
    (h : ∀ f : S →ₐ[A] L, f x = 0) : ∃ a : A, a ≠ 0 ∧ ∃ n : ℕ, a • x ^ n = 0 := by
  have : Algebra.FiniteType K (K ⊗[A] S) := .baseChange K
  -- The image of `x` in the generic fibre vanishes at every `L`-point, so it is nilpotent.
  obtain ⟨n, hn⟩ : IsNilpotent ((1 : K) ⊗ₜ[A] x) :=
    (forall_algHom_apply_eq_zero_iff_isNilpotent (k := K) (K := L) _).mp fun f ↦
      h ((f.restrictScalars A).comp Algebra.TensorProduct.includeRight)
  rw [Algebra.TensorProduct.tmul_pow, one_pow] at hn
  obtain ⟨a, ha⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors A)
    (TensorProduct.mk A K S 1)).mp hn
  rw [Submonoid.smul_def] at ha
  exact ⟨a, nonZeroDivisors.ne_zero a.property, n, ha⟩

/-- **Points of a finite-type algebra near the generic point.** Let `S` be an algebra of finite type
over a domain `A`, and let `L` be an algebraically closed field containing `A`. If an element of `S`
vanishes at every `A`-algebra homomorphism `S → L`, then one of its powers is killed by a nonzero
element `a` of `A`. In particular it vanishes at every point of `S` with values in a field in which
`a` is nonzero. -/
theorem exists_ne_zero_smul_pow_eq_zero_of_forall_algHom_apply_eq_zero {A S : Type*} (L : Type*)
    [CommRing A] [IsDomain A] [CommRing S] [Algebra A S] [Algebra.FiniteType A S]
    [Field L] [IsAlgClosed L] [Algebra A L] [FaithfulSMul A L] {x : S}
    (h : ∀ f : S →ₐ[A] L, f x = 0) : ∃ a : A, a ≠ 0 ∧ ∃ n : ℕ, a • x ^ n = 0 :=
  let : Algebra (FractionRing A) L := FractionRing.liftAlgebra A L
  have : IsScalarTower A (FractionRing A) L := FractionRing.isScalarTower_liftAlgebra A L
  exists_ne_zero_smul_pow_eq_zero_aux (FractionRing A) h

/-- **Generic points of a domain extend.** Let `B` be a domain of finite type over a subdomain `A`,
and let `t` be a nonzero element of `B`. There is a nonzero element `a` of `A` such that every
homomorphism from `A` to an algebraically closed field that does not vanish at `a` extends to a
homomorphism on `B` that does not vanish at `t`. -/
theorem exists_ne_zero_forall_exists_algHom_apply_ne_zero {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Algebra A B] [FaithfulSMul A B] [Algebra.FiniteType A B] {t : B}
    (ht : t ≠ 0) : ∃ a : A, a ≠ 0 ∧ ∀ {k : Type x} [Field k] [IsAlgClosed k] [Algebra A k],
      algebraMap A k a ≠ 0 → ∃ q : B →ₐ[A] k, q t ≠ 0 := by
  obtain ⟨r, hr, _⟩ := exists_finitePresentation_away_of_finiteType (R := A) (S := B)
  let C := Localization.Away (algebraMap A B r)
  have hr' : Submonoid.powers (algebraMap A B r) ≤ nonZeroDivisors B :=
    powers_le_nonZeroDivisors_of_noZeroDivisors
      (by simpa using (FaithfulSMul.algebraMap_injective A B).ne hr)
  have : IsDomain C := IsLocalization.isDomain_localization hr'
  have hBC : Function.Injective (algebraMap B C) := IsLocalization.injective C hr'
  have hAC : Function.Injective (algebraMap A C) := by
    rw [IsScalarTower.algebraMap_eq A B C]
    exact hBC.comp (FaithfulSMul.algebraMap_injective A B)
  obtain ⟨a, ha, h⟩ := (Algebra.ofId A C).exists_notMem_ker_forall_exists_comp_eq_and_apply_ne_zero
    (RingHom.finitePresentation_algebraMap.mpr inferInstance) (t := algebraMap B C t)
    (by simpa using hBC.ne ht)
  have hker : RingHom.ker (Algebra.ofId A C : A →+* C) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp hAC
  refine ⟨a, fun h0 ↦ ha (by simp [h0]), fun {k} _ _ _ hk ↦ ?_⟩
  obtain ⟨q, -, hq⟩ := h (Algebra.ofId A k) (hker ▸ bot_le) hk
  exact ⟨q.comp (IsScalarTower.toAlgHom A B C), hq⟩

end TauCeti
