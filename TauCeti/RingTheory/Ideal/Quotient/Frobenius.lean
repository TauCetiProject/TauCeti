/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Perfection
public import TauCeti.RingTheory.Ideal.Quotient.PowLift
public import TauCeti.RingTheory.Ideal.Span.Basic
public import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.RingTheory.IntegralClosure.PRootClosure

/-!
# Frobenius between quotient rings

Let `A` be a commutative ring, `p` a prime and `I, J` ideals of `A` with `p ∈ J` and `x ^ p ∈ J`
for every `x ∈ I`. Then `x ↦ x ^ p` induces a ring homomorphism `A ⧸ I →+* A ⧸ J`: it is the
`p`-th power map `TauCeti.powRingHom` of `A ⧸ J`, in which `p` vanishes, composed with the
projection `A → A ⧸ J` (`Ideal.Quotient.powMk`), and it kills `I`. No ring in sight need have
characteristic `p`, so this is not an instance of Mathlib's `frobenius`.

The main case is `I = (ϖ)` and `J = (ϖ ^ p)` for an element `ϖ` with `ϖ ^ p ∣ p`, the map
`A ⧸ ϖ → A ⧸ ϖ ^ p` whose bijectivity on the power-bounded subring defines perfectoid Tate rings
(Scholze, *Étale cohomology of diamonds*, Definition 3.1). When `A` is integrally closed in a ring
in which `ϖ` becomes a unit, this map is automatically injective. When `ϖ` is a nonzerodivisor,
injectivity is equivalent to `A` being `p`-root closed in `A[1/ϖ]`.

When moreover `J ≤ I`, the reduction `A ⧸ J → A ⧸ I` and `frobeniusQuot` compose, in either
order, to the `p`-th power map. Hence the kernel `I ⧸ J` of the reduction is invisible to maps out
of a perfect monoid or a perfect ring of characteristic `p`: such maps into `A ⧸ I` lift uniquely
to `A ⧸ J`. This is how maps from perfect rings into `A ⧸ 𝔡`, for an ideal `𝔡` of elements whose
`p`-th powers are divisible by `p`, reduce to maps into `A ⧸ p`.

## Main definitions

* `Ideal.frobeniusQuot`: the ring homomorphism `A ⧸ I →+* A ⧸ J`, `[x] ↦ [x ^ p]`.
* `TauCeti.frobeniusModPow`: its specialisation `A ⧸ (ϖ) →+* A ⧸ (ϖ ^ p)` for `ϖ ^ p ∣ p`.

## Main results

* `Ideal.frobeniusQuot_surjective_iff`, `Ideal.frobeniusQuot_injective_iff`: elementwise forms of
  surjectivity and injectivity.
* `Ideal.frobeniusQuot_factor`, `Ideal.factor_frobeniusQuot`: for `J ≤ I`, both composites with
  the reduction `A ⧸ J → A ⧸ I` are the `p`-th power maps.
* `Ideal.bijective_factor_comp_monoidHom`, `Ideal.bijective_factor_comp_ringHom`: for `J ≤ I`,
  composition with the reduction `A ⧸ J → A ⧸ I` is a bijection on monoid maps out of a perfect
  monoid, and on ring maps out of a perfect ring of characteristic `p`.
* `Ideal.bijective_mk_comp_ringHom`: the same for ring maps and `A → A ⧸ I`, when `p = 0` in `A`.
* `TauCeti.frobeniusModPow_surjective_iff`, `TauCeti.frobeniusModPow_injective_iff`: the same for
  `frobeniusModPow`, as divisibility conditions.
* `TauCeti.frobeniusModPow_comp_quotientMap`: `frobeniusModPow` is natural in ring homomorphisms
  `f : A →+* B`, for `ϖ` and its image `f ϖ`.
* `TauCeti.frobeniusModPow_injective`: `frobeniusModPow` is injective when `A` is integrally closed
  in an algebra in which `ϖ` is a unit.
* `TauCeti.frobeniusModPow_injective_iff_isPRootClosed`: for a nonzerodivisor `ϖ`,
  `frobeniusModPow` is injective exactly when `A` is `p`-root closed in `A[1/ϖ]`.
* `TauCeti.frobeniusModPow_surjective_of_isLocalization_atPrime`: surjectivity of
  `frobeniusModPow` passes to the localization at a prime containing `ϖ`.
* `Ideal.forall_mk_pow_eq_iff_of_adjoin_eq_top`, `Ideal.forall_pow_sub_mem_iff_of_adjoin_eq_top`:
  when `R` is generated as a `ℤ`-algebra by `s` and `R ⧸ P` has prime characteristic `p`, the
  `n`-th iterate of Frobenius fixes `R ⧸ P` iff it fixes every element of `s`.
* `TauCeti.surjective_pow_modP_iff`, `TauCeti.surjective_frobenius_modP_iff`: the `p`-th power map
  (Frobenius) on `ModP A p = A ⧸ p` is surjective exactly when every element of `A` is a `p`-th
  power modulo `p`.
* `TauCeti.exists_natCast_sq_dvd_sub_pow_add_natCast_mul_pow`,
  `TauCeti.exists_mul_natCast_dvd_sub_pow`: if every element is a `p`-th power modulo `p`, then
  every element is `a ^ p + p b ^ p` modulo `p ^ 2`, and a `p`-th power modulo `π p` whenever
  `π ^ p ∣ p`.

## References

* P. Scholze, *Étale cohomology of diamonds*, Definition 3.1 and Remark 3.2.
* K. Česnavičius, P. Scholze, *Purity for flat cohomology*, §2.1.7 and (2.1.7.1).
* K. Česnavičius, *Purity for the Brauer group*, Remark 4.5.

## Provenance

The generator criteria are adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean`: the Frobenius-on-generators reduction
in `New.QuadField.q_eq_iff_chiK_ne_neg_one`.
-/

public section

namespace Ideal

variable {A : Type*} [CommRing A] (I J : Ideal A) (p : ℕ) [Fact p.Prime]

/-- The Frobenius `A ⧸ I →+* A ⧸ J`, `[x] ↦ [x ^ p]`, for ideals `I, J` with `p ∈ J` and
`x ^ p ∈ J` for every `x ∈ I`. -/
noncomputable def frobeniusQuot (hpJ : (p : A) ∈ J) (hIJ : ∀ x ∈ I, x ^ p ∈ J) :
    A ⧸ I →+* A ⧸ J :=
  Quotient.lift I (Quotient.powMk p hpJ) fun x hx ↦ by
    rw [Quotient.powMk_apply, Quotient.eq_zero_iff_mem]
    exact hIJ x hx

variable {I J p} (hpJ : (p : A) ∈ J) (hIJ : ∀ x ∈ I, x ^ p ∈ J)

/-- `frobeniusQuot` sends the class of `x` to the class of `x ^ p`. -/
@[simp]
theorem frobeniusQuot_mk (x : A) :
    frobeniusQuot I J p hpJ hIJ (Quotient.mk I x) = Quotient.mk J (x ^ p) := by
  rw [frobeniusQuot, Quotient.lift_mk, Quotient.powMk_apply]

/-- `[x] ↦ [x ^ p]` is surjective exactly when every element is a `p`-th power modulo `J`. -/
theorem frobeniusQuot_surjective_iff :
    Function.Surjective (frobeniusQuot I J p hpJ hIJ) ↔ ∀ x : A, ∃ y, x - y ^ p ∈ J := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h (Quotient.mk J x)
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective y
    rw [frobeniusQuot_mk, eq_comm, Quotient.eq] at hy
    exact ⟨y, hy⟩
  · intro x
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := h x
    exact ⟨Quotient.mk I y, by rw [frobeniusQuot_mk, eq_comm, Quotient.eq]; exact hy⟩

/-- `[x] ↦ [x ^ p]` is injective exactly when `y ^ p ∈ J` forces `y ∈ I`. -/
theorem frobeniusQuot_injective_iff :
    Function.Injective (frobeniusQuot I J p hpJ hIJ) ↔ ∀ y : A, y ^ p ∈ J → y ∈ I := by
  rw [injective_iff_map_eq_zero]
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · rw [← Quotient.eq_zero_iff_mem]
    exact h _ (by rwa [frobeniusQuot_mk, Quotient.eq_zero_iff_mem])
  · obtain ⟨y, rfl⟩ := Quotient.mk_surjective y
    rw [frobeniusQuot_mk, Quotient.eq_zero_iff_mem] at hy
    exact Quotient.eq_zero_iff_mem.mpr (h y hy)

/-! ### Maps out of perfect monoids and rings -/

/-- For `J ≤ I`, reducing from `A ⧸ J` to `A ⧸ I` and then applying `frobeniusQuot` is the `p`-th
power map of `A ⧸ J`. -/
@[simp]
theorem frobeniusQuot_factor (hJI : J ≤ I) (x : A ⧸ J) :
    frobeniusQuot I J p hpJ hIJ (Quotient.factor hJI x) = x ^ p := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective x
  rw [Quotient.factor_mk, frobeniusQuot_mk, map_pow]

/-- For `J ≤ I`, applying `frobeniusQuot` and then reducing from `A ⧸ J` to `A ⧸ I` is the `p`-th
power map of `A ⧸ I`. -/
@[simp]
theorem factor_frobeniusQuot (hJI : J ≤ I) (x : A ⧸ I) :
    Quotient.factor hJI (frobeniusQuot I J p hpJ hIJ x) = x ^ p := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective x
  rw [frobeniusQuot_mk, Quotient.factor_mk, map_pow]

include hpJ hIJ in
/-- **Monoid maps out of a perfect monoid do not see an ideal killed by Frobenius.** Let `J ≤ I`
with `p ∈ J` and `x ^ p ∈ J` for every `x ∈ I`. For a commutative monoid `M` on which `x ↦ x ^ p`
is bijective, composition with the reduction `A ⧸ J → A ⧸ I` is a bijection from monoid maps
`M →* A ⧸ J` to monoid maps `M →* A ⧸ I`. The inverse sends `ψ` to
`x ↦ frobeniusQuot (ψ (x ^ (1 / p)))`. -/
theorem bijective_factor_comp_monoidHom (hJI : J ≤ I) {M : Type*} [CommMonoid M]
    [PerfectRing M p] :
    Function.Bijective fun φ : M →* A ⧸ J ↦ (Quotient.factor hJI : A ⧸ J →* A ⧸ I).comp φ := by
  let F : A ⧸ I →* A ⧸ J := frobeniusQuot I J p hpJ hIJ
  let r : M →* M := (powMulEquiv M p).symm.toMonoidHom
  refine ⟨fun φ ψ h ↦ MonoidHom.ext fun x ↦ ?_, fun ψ ↦ ⟨(F.comp ψ).comp r,
    MonoidHom.ext fun x ↦ ?_⟩⟩
  · -- `φ` and `ψ` agree on `p`-th powers, and every element is the `p`-th power of `r x`.
    have h' : φ (r x) ^ p = ψ (r x) ^ p := by
      simpa [F] using congrArg (fun g : M →* A ⧸ I ↦ F (g (r x))) h
    rw [← powMulEquiv_symm_pow_p M p x, map_pow, map_pow]
    exact h'
  · simp only [MonoidHom.comp_apply, F, r, MonoidHom.coe_ofClass, factor_frobeniusQuot]
    rw [← map_pow]
    simp

include hpJ hIJ in
/-- **Ring maps out of a perfect ring do not see an ideal killed by Frobenius.** Let `J ≤ I` with
`p ∈ J` and `x ^ p ∈ J` for every `x ∈ I`. For a perfect ring `k` of characteristic `p`,
composition with the reduction `A ⧸ J → A ⧸ I` is a bijection from ring maps `k →+* A ⧸ J` to ring
maps `k →+* A ⧸ I`. The inverse sends `ψ` to `frobeniusQuot ∘ ψ ∘ Frob⁻¹`. -/
theorem bijective_factor_comp_ringHom (hJI : J ≤ I) {k : Type*} [CommSemiring k] [ExpChar k p]
    [PerfectRing k p] :
    Function.Bijective fun φ : k →+* A ⧸ J ↦ (Quotient.factor hJI).comp φ := by
  refine ⟨fun φ ψ h ↦ RingHom.toMonoidHom_injective <|
    (bijective_factor_comp_monoidHom hpJ hIJ hJI).1 (MonoidHom.ext fun x ↦ congr($h x)),
    fun ψ ↦ ⟨((frobeniusQuot I J p hpJ hIJ).comp ψ).comp (frobeniusEquiv k p).symm.toRingHom,
      RingHom.ext fun x ↦ ?_⟩⟩
  simp only [RingHom.comp_apply, factor_frobeniusQuot]
  rw [← map_pow]
  simp

/-- **Ring maps out of a perfect ring do not see an ideal killed by Frobenius**, for the quotient
map `A → A ⧸ I`. Let `p = 0` in `A` and `x ^ p = 0` for every `x ∈ I`. For a perfect ring `k` of
characteristic `p`, composition with `A → A ⧸ I` is a bijection from ring maps `k →+* A` to ring
maps `k →+* A ⧸ I`. -/
theorem bijective_mk_comp_ringHom (hp : (p : A) = 0) (hI : ∀ x ∈ I, x ^ p = 0) {k : Type*}
    [CommSemiring k] [ExpChar k p] [PerfectRing k p] :
    Function.Bijective fun φ : k →+* A ↦ (Quotient.mk I).comp φ := by
  -- This is the case `J = ⊥` of `bijective_factor_comp_ringHom`, for `A ≃ A ⧸ ⊥`.
  have h := bijective_factor_comp_ringHom (I := I) (J := ⊥) (p := p) (k := k)
    (by simp [hp]) (by simpa using hI) bot_le
  have hbot : Function.Bijective fun φ : k →+* A ↦ (Quotient.mk ⊥).comp φ := by
    refine ⟨fun φ ψ hφ ↦ RingHom.ext fun x ↦ ?_, fun ψ ↦
      ⟨(RingEquiv.quotientBot A).toRingHom.comp ψ, RingHom.ext fun x ↦ ?_⟩⟩
    · simpa using congrArg (RingEquiv.quotientBot A) (DFunLike.congr_fun hφ x)
    · exact (RingEquiv.quotientBot A).injective (by simp)
  convert h.comp hbot using 1
  ext φ x
  simp

end Ideal

namespace TauCeti

open Ideal

variable {A : Type*} [CommRing A] {ϖ : A} (p : ℕ) [Fact p.Prime]

/-- The Frobenius `A ⧸ (ϖ) →+* A ⧸ (ϖ ^ p)`, `[x] ↦ [x ^ p]`, for an element `ϖ` with
`ϖ ^ p ∣ p`. -/
noncomputable def frobeniusModPow (h : ϖ ^ p ∣ (p : A)) :
    A ⧸ span {ϖ} →+* A ⧸ span {ϖ ^ p} :=
  frobeniusQuot _ _ p (mem_span_singleton.mpr h) fun x hx ↦ by
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp hx
    exact mem_span_singleton.mpr ⟨c ^ p, mul_pow ϖ c p⟩

variable {p} (h : ϖ ^ p ∣ (p : A))

/-- `frobeniusModPow` sends the class of `x` to the class of `x ^ p`. -/
@[simp]
theorem frobeniusModPow_mk (x : A) :
    frobeniusModPow p h (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (x ^ p) :=
  frobeniusQuot_mk _ _ x

/-- **Naturality of `frobeniusModPow`.** A ring homomorphism `f : A →+* B` induces maps
`A ⧸ (ϖ) → B ⧸ (f ϖ)` and `A ⧸ (ϖ ^ p) → B ⧸ (f ϖ ^ p)`, and these commute with the two maps
`[x] ↦ [x ^ p]`. -/
theorem frobeniusModPow_comp_quotientMap {B : Type*} [CommRing B] (f : A →+* B)
    (h' : f ϖ ^ p ∣ (p : B)) :
    (frobeniusModPow p h').comp
        (quotientMap (span {f ϖ}) f (span_singleton_le_comap_span_singleton f ϖ)) =
      (quotientMap (span {f ϖ ^ p}) f
        (map_pow f ϖ p ▸ span_singleton_le_comap_span_singleton f (ϖ ^ p))).comp
        (frobeniusModPow p h) :=
  Quotient.ringHom_ext <| RingHom.ext fun x ↦ by simp [quotientMap]

/-- Frobenius `A ⧸ (ϖ) → A ⧸ (ϖ ^ p)` is surjective exactly when every element is a `p`-th power
modulo `ϖ ^ p`. -/
theorem frobeniusModPow_surjective_iff :
    Function.Surjective (frobeniusModPow p h) ↔ ∀ x : A, ∃ y, ϖ ^ p ∣ x - y ^ p := by
  simp_rw [← mem_span_singleton]
  exact frobeniusQuot_surjective_iff _ _

/-- Frobenius `A ⧸ (ϖ) → A ⧸ (ϖ ^ p)` is injective exactly when `ϖ ^ p ∣ y ^ p` forces
`ϖ ∣ y`. -/
theorem frobeniusModPow_injective_iff :
    Function.Injective (frobeniusModPow p h) ↔ ∀ y : A, ϖ ^ p ∣ y ^ p → ϖ ∣ y := by
  simp_rw [← mem_span_singleton]
  exact frobeniusQuot_injective_iff _ _

/-- If `A` is integrally closed in an `A`-algebra `B` in which `ϖ` is a unit, then Frobenius
`A ⧸ (ϖ) → A ⧸ (ϖ ^ p)` is injective: `ϖ ^ p ∣ y ^ p` makes `(y / ϖ) ^ p` lie in `A`, so `y / ϖ`
is integral over `A` and lies in `A` (Scholze, *Étale cohomology of diamonds*, Remark 3.2). -/
theorem frobeniusModPow_injective {B : Type*} [CommRing B] [Algebra A B]
    [IsIntegrallyClosedIn A B] (hϖ : IsUnit (algebraMap A B ϖ)) :
    Function.Injective (frobeniusModPow p h) :=
  (frobeniusModPow_injective_iff h).mpr fun _ ↦
    (IsIntegrallyClosedIn.pow_dvd_pow_iff (NeZero.ne p) hϖ).mp

/-- **Injectivity of relative Frobenius is `p`-root closedness** (Česnavičius–Scholze, *Purity for
flat cohomology*, (2.1.7.1)). For a nonzerodivisor `ϖ` with `ϖ ^ p ∣ p`, Frobenius
`A ⧸ (ϖ) → A ⧸ (ϖ ^ p)` is injective if and only if `A` is `p`-root closed in `B = A[1/ϖ]`. -/
theorem frobeniusModPow_injective_iff_isPRootClosed (B : Type*) [CommRing B] [Algebra A B]
    [IsLocalization.Away ϖ B] (hϖ : ϖ ∈ nonZeroDivisors A) :
    Function.Injective (frobeniusModPow p h) ↔ (⊥ : Subalgebra A B).IsPRootClosed p := by
  rw [frobeniusModPow_injective_iff, isPRootClosed_bot_iff_of_isLocalizationAway hϖ]

/-- Surjectivity of Frobenius `A ⧸ (ϖ) → A ⧸ (ϖ ^ p)` passes to the localization `S` of `A` at a
prime `𝔮` containing `ϖ`. -/
theorem frobeniusModPow_surjective_of_isLocalization_atPrime
    (hsurj : Function.Surjective (frobeniusModPow p h)) {q : Ideal A} [q.IsPrime] (hq : ϖ ∈ q)
    {S : Type*} [CommRing S] [Algebra A S] [IsLocalization.AtPrime S q]
    (h' : algebraMap A S ϖ ^ p ∣ (p : S)) : Function.Surjective (frobeniusModPow p h') := by
  -- If `x ≡ a ^ p` and `s ≡ b ^ p` modulo `ϖ ^ p` with `s ∉ 𝔮`, then `b ∉ 𝔮` and
  -- `x / s ≡ (a / b) ^ p`.
  have hp := (Fact.out : p.Prime)
  have hA := (frobeniusModPow_surjective_iff h).mp hsurj
  refine (frobeniusModPow_surjective_iff h').mpr fun z ↦ ?_
  obtain ⟨⟨x, s⟩, hz : z * algebraMap A S s = algebraMap A S x⟩ :=
    IsLocalization.surj q.primeCompl z
  obtain ⟨a, c, hc⟩ := hA x
  obtain ⟨b, d, hd⟩ := hA s
  have hb : b ∈ q.primeCompl := fun hb ↦ s.property <| by
    rw [← sub_add_cancel (s : A) (b ^ p), hd]
    exact q.add_mem (q.mul_mem_right _ (q.pow_mem_of_mem hq p hp.pos))
      (q.pow_mem_of_mem hb p hp.pos)
  have hw : (IsLocalization.mk' S a ⟨b, hb⟩ * algebraMap A S b) ^ p = algebraMap A S a ^ p := by
    rw [IsLocalization.mk'_spec]
  refine ⟨IsLocalization.mk' S a ⟨b, hb⟩, ?_⟩
  -- After multiplying by the unit `s * b ^ p`, the difference is `x b ^ p - a ^ p s`.
  rw [← (IsLocalization.map_units S (s * ⟨b, hb⟩ ^ p)).dvd_mul_right]
  refine ⟨algebraMap A S c * algebraMap A S b ^ p - algebraMap A S a ^ p * algebraMap A S d, ?_⟩
  have hc' := congrArg (algebraMap A S) hc
  have hd' := congrArg (algebraMap A S) hd
  simp only [map_sub, map_mul, map_pow, Submonoid.coe_mul, SubmonoidClass.coe_pow] at hc' hd' ⊢
  linear_combination algebraMap A S b ^ p * hz - algebraMap A S s * hw +
    algebraMap A S b ^ p * hc' - algebraMap A S a ^ p * hd'

omit [Fact p.Prime] in
variable (A) in
/-- The `p`-th power map on `ModP A p = A ⧸ p` is surjective exactly when every element of `A` is
a `p`-th power modulo `p`. Unlike `surjective_frobenius_modP_iff`, this needs no characteristic
assumption on `ModP A p`, so it applies even when `p` is a unit of `A`. -/
theorem surjective_pow_modP_iff :
    Function.Surjective (fun x : ModP A p ↦ x ^ p) ↔ ∀ x : A, ∃ y, (p : A) ∣ x - y ^ p := by
  simp_rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h (Ideal.Quotient.mk _ x)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    beta_reduce at hy
    exact ⟨y, by rw [← hy, map_pow]⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := h x
    exact ⟨Ideal.Quotient.mk _ y, by beta_reduce; rw [← map_pow, hy]⟩

omit [Fact p.Prime] in
variable (A) in
/-- Frobenius on `ModP A p = A ⧸ p` is surjective exactly when every element of `A` is a `p`-th
power modulo `p`. -/
theorem surjective_frobenius_modP_iff [ExpChar (ModP A p) p] :
    Function.Surjective (frobenius (ModP A p) p) ↔ ∀ x : A, ∃ y, (p : A) ∣ x - y ^ p := by
  simpa only [← frobenius_def] using surjective_pow_modP_iff (A := A) (p := p)

end TauCeti

namespace TauCeti

/-! ### `p`-th powers modulo `p ^ 2` and `π p` -/

variable {A : Type*} [CommRing A] {p : ℕ}

/-- If every element of `A` is a `p`-th power modulo `p`, then every element is `a ^ p + p b ^ p`
modulo `p ^ 2`. -/
theorem exists_natCast_sq_dvd_sub_pow_add_natCast_mul_pow
    (hs : ∀ x : A, ∃ y, (p : A) ∣ x - y ^ p) (x : A) :
    ∃ a b : A, (p : A) ^ 2 ∣ x - (a ^ p + p * b ^ p) := by
  obtain ⟨a, c, hc⟩ := hs x
  obtain ⟨b, d, hd⟩ := hs c
  exact ⟨a, b, d, by linear_combination hc + (p : A) * hd⟩

/-- **`p`-th powers modulo `π p`** (Česnavičius, *Purity for the Brauer group*, Remark 4.5). If
every element of `A` is a `p`-th power modulo `p`, then for every `π` with `π ^ p ∣ p` every
element is a `p`-th power modulo `π p`. Unlike `TauCeti.exists_mul_dvd_sub_pow`, this asks for no
`π`-adic completeness. -/
theorem exists_mul_natCast_dvd_sub_pow [hp : Fact p.Prime]
    (hs : ∀ x : A, ∃ y, (p : A) ∣ x - y ^ p) {π : A} (h : π ^ p ∣ (p : A)) (x : A) :
    ∃ y, π * p ∣ x - y ^ p := by
  -- Write `x ≡ a ^ p + p b ^ p` modulo `p ^ 2`, `p = π ^ p e` and `e ≡ d ^ p` modulo `p`. Then
  -- `p b ^ p ≡ (d π b) ^ p` modulo `π ^ p p`, and `(a + d π b) ^ p ≡ a ^ p + (d π b) ^ p` modulo
  -- `π p`.
  obtain ⟨a, b, c, hc⟩ := exists_natCast_sq_dvd_sub_pow_add_natCast_mul_pow hs x
  obtain ⟨g, hg⟩ := (dvd_pow_self π hp.out.ne_zero).trans h
  obtain ⟨e, he⟩ := h
  obtain ⟨d, f, hf⟩ := hs e
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out a (d * π * b)
  have hpow : π ^ p = π * π ^ (p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hp.out.one_lt.le]
  exact ⟨a + d * π * b, g * c + f * π ^ (p - 1) * b ^ p - a * d * b * r, by
    linear_combination hc - hr + ((p : A) * c) * hg + ((p : A) * f * b ^ p) * hpow +
      b ^ p * he + b ^ p * π ^ p * hf⟩

end TauCeti

namespace Ideal

section QuotientFrobenius

variable {R : Type*} [CommRing R] {P : Ideal R} {p : ℕ} [hp : Fact p.Prime]

/-- When `R` is generated as a `ℤ`-algebra by `s` and `R ⧸ P` has prime characteristic `p`, the
`n`-th iterate of Frobenius fixes all of `R ⧸ P` iff it fixes every generator in `s`. -/
theorem forall_mk_pow_eq_iff_of_adjoin_eq_top [CharP (R ⧸ P) p] {s : Set R}
    (hs : Algebra.adjoin ℤ s = ⊤) (n : ℕ) :
    (∀ x : R, Ideal.Quotient.mk P x ^ p ^ n = Ideal.Quotient.mk P x) ↔
      ∀ x ∈ s, Ideal.Quotient.mk P x ^ p ^ n = Ideal.Quotient.mk P x := by
  refine ⟨fun h x _ ↦ h x, fun h ↦ ?_⟩
  have heq : ((iterateFrobenius (R ⧸ P) p n).comp (Ideal.Quotient.mk P)).toIntAlgHom =
      (Ideal.Quotient.mk P).toIntAlgHom :=
    AlgHom.ext_of_adjoin_eq_top hs fun x hx ↦ by
      simpa [iterateFrobenius_def] using h x hx
  intro x
  simpa [iterateFrobenius_def] using AlgHom.congr_fun heq x

/-- Ideal-membership form of `Ideal.forall_mk_pow_eq_iff_of_adjoin_eq_top`: when
`Algebra.adjoin ℤ s = ⊤` and `CharP (R ⧸ P) p`, `x ^ p ^ n - x ∈ P` for all `x : R` iff for all
`x ∈ s`. -/
theorem forall_pow_sub_mem_iff_of_adjoin_eq_top [CharP (R ⧸ P) p] {s : Set R}
    (hs : Algebra.adjoin ℤ s = ⊤) (n : ℕ) :
    (∀ x : R, x ^ p ^ n - x ∈ P) ↔ ∀ x ∈ s, x ^ p ^ n - x ∈ P := by
  simpa only [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero] using
    forall_mk_pow_eq_iff_of_adjoin_eq_top (P := P) (p := p) hs n

end QuotientFrobenius

end Ideal
