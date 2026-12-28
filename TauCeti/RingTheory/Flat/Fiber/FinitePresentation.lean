/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import TauCeti.RingTheory.Flat.QuotientRegular
import TauCeti.RingTheory.Extension.Presentation.Models
import TauCeti.Algebra.TensorProduct.Mul
import TauCeti.LinearAlgebra.TensorProduct.Tower
import Mathlib.Algebra.GroupWithZero.Action.Regular
import Mathlib.RingTheory.LocalProperties.Basic
import TauCeti.Algebra.Regular.SMul
import TauCeti.RingTheory.LocalRing.ResidueField.Fiber.BaseChange
import TauCeti.RingTheory.Flat.CoefficientDescent
import TauCeti.RingTheory.LocalRing.ResidueField.Fiber.Basic
import TauCeti.RingTheory.Localization.Ideal
/-!
# Fibrewise regular equations in flat finitely presented algebras

An element of a flat finitely presented algebra is a nonzerodivisor, with flat quotient,
when it is a nonzerodivisor on every residue-field fibre. Neither ring is assumed Noetherian.

These results supply the fibre criterion for relative effective Cartier divisors over an arbitrary
base, which uses both regularity of a local equation and flatness of its quotient.

The pointwise form is the slicing lemma (Stacks, Lemma 37.23.1 (056Y)). Let `q` be a prime of a
flat finitely presented `A`-algebra `B`, lying over the prime `p` of `A`, and let `b ∈ B` be a
nonzerodivisor on the local ring `B_q ⧸ p B_q` of the fibre at `q`. Then `b` is a nonzerodivisor
on `B_g`, with `B_g ⧸ (b)` flat over `A`, for some `g ∉ q`. Geometrically: the zero locus of `b`
is an effective Cartier divisor near `q` which is flat over `Spec A`. Stacks applies it repeatedly
at a Cohen–Macaulay point of a fibre, cutting a flat family down to one that is quasi-finite there
(Lemma 37.23.5 (0570)), to refine fppf coverings by quasi-finite ones (Lemma 37.23.7 (0572)).

The fibre ring `κ(p) ⊗[A] B` is noetherian, so the kernel of multiplication by `b` on it is
finitely generated; it vanishes at `q`, so a single element outside `q` annihilates it
(`Ideal.exists_notMem_forall_smul_eq_zero_of_isSMulRegular`). This is the input of
`Ideal.exists_notMem_forall_pow_mul_mem_map`, which spreads regularity of `b` modulo every ideal
extended from `A` over a principal neighbourhood of `q`.

## Main results

* `Module.Flat.isSMulRegular_of_forall_isSMulRegular_fiber`: regularity of the equation.
* `Module.Flat.quotient_span_singleton_of_forall_isSMulRegular_fiber`: flatness of its quotient.
* `Ideal.exists_notMem_forall_pow_mul_mem_map`: for a flat finitely presented algebra,
  a fibre-kernel condition gives regularity modulo every extended ideal on one principal
  open neighbourhood of the given prime.
* `Module.Flat.isSMulRegular_and_flat_quotient_of_forall_pow_mul_mem_map`: regularity modulo
  every extended ideal, up to powers of `g`, makes `b` a nonzerodivisor on `B_g` with flat
  quotient.
* `Ideal.exists_notMem_forall_smul_eq_zero_of_isSMulRegular`: a nonzerodivisor on the local ring
  of the fibre at `q` acts injectively on the fibre ring up to one element outside `q`.
* `Ideal.exists_notMem_isSMulRegular_and_flat_quotient`: the slicing lemma, Stacks 056Y.
* `Ideal.exists_mem_exists_notMem_isSMulRegular_and_flat_quotient`: if the maximal ideal of the
  local ring of the fibre at `q` contains a nonzerodivisor, then some `b ∈ q` slices, Stacks 056Z.

## References

* The Stacks Project, Tags 00MD and 00ME.
* The Stacks Project, Lemmas 37.23.1 (056Y) and 37.23.4 (056Z).
-/

public section

open TensorProduct LinearMap
open scoped Pointwise

universe u

namespace Algebra

/-- Let `B` be a flat finitely presented `A`-algebra. Suppose the base map to `K` has kernel
equal to the contraction of `prime` and `t ∉ prime` annihilates the multiplication kernel of
`f` on `B ⊗[A] K`. One principal open neighbourhood of `prime` makes multiplication by `f`
injective simultaneously in every quotient of `B` by an ideal extended from `A`. -/
theorem _root_.Ideal.exists_notMem_forall_pow_mul_mem_map {A : Type u} {B : Type*}
    [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B] [Algebra.FinitePresentation A B]
    (prime : Ideal B) [prime.IsPrime] (f t : B) (ht : t ∉ prime) {K : Type*}
    [CommRing K] [Algebra A K] (hK : RingHom.ker (algebraMap A K) = prime.comap (algebraMap A B))
    (hfib : ∀ x : B ⊗[A] K, f • x = 0 → t • x = 0) :
    ∃ g ∉ prime, ∀ (I : Ideal A) (x : B),
      f * x ∈ I.map (algebraMap A B) → ∃ n : ℕ, g ^ n * x ∈ I.map (algebraMap A B) := by
  let v : Bool → B
    | true => f
    | false => t
  obtain ⟨R₀, _, _, _, S₀, _, _, _, e, v₀, hv₀⟩ :=
    Algebra.FinitePresentation.exists_isNoetherianRing_and_map_one_tmul_eq (A := A) v
  let f₀ := v₀ true
  let t₀ := v₀ false
  have hf₀ : e (1 ⊗ₜ f₀) = f := hv₀ true
  have ht₀ : e (1 ⊗ₜ t₀) = t := hv₀ false
  have : Module.Flat A (A ⊗[R₀] S₀) := Module.Flat.of_linearEquiv
    e.toLinearEquiv
  have he : (e : A ⊗[R₀] S₀ →+* B).comp (algebraMap A _)
    = algebraMap A B :=
    RingHom.ext fun a ↦ e.commutes a
  set q' := prime.comap (e : A ⊗[R₀] S₀ →+* B)
  let eK : (A ⊗[R₀] S₀) ⊗[A] K ≃ₐ[A]
    B ⊗[A] K := Algebra.TensorProduct.congr e
    AlgEquiv.refl
  have hE (b : A ⊗[R₀] S₀) (x : (A ⊗[R₀] S₀) ⊗[A] K) :
      eK (b • x) = e b • eK x :=
    AlgHom.tensorProduct_map_smul e.toAlgHom
      (AlgEquiv.refl : K ≃ₐ[A] K).toAlgHom.toLinearMap b x
  obtain ⟨g, hg, hP⟩ := q'.exists_notMem_forall_pow_mul_mem_map_of_tensor f₀ t₀
    (by
      rw [Ideal.mem_comap, ← AlgEquiv.toAlgHom_toRingHom, AlgHom.coe_toRingHom,
        AlgEquiv.toAlgHom_apply, ht₀]
      exact ht)
    (by rw [hK, Ideal.comap_comap, he])
    (fun x hx ↦ by
      apply eK.injective
      rw [hE, map_zero, ht₀]
      apply hfib
      rw [← hf₀, ← hE, hx, map_zero])
  have hmap (I : Ideal A) (y : A ⊗[R₀] S₀) : e
    y ∈ I.map (algebraMap A B) ↔
      y ∈ I.map (algebraMap A (A ⊗[R₀] S₀)) := by
    -- Forgetting the algebra structure via the ring equivalence gives the same ring hom.
    have he' : (e.toRingEquiv : A ⊗[R₀] S₀ →+* B).comp (algebraMap
      A _) = algebraMap A B := he
    rw [← he', ← Ideal.map_map, Ideal.map_comap_of_equiv, Ideal.mem_comap]
    simp
  refine ⟨e g, hg, fun I x hx ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨n, hn⟩ := hP I x (by
    rw [← hmap, map_mul, hf₀]
    exact hx)
  exact ⟨n, by rw [← map_pow, ← map_mul, hmap]; exact hn⟩

end Algebra
namespace Module.Flat

/-- An element of a flat finitely presented algebra is regular if it is regular on all fibres. -/
theorem isSMulRegular_of_forall_isSMulRegular_fiber {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [Flat R B] [Algebra.FinitePresentation R B] {b : B}
    (h : ∀ (p : Ideal R) [p.IsPrime],
      IsSMulRegular (p.Fiber B) ((1 : p.ResidueField) ⊗ₜ[R] b)) : IsSMulRegular B b := by
  refine IsSMulRegular.of_right_eq_zero_of_smul fun x hx ↦ ?_
  refine eq_zero_of_localization x fun q hq ↦ ?_
  have := hq.isPrime
  let p := q.comap (algebraMap R B)
  let e := Algebra.TensorProduct.comm R B p.ResidueField
  have hfib : IsSMulRegular (B ⊗[R] p.ResidueField) (b ⊗ₜ[R] (1 : p.ResidueField)) :=
    (TauCeti.isSMulRegular_map_iff e _).mp (by simpa [e] using h p)
  obtain ⟨g, hg, hP⟩ := Ideal.exists_notMem_forall_pow_mul_mem_map q b 1
    ((Ideal.ne_top_iff_one q).mp hq.ne_top) p.ker_algebraMap_residueField
    (fun y hy ↦ by
      rw [one_smul]
      rw [← Algebra.TensorProduct.tmul_one_mul_eq_smul, ← smul_eq_mul] at hy
      exact hfib.right_eq_zero_of_smul hy)
  obtain ⟨n, hn⟩ := hP ⊥ x (by
    simpa only [Ideal.map_bot, Submodule.mem_bot, smul_eq_mul] using hx)
  exact (IsLocalization.map_eq_zero_iff q.primeCompl _ x).mpr
    ⟨(⟨g, hg⟩ : q.primeCompl) ^ n, by
      simpa only [SubmonoidClass.coe_pow, Ideal.map_bot, Submodule.mem_bot,
        smul_eq_mul] using hn⟩

/-- A principal quotient of a flat finitely presented algebra is flat when its equation is
regular on every residue-field fibre. -/
theorem quotient_span_singleton_of_forall_isSMulRegular_fiber {R B : Type*}
    [CommRing R] [CommRing B] [Algebra R B] [Flat R B] [Algebra.FinitePresentation R B] {b : B}
    (h : ∀ (p : Ideal R) [p.IsPrime],
      IsSMulRegular (p.Fiber B) ((1 : p.ResidueField) ⊗ₜ[R] b)) :
    Flat R (B ⧸ Ideal.span {b}) := by
  apply quotient_span_singleton_of_lTensor_mulLeft_injective b
  intro I _
  have hregular : IsSMulRegular ((R ⧸ I) ⊗[R] B) ((1 : R ⧸ I) ⊗ₜ[R] b) :=
    isSMulRegular_of_forall_isSMulRegular_fiber fun p _ ↦
      p.isSMulRegular_fiber_baseChange_iff.mpr (h _)
  exact (Algebra.TensorProduct.isSMulRegular_one_tmul_iff_lTensor_mulLeft_injective
    (R ⧸ I) b).mp hregular

/-- Let `B` be an `A`-algebra and `B'` its localization away from `g`, flat over `A`. If, for every
finitely generated ideal `I` of `A`, every `x ∈ B` with `b x ∈ I B` has `gⁿ x ∈ I B` for some `n`,
then `b` is a nonzerodivisor on `B'` and `B' ⧸ (b)` is flat over `A`. -/
theorem isSMulRegular_and_flat_quotient_of_forall_pow_mul_mem_map {A B B' : Type*} [CommRing A]
    [CommRing B] [CommRing B'] [Algebra A B] [Algebra B B'] [Algebra A B']
    [IsScalarTower A B B'] [Flat A B'] (g b : B) [IsLocalization.Away g B']
    (h : ∀ I : Ideal A, I.FG → ∀ x : B, b * x ∈ I.map (algebraMap A B) →
      ∃ n : ℕ, g ^ n * x ∈ I.map (algebraMap A B)) :
    IsSMulRegular B' (algebraMap B B' b) ∧ Flat A (B' ⧸ Ideal.span {algebraMap B B' b}) := by
  -- The image of `b` is a nonzerodivisor modulo every finitely generated ideal extended from `A`.
  have hI (I : Ideal A) (hI : I.FG) (x : B')
      (hx : algebraMap B B' b * x ∈ I.map (algebraMap A B')) : x ∈ I.map (algebraMap A B') := by
    rw [IsScalarTower.algebraMap_eq A B B', ← Ideal.map_map] at hx ⊢
    obtain ⟨y, ⟨_, k, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers g) x
    rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mem_map_algebraMap_iff] at hx
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := hx
    obtain ⟨n, hn⟩ := h I hI (g ^ m * y) (by rwa [mul_left_comm])
    rw [IsLocalization.mk'_mem_map_algebraMap_iff]
    exact ⟨g ^ n * g ^ m, Submonoid.mul_mem _ ⟨n, rfl⟩ ⟨m, rfl⟩, by rwa [mul_assoc]⟩
  refine ⟨.of_right_eq_zero_of_smul fun x hx ↦ ?_,
    quotient_span_singleton_of_forall_mul_mem_map _ fun I hI' ↦ hI I hI'⟩
  simpa using hI ⊥ Submodule.fg_bot x (by simpa using hx)

end Module.Flat

namespace Ideal

open Algebra.TensorProduct

/-- Let `B` be a finite type `A`-algebra and `q` a prime of `B` over the prime `p` of `A`. If `b`
is a nonzerodivisor on the local ring `B_q ⧸ p B_q` of the fibre at `q`, then some `t ∉ q`
annihilates every element of `B ⊗[A] κ(p)` killed by `b`. -/
theorem exists_notMem_forall_smul_eq_zero_of_isSMulRegular {A B : Type*} [CommRing A]
    [CommRing B] [Algebra A B] [Algebra.FiniteType A B] (p : Ideal A) [p.IsPrime]
    (q : Ideal B) [q.IsPrime] [q.LiesOver p] (b : B)
    (h : IsSMulRegular (Localization.AtPrime q ⧸ p.map (algebraMap A (Localization.AtPrime q)))
      (algebraMap B (Localization.AtPrime q) b)) :
    ∃ t ∉ q, ∀ y : B ⊗[A] p.ResidueField, b • y = 0 → t • y = 0 := by
  -- The prime `Q` of the fibre ring `κ(p) ⊗[A] B` over `q`.
  obtain ⟨Q, _, rfl⟩ := p.exists_isPrime_comap_includeRight_eq q
  set q := Q.comap ((includeRight : B →ₐ[A] p.Fiber B) : B →+* p.Fiber B)
  let Bq := Localization.AtPrime q
  let := Localization.AtPrime.algebraOfLiesOver p q
  -- `1 ⊗ b` is a nonzerodivisor on `(κ(p) ⊗[A] B)_Q ≃ B_q ⧸ p B_q`.
  let e := (Fiber.localizationAlgEquivQuotient p Q).toRingEquiv
  have he : e (algebraMap (p.Fiber B) _ ((1 : p.ResidueField) ⊗ₜ[A] b)) =
      Ideal.Quotient.mk _ (algebraMap B Bq b) := by
    simp [e, Bq, q, Fiber.localizationAlgEquivQuotient, ← Ideal.Quotient.mk_algebraMap]
  have hloc : IsSMulRegular (Localization.AtPrime Q)
      (algebraMap (p.Fiber B) (Localization.AtPrime Q) ((1 : p.ResidueField) ⊗ₜ[A] b)) := by
    refine (TauCeti.isSMulRegular_map_iff e _).mp ?_
    rwa [he, ← Ideal.Quotient.algebraMap_eq, isSMulRegular_algebraMap_iff]
  -- The fibre ring is noetherian, so a single `s ∉ Q` kills everything `1 ⊗ b` kills.
  have : IsNoetherianRing (p.Fiber B) := Algebra.FiniteType.isNoetherianRing p.ResidueField _
  obtain ⟨s, hsQ, -, hs⟩ := exists_notMem_smul_le_span_singleton_of_map_eq (P := Q)
    (Localization.AtPrime Q) (by rw [Ideal.map_span, Set.image_singleton]) hloc
  -- Clear the denominator of `s`: `a • s = 1 ⊗ t` with `a ∉ p`, a unit of the fibre ring.
  obtain ⟨a, ha, t, hat⟩ := Fiber.exists_smul_eq_one_tmul p s
  have hunit : IsUnit (algebraMap A (p.Fiber B) a) := by
    rw [IsScalarTower.algebraMap_apply A p.ResidueField]
    exact (IsUnit.mk0 _ (by rwa [ne_eq, algebraMap_residueField_eq_zero])).map _
  refine ⟨t, fun ht ↦ hsQ ?_, fun y hy ↦ ?_⟩
  · rw [← Q.unit_mul_mem_iff_mem hunit, ← Algebra.smul_def, hat]
    exact ht
  -- Transport along `B ⊗[A] κ(p) ≃ κ(p) ⊗[A] B`, which turns `u • ·` into `(1 ⊗ u) * ·`.
  let c := Algebra.TensorProduct.comm A B p.ResidueField
  have hc (u : B) (z : B ⊗[A] p.ResidueField) : c (u • z) = (1 ⊗ₜ u) * c z := by
    rw [← Algebra.TensorProduct.tmul_one_mul_eq_smul, map_mul, Algebra.TensorProduct.comm_tmul]
  apply c.injective
  rw [hc, ← hat, map_zero, Algebra.smul_def, mul_assoc, hs _ (by rw [← hc, hy, map_zero]),
    mul_zero]

/-- **Slicing by one equation.** Let `B` be a flat finitely presented `A`-algebra, `q` a prime of
`B` over the prime `p` of `A`, and `b ∈ B` a nonzerodivisor on the local ring `B_q ⧸ p B_q` of the
fibre at `q`. Then for some `g ∉ q`, `b` is a nonzerodivisor on `B_g` and `B_g ⧸ (b)` is flat over
`A`. Neither ring is assumed noetherian. Stacks, Lemma 37.23.1 (056Y). -/
@[stacks 056Y]
theorem exists_notMem_isSMulRegular_and_flat_quotient {A : Type u} {B : Type*} [CommRing A]
    [CommRing B] [Algebra A B] [Module.Flat A B] [Algebra.FinitePresentation A B]
    (q : Ideal B) [q.IsPrime] (b : B)
    (h : IsSMulRegular (Localization.AtPrime q ⧸
      (q.comap (algebraMap A B)).map (algebraMap A (Localization.AtPrime q)))
      (algebraMap B (Localization.AtPrime q) b)) :
    ∃ g ∉ q, IsSMulRegular (Localization.Away g) (algebraMap B (Localization.Away g) b) ∧
      Module.Flat A (Localization.Away g ⧸ Ideal.span {algebraMap B (Localization.Away g) b}) := by
  have : q.LiesOver (q.comap (algebraMap A B)) := ⟨rfl⟩
  obtain ⟨t, ht, hfib⟩ := exists_notMem_forall_smul_eq_zero_of_isSMulRegular _ q b h
  obtain ⟨g, hg, hP⟩ := q.exists_notMem_forall_pow_mul_mem_map b t ht
    (ker_algebraMap_residueField _) hfib
  exact ⟨g, hg, Module.Flat.isSMulRegular_and_flat_quotient_of_forall_pow_mul_mem_map g b
    fun I _ ↦ hP I⟩

/-- **Slicing once.** Let `B` be a flat finitely presented `A`-algebra and `q` a prime of `B`
over the prime `p` of `A`, such that the maximal ideal of the local ring `B_q ⧸ p B_q` of the
fibre at `q` contains a nonzerodivisor, that is, this noetherian local ring has positive depth.
Then some `b ∈ q` is a nonzerodivisor on `B_g`, with `B_g ⧸ (b)` flat over `A`, for some `g ∉ q`.
Stacks, Lemma 37.23.4 (056Z). -/
@[stacks 056Z]
theorem exists_mem_exists_notMem_isSMulRegular_and_flat_quotient {A : Type u} {B : Type*}
    [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B] [Algebra.FinitePresentation A B]
    (q : Ideal B) [q.IsPrime]
    (h : ∃ x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime q), IsSMulRegular
      (Localization.AtPrime q ⧸
        (q.comap (algebraMap A B)).map (algebraMap A (Localization.AtPrime q))) x) :
    ∃ b ∈ q, ∃ g ∉ q, IsSMulRegular (Localization.Away g) (algebraMap B (Localization.Away g) b) ∧
      Module.Flat A (Localization.Away g ⧸ Ideal.span {algebraMap B (Localization.Away g) b}) := by
  obtain ⟨x, hx, hreg⟩ := h
  -- Write `x = b / s` with `s ∉ q`; then `b ∈ q`, and `b` is regular as `x` is.
  obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl x
  refine ⟨b, (IsLocalization.AtPrime.mk'_mem_maximal_iff _ q b s).mp hx,
    q.exists_notMem_isSMulRegular_and_flat_quotient b ?_⟩
  rw [IsLocalization.mk'_eq_mul_mk'_one, mul_comm] at hreg
  exact hreg.of_mul

end Ideal
