/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.Derivation.Lie
import TauCeti.RingTheory.Derivation.Ideal
public import TauCeti.RingTheory.Derivation.Localization
public import TauCeti.RingTheory.Kaehler.MvPolynomial

/-!
# Logarithmic derivations

Let `A` be a commutative `R`-algebra and `I` an ideal of `A`. A derivation `D : A → A` is
*logarithmic along `I`* when it preserves `I`, that is `D I ⊆ I`. The logarithmic derivations
form an `A`-submodule `Derivation.logarithmic R I` of the derivations of `A`. When `I` is the
ideal of a reduced divisor `D` on a smooth variety, these are the sections of the sheaf
`Θ(-log D)` of vector fields tangent to `D` (K. Saito), the sheaf that governs the deformations of
a surface together with an anticanonical boundary. For a principal ideal `(f)` the condition is
`f ∣ D f`, and every derivation is logarithmic along the unit ideal, so off the divisor the
logarithmic derivations are all derivations.

*Normal crossings.* Let `I = (∏ i ∈ s, x i)` be the ideal of the reduced divisor
`∏ i ∈ s, x i = 0`, and suppose each `x i` cancels the product of the others: `x i` divides `y`
whenever it divides `(∏ j ∈ s.erase i, x j) * y`. This holds for prime `x i` none of which
divides another, for example pairwise non-associated primes in a domain
(`Prime.dvd_of_dvd_finsetProd_mul`), and for distinct variables of a polynomial ring
over any commutative ring. Then `D` is logarithmic along `I` exactly when `x i ∣ D (x i)` for every
`i ∈ s`, so the logarithmic derivations along `I` are the intersection of those along the
components `(x i)`. If moreover the
Kähler differentials `Ω[A⁄R]` have a finite basis of differentials `d (x i)`, as for local
coordinates on a smooth variety, and the `x i` for `i ∈ s` are non-zero-divisors, then the
logarithmic derivations form a free `A`-module with basis `x i ∂ᵢ` for `i ∈ s` and `∂ⱼ` for
`j ∉ s`, where the `∂ᵢ` are the derivations `Module.Basis.dualDerivation` dual to the basis
`d (x i)`. This is the local structure of `Θ(-log D)` along a strict normal crossings divisor. For
the coordinate hyperplanes of a polynomial ring it is the basis `X i ∂ᵢ`, `∂ⱼ`.

*Localization.* The extension of a logarithmic derivation along `I` to a localization `T` of `A` is
logarithmic along `I T`. Conversely, when `Ω[A⁄R]` is finitely presented and `I` is finitely
generated, every logarithmic derivation along `I T` is such an extension divided by a
denominator. This is the compatibility of logarithmic derivations with restriction to basic open
subsets.

*Products.* Logarithmic derivations along `I` and `J` are logarithmic along `I * J` and `I ⊓ J`,
and those along `I` are logarithmic along every power `I ^ n`. So a vector field tangent to a
reduced divisor is tangent to the divisor with any multiplicities. The converse may fail: in
characteristic `p` the derivation `d/dx` of `k[x]` preserves `(x ^ p)` but not `(x)`.

## Main declarations

* `Derivation.logarithmic R I`: the logarithmic derivations along `I`, with
  `Derivation.mem_logarithmic_span_iff` (generators suffice),
  `Derivation.mem_logarithmic_span_singleton_iff` (the principal case `f ∣ D f`) and
  `Derivation.conjAlgEquiv_mem_logarithmic_iff` (transport along isomorphisms).
* `Derivation.logarithmic_inf_logarithmic_le_logarithmic_mul`,
  `Derivation.logarithmic_le_logarithmic_pow`, `Derivation.iInf_logarithmic_le_logarithmic_prod`:
  stability under products and powers.
* `Derivation.iterate_mem_of_mem_logarithmic`, `Derivation.iInf_logarithmic_le_logarithmic_iInf`,
  `Derivation.bracket_mem_logarithmic`: stability under iterates, intersections, and Lie brackets.
* `Derivation.mem_logarithmic_span_singleton_prod_iff`,
  `Derivation.logarithmic_span_singleton_prod`: the normal crossings criterion.
* `Derivation.extendOfIsLocalization_mem_logarithmic`,
  `Derivation.exists_extendOfIsLocalization_eq_smul_of_mem_logarithmic`: localization.
* `Derivation.logarithmicBasis`: the basis `x i ∂ᵢ`, `∂ⱼ` of the logarithmic derivations along a
  normal crossings divisor, with coordinates `Derivation.mul_logarithmicBasis_repr_of_mem` and
  `Derivation.logarithmicBasis_repr_of_notMem`, and `Derivation.mvPolynomialLogarithmicBasis`, its
  instance for the coordinate hyperplanes of `MvPolynomial σ R`.

## References

* K. Saito, *Theory of logarithmic differential forms and logarithmic vector fields*,
  J. Fac. Sci. Univ. Tokyo Sect. IA Math. 27 (1980), 265–291, §1.
* M.-H. Saito, T. Takebe, H. Terajima, *Deformation of Okamoto–Painlevé pairs and Painlevé
  equations*, J. Algebraic Geom. 11 (2002), 311–362.
-/

public section

open scoped KaehlerDifferential

namespace Derivation

section Semiring

variable (R : Type*) {A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The **logarithmic derivations** along an ideal `I` of an `R`-algebra `A`: the `R`-derivations
`D : A → A` that preserve `I`, `D I ⊆ I`. They form an `A`-submodule of the derivations of `A`.
For the ideal of a reduced divisor on a smooth variety these are the vector fields tangent to the
divisor, the sections of `Θ(-log D)`. -/
def logarithmic (I : Ideal A) : Submodule A (Derivation R A A) where
  carrier := {D | ∀ a ∈ I, D a ∈ I}
  add_mem' {D E} hD hE a ha := by
    rw [add_apply]
    exact add_mem (hD a ha) (hE a ha)
  zero_mem' a _ := by
    rw [zero_apply]
    exact zero_mem I
  smul_mem' c D hD a ha := by
    rw [smul_apply, smul_eq_mul]
    exact I.mul_mem_left c (hD a ha)

variable {R}

theorem mem_logarithmic_iff {I : Ideal A} {D : Derivation R A A} :
    D ∈ logarithmic R I ↔ ∀ a ∈ I, D a ∈ I :=
  Iff.rfl

/-- A derivation is logarithmic along the ideal generated by a set `s` exactly when it maps the
elements of `s` into that ideal. -/
theorem mem_logarithmic_span_iff {s : Set A} {D : Derivation R A A} :
    D ∈ logarithmic R (Ideal.span s) ↔ ∀ a ∈ s, D a ∈ Ideal.span s := by
  refine ⟨fun h a ha ↦ h a (Ideal.subset_span ha), fun h a ha ↦ ?_⟩
  exact D.apply_mem_of_mem_span le_rfl h ha

/-- A derivation `D` is logarithmic along the principal ideal `(f)` exactly when `f ∣ D f`. -/
@[simp]
theorem mem_logarithmic_span_singleton_iff {f : A} {D : Derivation R A A} :
    D ∈ logarithmic R (Ideal.span {f}) ↔ f ∣ D f := by
  simp only [mem_logarithmic_span_iff, Set.mem_singleton_iff, forall_eq,
    Ideal.mem_span_singleton]

/-- Every derivation is logarithmic along the unit ideal. In particular, on the complement of a
divisor, where its ideal becomes the unit ideal, every derivation is logarithmic. -/
@[simp]
theorem logarithmic_top : logarithmic R (⊤ : Ideal A) = ⊤ :=
  eq_top_iff.mpr fun _ _ _ _ ↦ Submodule.mem_top

/-- Every derivation is logarithmic along the zero ideal. -/
@[simp]
theorem logarithmic_bot : logarithmic R (⊥ : Ideal A) = ⊤ :=
  eq_top_iff.mpr fun D _ a ha ↦ by
    rw [Ideal.mem_bot.mp ha, map_zero]
    exact zero_mem _

/-- Every derivation is logarithmic along `I` exactly when the derivative ideal of `I`, generated
by `I` and the derivatives of its elements, is `I` itself. -/
theorem logarithmic_eq_top_iff {I : Ideal A} :
    logarithmic R I = ⊤ ↔ I.derivativeIdeal R ≤ I := by
  rw [Ideal.derivativeIdeal_le_iff, eq_top_iff]
  exact ⟨fun h ↦ ⟨le_rfl, fun D ↦ h Submodule.mem_top⟩, fun h D _ ↦ h.2 D⟩

/-- Logarithmic derivations are transported along `R`-algebra isomorphisms: `e ∘ D ∘ e⁻¹` is
logarithmic along the image of `I` exactly when `D` is logarithmic along `I`. -/
@[simp]
theorem conjAlgEquiv_mem_logarithmic_iff {B : Type*} [CommSemiring B] [Algebra R B] (e : A ≃ₐ[R] B)
    {I : Ideal A} {D : Derivation R A A} :
    D.conjAlgEquiv e ∈ logarithmic R (I.map (e : A →+* B)) ↔ D ∈ logarithmic R I := by
  refine ⟨fun hD a ha ↦ ?_, fun hD b hb ↦ ?_⟩
  · have h := hD (e a) (Ideal.mem_map_of_mem (e : A →+* B) ha)
    rw [conjAlgEquiv_apply, AlgEquiv.symm_apply_apply] at h
    obtain ⟨a', ha', he⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp h
    rwa [← e.injective he]
  · obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp hb
    rw [RingHom.coe_coe, conjAlgEquiv_apply, AlgEquiv.symm_apply_apply]
    exact Ideal.mem_map_of_mem (e : A →+* B) (hD a ha)

/-! ### Products, intersections and powers -/

/-- A derivation logarithmic along `I` and along `J` is logarithmic along `I ⊓ J`. -/
theorem logarithmic_inf_logarithmic_le_logarithmic_inf (I J : Ideal A) :
    logarithmic R I ⊓ logarithmic R J ≤ logarithmic R (I ⊓ J) :=
  fun _ hD a ha ↦ ⟨hD.1 a ha.1, hD.2 a ha.2⟩

/-- A derivation logarithmic along `I` and along `J` is logarithmic along `I * J`, by the Leibniz
rule. -/
theorem logarithmic_inf_logarithmic_le_logarithmic_mul (I J : Ideal A) :
    logarithmic R I ⊓ logarithmic R J ≤ logarithmic R (I * J) := by
  rintro D ⟨hI, hJ⟩ a ha
  refine Submodule.mul_induction_on ha (fun y hy z hz ↦ ?_) fun y z hy hz ↦ ?_
  · rw [leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_mul hy (hJ z hz)) (Ideal.mul_mem_mul_rev (hI y hy) hz)
  · rw [map_add]
    exact add_mem hy hz

/-- A derivation logarithmic along each of finitely many ideals is logarithmic along their
product. -/
theorem iInf_logarithmic_le_logarithmic_prod {ι : Type*} (s : Finset ι) (I : ι → Ideal A) :
    ⨅ i ∈ s, logarithmic R (I i) ≤ logarithmic R (∏ i ∈ s, I i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.iInf_insert]
    exact (inf_le_inf_left _ ih).trans (logarithmic_inf_logarithmic_le_logarithmic_mul _ _)

/-- A derivation logarithmic along `I` is logarithmic along every power of `I`: a vector field
tangent to a reduced divisor is tangent to the divisor with any multiplicities. -/
theorem logarithmic_le_logarithmic_pow (I : Ideal A) (n : ℕ) :
    logarithmic R I ≤ logarithmic R (I ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact (le_inf ih le_rfl).trans (logarithmic_inf_logarithmic_le_logarithmic_mul _ _)

/-- A derivation `D` with `x i ∣ D (x i)` for every `i ∈ s` is logarithmic along the product
`∏ i ∈ s, x i`. -/
theorem mem_logarithmic_span_singleton_prod_of_dvd {ι : Type*} {s : Finset ι} {x : ι → A}
    {D : Derivation R A A} (h : ∀ i ∈ s, x i ∣ D (x i)) :
    D ∈ logarithmic R (Ideal.span {∏ i ∈ s, x i}) := by
  rw [← Ideal.prod_span_singleton]
  refine iInf_logarithmic_le_logarithmic_prod s _ ?_
  simp only [Submodule.mem_iInf]
  exact fun i hi ↦ mem_logarithmic_span_singleton_iff.mpr (h i hi)

/-- Every iterate of a logarithmic derivation along `I` preserves `I`. -/
theorem iterate_mem_of_mem_logarithmic {I : Ideal A} {D : Derivation R A A}
    (hD : D ∈ logarithmic R I) (n : ℕ) {a : A} (ha : a ∈ I) :
    D^[n] a ∈ I := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hD _ ih

/-- A derivation logarithmic along every ideal in a family is logarithmic along their
intersection. -/
theorem iInf_logarithmic_le_logarithmic_iInf {ι : Type*} (I : ι → Ideal A) :
    ⨅ i, logarithmic R (I i) ≤ logarithmic R (⨅ i, I i) := by
  intro D hD a ha
  rw [Submodule.mem_iInf] at hD
  rw [Ideal.mem_iInf] at ha ⊢
  exact fun i ↦ hD i a (ha i)

end Semiring

variable {R : Type*} {A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The Lie bracket of two logarithmic derivations along `I` is again logarithmic along `I`. -/
theorem bracket_mem_logarithmic {I : Ideal A} {D E : Derivation R A A}
    (hD : D ∈ logarithmic R I) (hE : E ∈ logarithmic R I) :
    ⁅D, E⁆ ∈ logarithmic R I := by
  intro a ha
  rw [Derivation.commutator_apply]
  exact sub_mem (hD _ (hE a ha)) (hE _ (hD a ha))

/-! ### Normal crossings -/

section NormalCrossings

variable {ι : Type*} {s : Finset ι} {x : ι → A}

/-- Let each `x i` for `i ∈ s` cancel the product of the others, as prime `x i` none of which
divides another do (`Prime.dvd_of_dvd_finsetProd_mul`). A derivation logarithmic
along the product `∏ i ∈ s, x i` satisfies `x i ∣ D (x i)` for every `i ∈ s`. -/
theorem dvd_apply_of_mem_logarithmic_span_singleton_prod [DecidableEq ι]
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y) {D : Derivation R A A}
    (hD : D ∈ logarithmic R (Ideal.span {∏ i ∈ s, x i})) {i : ι} (hi : i ∈ s) :
    x i ∣ D (x i) := by
  have hP := mem_logarithmic_span_singleton_iff.mp hD
  rw [← Finset.mul_prod_erase s x hi, leibniz, smul_eq_mul, smul_eq_mul] at hP
  -- `x i` divides `D (∏ x) = x i * D Q + Q * D (x i)` with `Q = ∏_{j ≠ i} x j`, hence `Q * D (x i)`
  exact hx i hi _ <| (dvd_add_right (dvd_mul_right _ _)).mp ((dvd_mul_right (x i) _).trans hP)

/-- **Logarithmic derivations along a normal crossings divisor.** Let each `x i` for `i ∈ s` cancel
the product of the others, as prime `x i` none of which divides another do
(`Prime.dvd_of_dvd_finsetProd_mul`). A derivation `D` is logarithmic along the product
`∏ i ∈ s, x i` exactly when `x i ∣ D (x i)` for every `i ∈ s`. -/
theorem mem_logarithmic_span_singleton_prod_iff [DecidableEq ι]
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y) {D : Derivation R A A} :
    D ∈ logarithmic R (Ideal.span {∏ i ∈ s, x i}) ↔ ∀ i ∈ s, x i ∣ D (x i) :=
  ⟨fun hD _ hi ↦ dvd_apply_of_mem_logarithmic_span_singleton_prod hx hD hi,
    mem_logarithmic_span_singleton_prod_of_dvd⟩

/-- Let each `x i` for `i ∈ s` cancel the product of the others, as prime `x i` none of which
divides another do (`Prime.dvd_of_dvd_finsetProd_mul`). The logarithmic derivations along the
product `∏ i ∈ s, x i` are those logarithmic along each component `x i`. -/
theorem logarithmic_span_singleton_prod [DecidableEq ι]
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y) :
    logarithmic R (Ideal.span {∏ i ∈ s, x i}) = ⨅ i ∈ s, logarithmic R (Ideal.span {x i}) := by
  ext D
  simp only [mem_logarithmic_span_singleton_prod_iff hx, Submodule.mem_iInf,
    mem_logarithmic_span_singleton_iff]

end NormalCrossings

/-! ### Localization -/

section Localization

variable {T : Type*} [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
  (S : Submonoid A) [IsLocalization S T]

/-- The extension to a localization `T` of a derivation logarithmic along `I` is logarithmic along
the extended ideal `I T`. -/
theorem extendOfIsLocalization_mem_logarithmic {I : Ideal A} {D : Derivation R A A}
    (hD : D ∈ logarithmic R I) :
    ((Algebra.linearMap A T).compDer D).extendOfIsLocalization S ∈
      logarithmic R (I.map (algebraMap A T)) := by
  intro t ht
  obtain ⟨⟨⟨a, ha⟩, u⟩, hu⟩ := (IsLocalization.mem_map_algebraMap_iff S T).mp ht
  set D' := ((Algebra.linearMap A T).compDer D).extendOfIsLocalization (T := T) S
  -- `D' (t * u) = D a` lies in `I T`, and so does `t • D' u`; hence so does `u • D' t`
  have h : t * D' (algebraMap A T u) + algebraMap A T u * D' t ∈ I.map (algebraMap A T) := by
    have hl := D'.leibniz t (algebraMap A T u)
    rw [hu, extendOfIsLocalization_algebraMap, smul_eq_mul, smul_eq_mul] at hl
    rw [← hl]
    exact Ideal.mem_map_of_mem _ (hD a ha)
  rw [Ideal.add_mem_iff_right _ (Ideal.mul_mem_right _ _ ht), mul_comm] at h
  exact (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units T u)).mp h

/-- Conversely, let `Ω[A⁄R]` be finitely presented and `I` finitely generated. For every derivation
`D` of the localization `T` logarithmic along `I T` there are `s ∈ S` and a derivation `δ` of `A`
logarithmic along `I` whose extension to `T` is `s • D`. Together with
`Derivation.extendOfIsLocalization_mem_logarithmic`, every logarithmic derivation along `I T` is
the extension of a logarithmic derivation along `I` divided by an element of `S`. -/
theorem exists_extendOfIsLocalization_eq_smul_of_mem_logarithmic
    [Module.FinitePresentation A Ω[A⁄R]] {I : Ideal A} (hI : I.FG) {D : Derivation R T T}
    (hD : D ∈ logarithmic R (I.map (algebraMap A T))) :
    ∃ (s : S) (δ : Derivation R A A), δ ∈ logarithmic R I ∧
      ((Algebra.linearMap A T).compDer δ).extendOfIsLocalization S = algebraMap A T s • D := by
  classical
  obtain ⟨s₀, δ₀, hδ₀⟩ := exists_extendOfIsLocalization_eq_smul S D
  obtain ⟨G, rfl⟩ := hI
  -- each generator `g` has `δ₀ g ∈ I T`, so some `u g ∈ S` brings `δ₀ g` into `I`
  have hgen (g : G) : ∃ u : S, (u : A) * δ₀ g ∈ Ideal.span (G : Set A) := by
    have hg : algebraMap A T (δ₀ g) ∈ (Ideal.span (G : Set A)).map (algebraMap A T) := by
      have h := congr($hδ₀ (algebraMap A T g))
      simp only [extendOfIsLocalization_algebraMap, smul_apply, smul_eq_mul,
        LinearMap.compDer_apply, Algebra.linearMap_apply] at h
      rw [h]
      exact Ideal.mul_mem_left _ _ (hD _ (Ideal.mem_map_of_mem _ (Ideal.subset_span g.property)))
    obtain ⟨u, hu, hmem⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff S T _ _).mp hg
    exact ⟨⟨u, hu⟩, hmem⟩
  choose u hu using hgen
  refine ⟨(∏ g, u g) * s₀, (∏ g, (u g : A)) • δ₀, mem_logarithmic_span_iff.mpr fun g hg ↦ ?_, ?_⟩
  · convert Ideal.mul_mem_right (∏ v ∈ Finset.univ.erase ⟨g, hg⟩, (u v : A)) _ (hu ⟨g, hg⟩)
      using 1
    rw [smul_apply, smul_eq_mul, ← Finset.mul_prod_erase Finset.univ (fun g ↦ (u g : A))
      (Finset.mem_univ ⟨g, hg⟩)]
    ring
  · ext t
    simp only [_root_.map_smul, extendOfIsLocalization_smul_apply, hδ₀, smul_apply,
      Algebra.smul_def, Submonoid.coe_mul, Submonoid.coe_finsetProd, map_mul, map_prod]
    ring

end Localization

/-! ### Bases of logarithmic derivations -/

section Basis

variable {ι : Type*} {b : Module.Basis ι A Ω[A⁄R]} {x : ι → A} [DecidableEq ι] {s : Finset ι}

private theorem weight_smul_dualDerivation_mem
    (hs : ∀ i, KaehlerDifferential.D R A (x i) = b i) (i : ι) :
    (if i ∈ s then x i else 1) • b.dualDerivation i ∈
      logarithmic R (Ideal.span {∏ i ∈ s, x i}) := by
  refine mem_logarithmic_span_singleton_prod_of_dvd fun j hj ↦ ?_
  rw [smul_apply, Module.Basis.dualDerivation_apply_of_kaehlerD_eq hs, smul_eq_mul]
  split_ifs with h₁ h₂ <;> simp_all

variable [Fintype ι]

/-- **The logarithmic derivations along a normal crossings divisor are free.** Let `d (x i)` be a
finite basis of `Ω[A⁄R]` and let the `x i` for `i ∈ s` be non-zero-divisors, each cancelling the
product of the others (as prime `x i` none of which divides another do). Then the logarithmic
derivations along `∏ i ∈ s, x i` have the basis `x i ∂ᵢ` for `i ∈ s` and `∂ⱼ` for `j ∉ s`
(`Derivation.coe_logarithmicBasis`). -/
noncomputable def logarithmicBasis (hs : ∀ i, KaehlerDifferential.D R A (x i) = b i)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors A) :
    Module.Basis ι A (logarithmic R (Ideal.span {∏ i ∈ s, x i})) := by
  refine Module.Basis.mk (v := fun i ↦ ⟨_, weight_smul_dualDerivation_mem hs i⟩) ?_ ?_
  · -- evaluating a relation `∑ c i • w i • ∂ᵢ = 0` at `x j` gives `c j * w j = 0`
    refine LinearIndependent.of_comp (logarithmic R _).subtype ?_
    refine Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_
    simp only [Function.comp_apply, Submodule.subtype_apply, smul_smul] at hc
    have h := congr($hc (x j))
    rw [Module.Basis.sum_smul_dualDerivation_apply_of_kaehlerD_eq hs, zero_apply] at h
    split_ifs at h with hj
    · exact (mem_nonZeroDivisors_iff_right.mp (hreg j hj)) _ (by rw [← h, mul_comm])
    · rwa [mul_one] at h
  · -- a logarithmic derivation is `∑ (D (x i) / w i) • w i • ∂ᵢ`
    rintro ⟨D, hD⟩ -
    have hdiv (i : ι) : (if i ∈ s then x i else 1) ∣ D (x i) := by
      split_ifs with hi
      · exact dvd_apply_of_mem_logarithmic_span_singleton_prod hx hD hi
      · exact one_dvd _
    choose c hc using hdiv
    refine Submodule.mem_span_range_iff_exists_fun A |>.mpr ⟨c, Subtype.ext ?_⟩
    simp only [Submodule.coe_sum, Submodule.coe_smul, smul_smul]
    refine Derivation.ext_of_kaehlerD_eq_basis hs fun j ↦ ?_
    rw [Module.Basis.sum_smul_dualDerivation_apply_of_kaehlerD_eq hs, hc j, mul_comm]

/-- The basis vectors of `Derivation.logarithmicBasis` are `x i ∂ᵢ` for `i ∈ s` and `∂ᵢ` for
`i ∉ s`. -/
@[simp]
theorem coe_logarithmicBasis (hs : ∀ i, KaehlerDifferential.D R A (x i) = b i)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors A) (i : ι) :
    (logarithmicBasis hs hx hreg i : Derivation R A A) =
      (if i ∈ s then x i else 1) • b.dualDerivation i := by
  simp [logarithmicBasis]

private theorem logarithmicBasis_repr_mul (hs : ∀ i, KaehlerDifferential.D R A (x i) = b i)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors A) (D : logarithmic R (Ideal.span {∏ i ∈ s, x i}))
    (i : ι) :
    (logarithmicBasis hs hx hreg).repr D i * (if i ∈ s then x i else 1) =
      (D : Derivation R A A) (x i) := by
  have h := congr(($((logarithmicBasis hs hx hreg).sum_repr D) : Derivation R A A) (x i))
  simp only [Submodule.coe_sum, Submodule.coe_smul, coe_logarithmicBasis, smul_smul] at h
  rwa [Module.Basis.sum_smul_dualDerivation_apply_of_kaehlerD_eq hs] at h

/-- The coordinate along `x i ∂ᵢ`, `i ∈ s`, of a logarithmic derivation `D` in
`Derivation.logarithmicBasis` is `D (x i) / x i`. -/
theorem mul_logarithmicBasis_repr_of_mem (hs : ∀ i, KaehlerDifferential.D R A (x i) = b i)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors A) (D : logarithmic R (Ideal.span {∏ i ∈ s, x i}))
    {i : ι} (hi : i ∈ s) :
    x i * (logarithmicBasis hs hx hreg).repr D i = (D : Derivation R A A) (x i) := by
  simpa [hi, mul_comm] using logarithmicBasis_repr_mul hs hx hreg D i

/-- The coordinate along `∂ⱼ`, `j ∉ s`, of a logarithmic derivation `D` in
`Derivation.logarithmicBasis` is `D (x j)`. -/
@[simp]
theorem logarithmicBasis_repr_of_notMem (hs : ∀ i, KaehlerDifferential.D R A (x i) = b i)
    (hx : ∀ i ∈ s, ∀ y, x i ∣ (∏ j ∈ s.erase i, x j) * y → x i ∣ y)
    (hreg : ∀ i ∈ s, x i ∈ nonZeroDivisors A) (D : logarithmic R (Ideal.span {∏ i ∈ s, x i}))
    {j : ι} (hj : j ∉ s) :
    (logarithmicBasis hs hx hreg).repr D j = (D : Derivation R A A) (x j) := by
  simpa [hj] using logarithmicBasis_repr_mul hs hx hreg D j

end Basis

/-! ### Polynomial rings -/

section MvPolynomial

open MvPolynomial

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **Logarithmic derivations along coordinate hyperplanes.** Over any commutative ring `R`, the
logarithmic
derivations of `R[X_σ]` along the union `∏ i ∈ s, X i = 0` of coordinate hyperplanes form a free
module with basis `X i ∂ᵢ` for `i ∈ s` and `∂ⱼ` for `j ∉ s`
(`Derivation.coe_mvPolynomialLogarithmicBasis`). -/
noncomputable def mvPolynomialLogarithmicBasis (s : Finset σ) :
    Module.Basis σ (MvPolynomial σ R)
      (logarithmic R (Ideal.span {∏ i ∈ s, (X i : MvPolynomial σ R)})) :=
  logarithmicBasis (fun i ↦ (KaehlerDifferential.mvPolynomialBasis_apply R σ i).symm)
    (fun _ _ _ ↦ (X_dvd_prod_X_mul_iff (Finset.notMem_erase _ _)).mp)
    fun _ _ ↦ isRegular_X.mem_nonZeroDivisors

/-- The basis vectors of `Derivation.mvPolynomialLogarithmicBasis` are `X i ∂ᵢ` for `i ∈ s` and
`∂ᵢ` for `i ∉ s`. -/
@[simp]
theorem coe_mvPolynomialLogarithmicBasis (s : Finset σ) (i : σ) :
    (mvPolynomialLogarithmicBasis (R := R) s i :
      Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) =
      (if i ∈ s then (X i : MvPolynomial σ R) else 1) • pderiv i := by
  rw [mvPolynomialLogarithmicBasis, coe_logarithmicBasis,
    KaehlerDifferential.dualDerivation_mvPolynomialBasis]

/-- The coordinate along `X i ∂ᵢ`, `i ∈ s`, of a logarithmic derivation `D` in
`Derivation.mvPolynomialLogarithmicBasis` is `D (X i) / X i`. -/
theorem mul_mvPolynomialLogarithmicBasis_repr_of_mem {s : Finset σ}
    (D : logarithmic R (Ideal.span {∏ i ∈ s, (X i : MvPolynomial σ R)})) {i : σ} (hi : i ∈ s) :
    X i * (mvPolynomialLogarithmicBasis s).repr D i =
      (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (X i) :=
  mul_logarithmicBasis_repr_of_mem _ _ _ D hi

/-- The coordinate along `∂ⱼ`, `j ∉ s`, of a logarithmic derivation `D` in
`Derivation.mvPolynomialLogarithmicBasis` is `D (X j)`. -/
@[simp]
theorem mvPolynomialLogarithmicBasis_repr_of_notMem {s : Finset σ}
    (D : logarithmic R (Ideal.span {∏ i ∈ s, (X i : MvPolynomial σ R)})) {j : σ} (hj : j ∉ s) :
    (mvPolynomialLogarithmicBasis s).repr D j =
      (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (X j) :=
  logarithmicBasis_repr_of_notMem _ _ _ D hj

end MvPolynomial

end Derivation
