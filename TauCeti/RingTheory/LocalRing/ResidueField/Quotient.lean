/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
-- `Nat.card` occurs in the statement of `TauCeti.card_residueField_of_surjective`.
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
public import TauCeti.Algebra.Order.Ring.IsPowMul
import Mathlib.Algebra.CharP.Quotient
import Mathlib.Algebra.Ring.Aut
import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Perfect
import TauCeti.Algebra.GroupWithZero.Units.Finite

/-!
# The quotient by a maximal ideal of a local ring

A local ring `R` has exactly one maximal ideal, so the quotient `R ⧸ 𝔪` by any maximal ideal `𝔪`
is the residue field `κ`, and the quotient by any ideal contained in `𝔪` maps onto `κ`. Likewise,
any surjective `R₀`-algebra map `ψ : R →ₐ[R₀] L` onto a field `L` has kernel `maximalIdeal R` and
identifies `ResidueField R` with `L` as an `R₀`-algebra. More generally, a ring homomorphism from
`R` which vanishes on `𝔪` factors through `κ`, so a nonzero target has the characteristic of `κ`.

## Main declarations

* `TauCeti.isLocalHom_algebraMap_residueField`: `algebraMap R (ResidueField R)` is a local
  homomorphism.
* `TauCeti.residue_eq_residue_iff`: two elements have the same residue exactly when
  their difference lies in the maximal ideal.
* `IsLocalRing.ResidueField.smul_eq_zero_of_mem_maximalIdeal`: the maximal ideal acts by zero
  on the residue field.
* `TauCeti.finite_residueField`: the residue field of a finite local ring is finite.
* `TauCeti.residueFieldLift`: `ResidueField R →+* B` induced by a ring homomorphism `R →+* B` which
  vanishes on the maximal ideal.
* `TauCeti.maximalIdeal_le_ker_algebraMap`: the maximal ideal vanishes in an `R`-algebra if a
  generator does.
* `TauCeti.charP_of_maximalIdeal_le_ker`: a nonzero ring receiving such a homomorphism has the
  characteristic of the residue field.
* `IsLocalRing.add_pow_natCard_residueField_pow`: if the maximal ideal vanishes in an `R`-algebra
  and the residue field has `q` elements, the `q ^ n`-th power map of the algebra is additive.
  `IsLocalRing.sub_pow_natCard_residueField_pow` is the version for differences.
* `IsLocalRing.zpow_powMulEquiv_add`: if moreover the algebra is perfect, the iterated `q`-th root
  maps are additive as well.
* `TauCeti.quotientEquivResidueField`: `R ⧸ 𝔪 ≃ₗ[R] κ` for a maximal ideal `𝔪`,
  sending the class of `r` to `residue R r`.
* `TauCeti.quotientToResidueField`: `R ⧸ I →+* κ` for an ideal `I ≤ 𝔪`, sending the class of `r`
  to `residue R r`; it is surjective, and injective when `I = 𝔪`.
* `TauCeti.infinite_quotient_of_le_maximalIdeal`: if the residue field is infinite, so is `R ⧸ I`
  for every ideal `I ≤ 𝔪`.
* `TauCeti.residueFieldAlgEquivOfSurjective`: `ResidueField R ≃ₐ[R₀] L` induced by a surjective
  `R₀`-algebra map `ψ : R →ₐ[R₀] L` onto a field `L`.
* `TauCeti.natCard_eq_natCard_residueField_of_surjective`: a field onto which a local ring maps has
  as many elements as the residue field.
* `TauCeti.surjective_algebraMap_residueField_iff`: for a local homomorphism `A → B`, the extension
  of residue fields is trivial exactly when `A` surjects onto `ResidueField B`.
* `TauCeti.residueFieldEquivOfSurjective`: `ResidueField A ≃+* ResidueField B` induced by a
  surjective ring homomorphism `A →+* B` of local rings.
* `TauCeti.card_residueField_of_surjective`: along a surjective ring homomorphism of
  local rings, the residue fields have the same number of elements.
* `TauCeti.natCard_residueField_mem_maximalIdeal`: the cast cardinality of the residue field
  lies in the maximal ideal, including when the residue field is infinite.
* `TauCeti.dvd_natCard_residueField`: any element whose principal ideal contains the maximal
  ideal divides the cast cardinality of the residue field.
* `TauCeti.algebraMap_dvd_natCard_residueField`: the same divisibility in every `R`-algebra.
* `IsLocalRing.pow_natCard_residueField_sub_self_mem_maximalIdeal`,
  `IsLocalRing.dvd_pow_natCard_residueField_sub_self`: if the residue field is finite with `q`
  elements, then `a ^ q ≡ a` modulo the maximal ideal, and modulo any element generating it.
* `IsLocalRing.algebraMap_pow_natCard_residueField_of_algebraMap_eq_zero`: in an `R`-algebra in
  which a generator of the maximal ideal vanishes, the image of `R` consists of solutions of
  `a ^ q = a`. So a power-multiplicative function is at most `1` on this image
  (`IsPowMul.apply_algebraMap_le_one_of_algebraMap_eq_zero`).
* `IsPowMul.isNonarchimedean_of_maximalIdeal_le_ker`: if the residue field is finite and the maximal
  ideal vanishes in an `R`-algebra, then every subadditive power-multiplicative function on the
  algebra is nonarchimedean. `IsPowMul.isNonarchimedean_of_algebraMap_eq_zero` is the version for a
  generator of the maximal ideal.
-/

public section

noncomputable section

namespace TauCeti

open IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- The canonical algebra map `R →+* ResidueField R` of a local ring is a local homomorphism. -/
instance isLocalHom_algebraMap_residueField : IsLocalHom (algebraMap R (ResidueField R)) :=
  ResidueField.algebraMap_eq (R := R) ▸ inferInstance

/-- Two elements of a local ring have the same residue if and only if their difference lies in
the maximal ideal. -/
theorem residue_eq_residue_iff {x y : R} :
    residue R x = residue R y ↔ x - y ∈ maximalIdeal R := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]

/-- An element of the maximal ideal of a local ring acts by zero on its residue field. -/
theorem _root_.IsLocalRing.ResidueField.smul_eq_zero_of_mem_maximalIdeal {x : R}
    (hx : x ∈ maximalIdeal R) (v : ResidueField R) : x • v = 0 := by
  rw [Algebra.smul_def, ResidueField.algebraMap_eq, (residue_eq_zero_iff x).mpr hx, zero_mul]

/-- The residue field of a finite local ring is finite. -/
instance finite_residueField [Finite R] : Finite (ResidueField R) :=
  .of_surjective _ residue_surjective

/-- A ring homomorphism from a local ring which vanishes on the maximal ideal factors through the
residue field. For a local homomorphism to a field this is `IsLocalRing.ResidueField.lift`. -/
def residueFieldLift {B : Type*} [Semiring B] (f : R →+* B) (hf : maximalIdeal R ≤ RingHom.ker f) :
    ResidueField R →+* B :=
  Ideal.Quotient.lift (maximalIdeal R) f hf

/-- `residueFieldLift` sends `residue R r` to `f r`. -/
@[simp]
theorem residueFieldLift_residue {B : Type*} [Semiring B] (f : R →+* B)
    (hf : maximalIdeal R ≤ RingHom.ker f) (r : R) : residueFieldLift f hf (residue R r) = f r :=
  Ideal.Quotient.lift_mk _ _ _

/-- If a generator of the maximal ideal of a local ring `R` vanishes in an `R`-algebra `A`, then so
does the maximal ideal. -/
theorem maximalIdeal_le_ker_algebraMap {A : Type*} [Semiring A] [Algebra R A]
    {π : R} (hπ : maximalIdeal R ≤ Ideal.span {π}) (h0 : algebraMap R A π = 0) :
    maximalIdeal R ≤ RingHom.ker (algebraMap R A) :=
  hπ.trans ((Ideal.span_singleton_le_iff_mem _).2 h0)

/-- A nonzero ring which receives a ring homomorphism from a local ring vanishing on the maximal
ideal has the characteristic of the residue field. -/
theorem charP_of_maximalIdeal_le_ker {B : Type*} [Semiring B] [Nontrivial B] {f : R →+* B}
    (hf : maximalIdeal R ≤ RingHom.ker f) (p : ℕ) [CharP (ResidueField R) p] : CharP B p :=
  charP_of_injective_ringHom (residueFieldLift f hf).injective p

/-- The cast cardinality of the residue field lies in the maximal ideal. When the residue field
is infinite, `Nat.card` is zero. -/
theorem natCard_residueField_mem_maximalIdeal :
    (Nat.card (ResidueField R) : R) ∈ maximalIdeal R := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_natCast]
  exact Ideal.Quotient.index_eq_zero (maximalIdeal R)

/-- Every element whose principal ideal contains the maximal ideal divides the cast cardinality
of the residue field. -/
theorem dvd_natCard_residueField {π : R} (hπ : maximalIdeal R ≤ Ideal.span {π}) :
    π ∣ (Nat.card (ResidueField R) : R) :=
  Ideal.mem_span_singleton.1 (hπ natCard_residueField_mem_maximalIdeal)

/-- Every element whose principal ideal contains the maximal ideal divides the cast cardinality
of the residue field in every `R`-algebra. -/
theorem algebraMap_dvd_natCard_residueField {A : Type*} [Semiring A] [Algebra R A] {π : R}
    (hπ : maximalIdeal R ≤ Ideal.span {π}) :
    algebraMap R A π ∣ (Nat.card (ResidueField R) : A) := by
  simpa using map_dvd (algebraMap R A) (dvd_natCard_residueField hπ)

section FiniteResidueField

variable [Finite (ResidueField R)]

/-- If the residue field of a local ring is finite with `q` elements, then `a ^ q ≡ a` modulo the
maximal ideal. -/
theorem _root_.IsLocalRing.pow_natCard_residueField_sub_self_mem_maximalIdeal (a : R) :
    a ^ Nat.card (ResidueField R) - a ∈ maximalIdeal R :=
  residue_eq_residue_iff.1 (by rw [map_pow, pow_natCard])

/-- If the residue field of a local ring is finite with `q` elements, every element whose principal
ideal contains the maximal ideal divides `a ^ q - a`. -/
theorem _root_.IsLocalRing.dvd_pow_natCard_residueField_sub_self {π : R}
    (hπ : maximalIdeal R ≤ Ideal.span {π}) (a : R) : π ∣ a ^ Nat.card (ResidueField R) - a :=
  Ideal.mem_span_singleton.1 (hπ (pow_natCard_residueField_sub_self_mem_maximalIdeal a))

/-- If the residue field of a local ring `R` is finite with `q` elements and the maximal ideal
vanishes in an `R`-algebra `A`, then the `q ^ n`-th power map of `A` is additive. -/
theorem _root_.IsLocalRing.add_pow_natCard_residueField_pow {A : Type*} [CommSemiring A]
    [Algebra R A] (h : maximalIdeal R ≤ RingHom.ker (algebraMap R A)) (s t : A) (n : ℕ) :
    (s + t) ^ Nat.card (ResidueField R) ^ n =
      s ^ Nat.card (ResidueField R) ^ n + t ^ Nat.card (ResidueField R) ^ n := by
  cases subsingleton_or_nontrivial A
  · exact Subsingleton.elim _ _
  cases nonempty_fintype (ResidueField R)
  obtain ⟨p, _⟩ := CharP.exists (ResidueField R)
  obtain ⟨m, hp, hcard⟩ := FiniteField.card (ResidueField R) p
  have : Fact p.Prime := ⟨hp⟩
  have := charP_of_maximalIdeal_le_ker h p
  rw [Nat.card_eq_fintype_card, hcard, ← pow_mul]
  exact add_pow_char_pow s t p _

/-- If the residue field of a local ring `R` is finite with `q` elements and the maximal ideal
vanishes in an `R`-algebra `A`, then the `q ^ n`-th power map of `A` preserves differences. -/
theorem _root_.IsLocalRing.sub_pow_natCard_residueField_pow {A : Type*} [CommRing A]
    [Algebra R A] (h : maximalIdeal R ≤ RingHom.ker (algebraMap R A)) (s t : A) (n : ℕ) :
    (s - t) ^ Nat.card (ResidueField R) ^ n =
      s ^ Nat.card (ResidueField R) ^ n - t ^ Nat.card (ResidueField R) ^ n :=
  eq_sub_of_add_eq (by rw [← add_pow_natCard_residueField_pow h, sub_add_cancel])

/-- If the residue field of a local ring `R` is finite with `q` elements and the maximal ideal
vanishes in a perfect `R`-algebra `A`, then the iterated `q`-th power and `q`-th root maps of `A`
are additive. -/
theorem _root_.IsLocalRing.zpow_powMulEquiv_add {A : Type*} [CommSemiring A] [Algebra R A]
    [PerfectRing A (Nat.card (ResidueField R))]
    (h : maximalIdeal R ≤ RingHom.ker (algebraMap R A)) (k : ℤ) (a b : A) :
    (powMulEquiv A (Nat.card (ResidueField R)) ^ k) (a + b) =
      (powMulEquiv A (Nat.card (ResidueField R)) ^ k) a +
        (powMulEquiv A (Nat.card (ResidueField R)) ^ k) b := by
  let σ : RingAut A := { powMulEquiv A (Nat.card (ResidueField R)) with
    map_add' a b := by simpa using add_pow_natCard_residueField_pow h a b 1 }
  -- By definition: `σ` extends `powMulEquiv`, and `RingAut.toMulAut` forgets the addition.
  have hσ : powMulEquiv A (Nat.card (ResidueField R)) = RingAut.toMulAut A σ :=
    MulEquiv.ext fun _ ↦ rfl
  rw [hσ, ← map_zpow]
  exact map_add (σ ^ k) a b

/-- If the residue field of a local ring `R` is finite with `q` elements and `A` is an `R`-algebra
in which a generator of the maximal ideal vanishes, then the image of `R` in `A` consists of
solutions of `a ^ q = a`. -/
theorem _root_.IsLocalRing.algebraMap_pow_natCard_residueField_of_algebraMap_eq_zero {A : Type*}
    [Semiring A] [Algebra R A] {π : R} (hπ : maximalIdeal R ≤ Ideal.span {π})
    (h0 : algebraMap R A π = 0) (a : R) :
    algebraMap R A a ^ Nat.card (ResidueField R) = algebraMap R A a := by
  obtain ⟨b, hb⟩ := dvd_pow_natCard_residueField_sub_self hπ a
  rw [← map_pow, sub_eq_iff_eq_add'.1 hb, map_add, map_mul, h0, zero_mul, add_zero]

/-- If `A` is an algebra over a local ring `R` with finite residue field and a generator of the
maximal ideal of `R` vanishes in `A`, then a power-multiplicative function on `A` is at most `1` on
the image of `R`. -/
theorem _root_.IsPowMul.apply_algebraMap_le_one_of_algebraMap_eq_zero {A Γ : Type*} [Semiring A]
    [Algebra R A] [MonoidWithZero Γ] [LinearOrder Γ] [ZeroLEOneClass Γ] [PosMulStrictMono Γ]
    {f : A → Γ} (hf : IsPowMul f) {π : R} (hπ : maximalIdeal R ≤ Ideal.span {π})
    (h0 : algebraMap R A π = 0) (a : R) : f (algebraMap R A a) ≤ 1 :=
  hf.apply_le_one_of_pow_eq_self Finite.one_lt_card
    (algebraMap_pow_natCard_residueField_of_algebraMap_eq_zero hπ h0 a)

/-- If `A` is an algebra over a local ring `R` with finite residue field and the maximal ideal of
`R` vanishes in `A`, then every subadditive power-multiplicative function on `A` is
nonarchimedean. -/
theorem _root_.IsPowMul.isNonarchimedean_of_maximalIdeal_le_ker {A Γ F : Type*} [CommSemiring A]
    [Algebra R A] [Field Γ] [LinearOrder Γ] [IsStrictOrderedRing Γ] [Archimedean Γ] [FunLike F A Γ]
    [SubadditiveHomClass F A Γ] {μ : F} (hμ : IsPowMul μ)
    (h : maximalIdeal R ≤ RingHom.ker (algebraMap R A)) : IsNonarchimedean μ := by
  cases subsingleton_or_nontrivial A
  · exact fun x y ↦ (congrArg μ (Subsingleton.elim _ x)).trans_le (le_max_left _ _)
  obtain ⟨p, _⟩ := CharP.exists (ResidueField R)
  have : Fact p.Prime := ⟨CharP.char_is_prime (ResidueField R) p⟩
  have := charP_of_maximalIdeal_le_ker h p
  exact hμ.isNonarchimedean_of_charP p

/-- If `A` is an algebra over a local ring `R` with finite residue field and a generator of the
maximal ideal of `R` vanishes in `A`, then every subadditive power-multiplicative function on `A`
is nonarchimedean. -/
theorem _root_.IsPowMul.isNonarchimedean_of_algebraMap_eq_zero {A Γ F : Type*} [CommSemiring A]
    [Algebra R A] [Field Γ] [LinearOrder Γ] [IsStrictOrderedRing Γ] [Archimedean Γ] [FunLike F A Γ]
    [SubadditiveHomClass F A Γ] {μ : F} (hμ : IsPowMul μ) {π : R}
    (hπ : maximalIdeal R ≤ Ideal.span {π}) (h0 : algebraMap R A π = 0) :
    IsNonarchimedean μ :=
  hμ.isNonarchimedean_of_maximalIdeal_le_ker (maximalIdeal_le_ker_algebraMap hπ h0)

end FiniteResidueField

/-- The quotient of a local ring by a maximal ideal is its residue field, as an `R`-linear
equivalence sending the class of `r` to `residue R r`. -/
def quotientEquivResidueField {𝔪 : Ideal R} (h𝔪 : 𝔪.IsMaximal) :
    (R ⧸ 𝔪) ≃ₗ[R] ResidueField R :=
  -- `𝔪` is the maximal ideal, the kernel of `residue`.
  Submodule.quotEquivOfEq _ _ (by
      ext r
      simp [eq_maximalIdeal h𝔪, ResidueField.algebraMap_eq, residue_eq_zero_iff]) ≪≫ₗ
    (Algebra.linearMap R (ResidueField R)).quotKerEquivOfSurjective residue_surjective

/-- `quotientEquivResidueField` sends the class of `r` to its residue. -/
@[simp]
theorem quotientEquivResidueField_mk {𝔪 : Ideal R} (h𝔪 : 𝔪.IsMaximal) (r : R) :
    quotientEquivResidueField h𝔪 (Ideal.Quotient.mk 𝔪 r) = residue R r :=
  (rfl)

/-- The quotient of a local ring by an ideal `I` contained in the maximal ideal maps onto the
residue field, sending the class of `r` to `residue R r`. -/
def quotientToResidueField {I : Ideal R} (hI : I ≤ maximalIdeal R) :
    R ⧸ I →+* ResidueField R :=
  Ideal.Quotient.lift I (residue R) fun _ ha ↦ (residue_eq_zero_iff _).mpr (hI ha)

/-- `quotientToResidueField` sends the class of `r` to its residue. -/
@[simp]
theorem quotientToResidueField_mk {I : Ideal R} (hI : I ≤ maximalIdeal R) (r : R) :
    quotientToResidueField hI (Ideal.Quotient.mk I r) = residue R r :=
  Ideal.Quotient.lift_mk _ _ _

/-- The map from `R ⧸ I` to the residue field is surjective. -/
theorem quotientToResidueField_surjective {I : Ideal R} (hI : I ≤ maximalIdeal R) :
    Function.Surjective (quotientToResidueField hI) :=
  Ideal.Quotient.lift_surjective_of_surjective _ _ residue_surjective

/-- The map from `R ⧸ I` to the residue field is injective when `I` is the maximal ideal. -/
theorem quotientToResidueField_injective {I : Ideal R} (hI : I = maximalIdeal R) :
    Function.Injective (quotientToResidueField hI.le) :=
  RingHom.lift_injective_of_ker_le_ideal I _ (ker_residue.trans_le hI.ge)

/-- If the residue field of a local ring is infinite, then so is its quotient by any ideal
contained in the maximal ideal. -/
theorem infinite_quotient_of_le_maximalIdeal [Infinite (ResidueField R)] {I : Ideal R}
    (hI : I ≤ maximalIdeal R) : Infinite (R ⧸ I) :=
  Infinite.of_surjective _ (quotientToResidueField_surjective hI)

/-- A surjective `R₀`-algebra map `ψ : R →ₐ[R₀] L` from a local ring `R` onto a field `L` has
kernel `maximalIdeal R`, inducing an `R₀`-algebra isomorphism `ResidueField R ≃ₐ[R₀] L`. -/
def residueFieldAlgEquivOfSurjective {R₀ L : Type*} [CommRing R₀] [Algebra R₀ R] [Field L]
    [Algebra R₀ L] {ψ : R →ₐ[R₀] L} (hψ : Function.Surjective ψ) :
    ResidueField R ≃ₐ[R₀] L :=
  (Ideal.quotientEquivAlgOfEq R₀ (ker_eq_maximalIdeal ψ.toRingHom hψ).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hψ)

/-- `residueFieldAlgEquivOfSurjective` sends `residue R r` to `ψ r`. -/
@[simp]
theorem residueFieldAlgEquivOfSurjective_residue {R₀ L : Type*} [CommRing R₀] [Algebra R₀ R]
    [Field L] [Algebra R₀ L] {ψ : R →ₐ[R₀] L} (hψ : Function.Surjective ψ) (r : R) :
    residueFieldAlgEquivOfSurjective hψ (residue R r) = ψ r := by
  have hker : maximalIdeal R = RingHom.ker (ψ : R →+* L) :=
    (ker_eq_maximalIdeal ψ.toRingHom hψ).symm
  -- `ResidueField R` is the quotient by `maximalIdeal R` with quotient map `residue R`; rewriting
  -- with `residue_def` would alter the dependent type, so pass to the quotient form directly.
  change Ideal.quotientKerAlgEquivOfSurjective hψ
    (Ideal.quotientEquivAlgOfEq R₀ hker (Ideal.Quotient.mk _ r)) = ψ r
  rw [Ideal.quotientEquivAlgOfEq_mk, Ideal.quotientKerAlgEquivOfSurjective_mk]

/-- The inverse of `residueFieldAlgEquivOfSurjective` sends `ψ r` to `residue R r`. -/
@[simp]
theorem residueFieldAlgEquivOfSurjective_symm_apply {R₀ L : Type*} [CommRing R₀] [Algebra R₀ R]
    [Field L] [Algebra R₀ L] {ψ : R →ₐ[R₀] L} (hψ : Function.Surjective ψ) (r : R) :
    (residueFieldAlgEquivOfSurjective hψ).symm (ψ r) = residue R r :=
  (residueFieldAlgEquivOfSurjective hψ).symm_apply_eq.mpr
    (residueFieldAlgEquivOfSurjective_residue hψ r).symm

/-- A field `L` onto which a local ring `R` surjects has as many elements as the residue field of
`R`. For `L` the residue field of a local `R`-algebra this is the case of a trivial residue field
extension. -/
theorem natCard_eq_natCard_residueField_of_surjective {L : Type*} [Field L] {f : R →+* L}
    (hf : Function.Surjective f) : Nat.card L = Nat.card (ResidueField R) :=
  (Nat.card_congr (residueFieldAlgEquivOfSurjective (ψ := f.toIntAlgHom) hf).toEquiv).symm

/-- For a local homomorphism `A → B`, the map of residue fields is surjective if and only if `A`
surjects onto the residue field of `B`. -/
theorem surjective_algebraMap_residueField_iff {A B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] :
    Function.Surjective (algebraMap (ResidueField A) (ResidueField B)) ↔
      Function.Surjective (algebraMap A (ResidueField B)) := by
  rw [IsScalarTower.algebraMap_eq A (ResidueField A) (ResidueField B), RingHom.coe_comp,
    ResidueField.algebraMap_eq A, residue_surjective.of_comp_iff]

section Surjective

variable {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
  {f : A →+* B}

/-- A surjective ring homomorphism `f : A →+* B` of local rings induces an isomorphism of residue
fields `ResidueField A ≃+* ResidueField B`, sending `residue A a` to `residue B (f a)`; for
instance, the residue field of a local quotient `A ⧸ I` is that of `A`. -/
def residueFieldEquivOfSurjective (hf : Function.Surjective f) :
    ResidueField A ≃+* ResidueField B :=
  haveI := IsLocalHom.of_surjective f hf
  -- A ring homomorphism out of a field is injective; it is onto as `residue B ∘ f` is.
  .ofBijective (ResidueField.map f) ⟨(ResidueField.map f).injective, fun y ↦ by
    obtain ⟨a, rfl⟩ := (residue_surjective.comp hf) y
    exact ⟨residue A a, ResidueField.map_residue f a⟩⟩

/-- `residueFieldEquivOfSurjective` sends `residue A a` to `residue B (f a)`. -/
@[simp]
theorem residueFieldEquivOfSurjective_residue (hf : Function.Surjective f) (a : A) :
    residueFieldEquivOfSurjective hf (residue A a) = residue B (f a) :=
  haveI := IsLocalHom.of_surjective f hf
  ResidueField.map_residue f a

/-- The inverse of `residueFieldEquivOfSurjective` sends `residue B (f a)` to `residue A a`. -/
@[simp]
theorem residueFieldEquivOfSurjective_symm_residue (hf : Function.Surjective f) (a : A) :
    (residueFieldEquivOfSurjective hf).symm (residue B (f a)) = residue A a :=
  (residueFieldEquivOfSurjective hf).symm_apply_eq.mpr
    (residueFieldEquivOfSurjective_residue hf a).symm

/-- Along a surjective ring homomorphism of local rings, the residue fields have the same number
of elements, so the residue field of a quotient `A ⧸ I` by a proper ideal has as many elements as
that of `A`. -/
theorem card_residueField_of_surjective (hf : Function.Surjective f) :
    Nat.card (ResidueField B) = Nat.card (ResidueField A) :=
  (Nat.card_congr (residueFieldEquivOfSurjective hf).toEquiv).symm

end Surjective

end TauCeti
