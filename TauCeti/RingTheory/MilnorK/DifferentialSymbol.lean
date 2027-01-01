/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.Derivation.LogDeriv
public import TauCeti.RingTheory.Kaehler.DeRham.InverseCartier
public import TauCeti.RingTheory.MilnorK.Grading
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.Group.Coprime
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.RingTheory.Kaehler.DeRham.FormallySmooth
import TauCeti.RingTheory.Kaehler.PBasis
import TauCeti.RingTheory.Kaehler.UnramifiedBase

/-!
# The differential symbol of Milnor K-theory

Let `R` be an `A`-algebra, with Kähler differentials `Ω[R⁄A]` and de Rham algebra
`⋀_R Ω[R⁄A]`. The **differential symbol**

`dlog : K_*ᴹ(R) → ⋀_R Ω[R⁄A]`, `{a₁, …, aₙ} ↦ da₁ / a₁ ∧ ⋯ ∧ daₙ / aₙ`,

is the graded ring homomorphism `TauCeti.MilnorK.dlog A` sending a degree-one symbol `{a}` to the
logarithmic differential `a⁻¹ da`. It is well defined because the Steinberg relation holds for
logarithmic differentials: if `a + b = 1` then `db = -da`, so `da / a ∧ db / b` is a multiple of
`da ∧ da = 0`. It maps `K_nᴹ(R)` into `Ωⁿ = ⋀ⁿ_R Ω[R⁄A]`.

Every differential symbol is a closed form, since `d(a⁻¹ da) = da⁻¹ ∧ da = -a⁻² da ∧ da = 0` and
the closed forms are stable under products. The symbol is natural in `A`-algebra maps. When an
integer `n` vanishes in `R`, for instance `n = p` in characteristic `p`, the symbol kills
`n K_*ᴹ(R)`, so in characteristic `p` it factors through `K_*ᴹ(R)/p`.

In characteristic `p` the inverse Cartier operator `C⁻¹`, `db ↦ [b ^ (p - 1) db]`, fixes
logarithmic differentials, since `C⁻¹ (a⁻¹ da) = [a ^ (-p) a ^ (p - 1) da] = [a⁻¹ da]`. Hence
`C⁻¹ (dlog x) = [dlog x]` for every `x`, and `dlog` maps `K_nᴹ(R)` into the logarithmic `n`-forms
`ν(n)`. As `ν(n)` is killed by `p`, this gives a homomorphism `dlog : K_nᴹ(R)/p → ν(n)`
(`TauCeti.MilnorK.dlogModP`).

The differential symbol of a degree-one symbol `{a}` vanishes exactly when `da = 0`. Let `k` be a
field of characteristic `p` over a base ring `A` whose image lies in `k ^ p` (e.g. `ℤ` or `𝔽ₚ`).
Then the logarithmic differential of a unit `a` vanishes exactly when `a` is a `p`-th power,
because the universal derivation of `k` over `A` has kernel `k ^ p`. Hence on
`K₁ᴹ(k) = kˣ` the kernel of `dlog` is exactly `p K₁ᴹ(k)`: the differential symbol is injective on
`K₁ᴹ(k)/p = kˣ/kˣᵖ`. This is the degree-one case of the Bloch–Kato–Gabber theorem identifying
`K_nᴹ(k)/p` with the logarithmic forms in `Ωⁿ_k`, which is the input to Izhboldin's theorem that
`K_nᴹ(k)` has no `p`-torsion.

## Main definitions

* `TauCeti.MilnorK.dlog A`: the differential symbol `K_*ᴹ(R) → ⋀_R Ω[R⁄A]`, a graded ring
  homomorphism.
* `TauCeti.MilnorK.dlogModP p A n`: in characteristic `p`, the homomorphism `K_nᴹ(R)/p → ν(n)`
  into the logarithmic `n`-forms induced by `dlog`.

## Main results

* `TauCeti.MilnorK.dlog_ofUnit`, `TauCeti.MilnorK.dlog_symbol`: the values on symbols.
* `TauCeti.MilnorK.dlog_mem_exteriorPower`: `dlog` maps `K_nᴹ(R)` into `⋀ⁿ_R Ω[R⁄A]`.
* `TauCeti.MilnorK.extDeriv_dlog`: every differential symbol is closed.
* `TauCeti.MilnorK.map_dlog`: naturality along `A`-algebra homomorphisms.
* `TauCeti.MilnorK.dlog_eq_map_of_dlog_map_eq_map`: descent along a formally smooth extension.
* `TauCeti.MilnorK.map_kaehlerDifferentialMap_dlog`: compatibility with a change of base ring.
* `TauCeti.MilnorK.dlog_eq_zero_iff_dlog_eq_zero`: in characteristic `p`, the kernel of `dlog` is
  the same over all base rings whose image consists of `p`-th powers; hence so is injectivity of
  `dlogModP` (`TauCeti.MilnorK.injective_dlogModP_iff_injective_dlogModP`), which also passes
  along ring isomorphisms (`TauCeti.MilnorK.injective_dlogModP_of_ringEquiv`).
* `TauCeti.MilnorK.dlog_nsmul_eq_zero`: `dlog (n • x) = 0` whenever `n = 0` in `R`.
* `TauCeti.MilnorK.exists_dlog_zsmul_eq_of_coprime`: in characteristic `p`, if a multiple `m ω` with
  `m` prime to `p` is a differential symbol, then so is `ω`.
* `TauCeti.MilnorK.inverseCartier_dlog`: in characteristic `p`, the inverse Cartier operator fixes
  every differential symbol.
* `TauCeti.MilnorK.dlog_mem_logarithmicForms`: in characteristic `p`, `dlog` maps `K_nᴹ(R)` into
  the logarithmic `n`-forms.
* `TauCeti.MilnorK.dlog_ofUnit_eq_zero_iff_D_eq_zero`: `dlog {a} = 0` exactly when `da = 0`.
* `TauCeti.MilnorK.dlog_ofUnit_eq_zero_iff`: in characteristic `p`, over a base ring `A` whose
  image lies in `k ^ p`, `dlog {a} = 0` exactly when `a` is a `p`-th power.
* `TauCeti.MilnorK.dlog_eq_zero_iff_exists_nsmul_eq`: in characteristic `p`, over a base ring `A`
  whose image lies in `k ^ p`, the kernel of `dlog` on `K₁ᴹ(k)` is `p K₁ᴹ(k)`.
* `TauCeti.MilnorK.injective_dlogModP_iff`, `TauCeti.MilnorK.surjective_dlogModP_iff`:
  injectivity and surjectivity of `dlogModP` in terms of `dlog`.
* `TauCeti.MilnorK.bijective_dlogModP_zero`: `K_0ᴹ(R)/p = ℤ/p → ν(0)` is an isomorphism for a
  domain `R` of characteristic `p`.
* `TauCeti.MilnorK.map_coe_dlogModP`: naturality of `dlogModP`.

## References

* S. Bloch and K. Kato, *p-adic étale cohomology*, Publ. Math. IHÉS **63** (1986), §2.
* C. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Chapter III, §7.
-/

public section

open KaehlerDifferential

namespace TauCeti.MilnorK

section CommRing

variable (A : Type*) {R S : Type*} [CommRing A] [CommRing R] [CommRing S] [Algebra A R]
  [Algebra A S]

/-- The **differential symbol** `K_*ᴹ(R) → ⋀_R Ω[R⁄A]` of Milnor K-theory, the graded ring
homomorphism sending `{a₁, …, aₙ}` to `da₁ / a₁ ∧ ⋯ ∧ daₙ / aₙ`. -/
noncomputable def dlog : degree R →+*ᵍ fun n : ℕ ↦ ⋀[R]^n Ω[R⁄A] :=
  gradedLift _ ((ExteriorAlgebra.ι R).toAddMonoidHom.comp (D A R).logDeriv)
    (fun _ ↦ TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)
    fun a b h ↦ by
      simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
        (D A R).logDeriv_of_add_eq_one h, map_smul, mul_smul_comm, ExteriorAlgebra.ι_sq_zero,
        smul_zero]

variable {A}

/-- The differential symbol of a degree-one symbol `{a}` is the logarithmic differential
`a⁻¹ da`. -/
@[simp]
theorem dlog_ofUnit (a : Rˣ) :
    dlog A (ofUnit a) = (↑a⁻¹ : R) • ExteriorAlgebra.ι R (D A R a) := by
  refine (gradedLift_ofUnit _ _ _ _ a).trans ?_
  rw [AddMonoidHom.comp_apply, Derivation.logDeriv_apply, LinearMap.toAddMonoidHom_coe, map_smul]

/-- The differential symbol of `{a₁, …, aₙ}` is the product `∏ aᵢ⁻¹ daᵢ` in the de Rham
algebra. -/
theorem dlog_symbol (l : List Rˣ) :
    dlog A (symbol l) = (l.map fun a : Rˣ ↦ (↑a⁻¹ : R) • ExteriorAlgebra.ι R (D A R a)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => rw [symbol_cons, map_mul, dlog_ofUnit, ih, List.map_cons, List.prod_cons]

/-- The differential symbol of a degree-one symbol `{a}` vanishes exactly when `da = 0`. -/
theorem dlog_ofUnit_eq_zero_iff_D_eq_zero (a : Rˣ) : dlog A (ofUnit a) = 0 ↔ D A R a = 0 := by
  rw [dlog_ofUnit, ← map_smul, ExteriorAlgebra.ι_eq_zero_iff, ← Derivation.logDeriv_apply,
    Derivation.logDeriv_eq_zero_iff]

/-- The differential symbol maps `K_nᴹ(R)` into the `n`-forms `⋀ⁿ_R Ω[R⁄A]`. -/
theorem dlog_mem_exteriorPower {n : ℕ} {x : MilnorK R} (hx : x ∈ degree R n) :
    dlog A x ∈ ⋀[R]^n Ω[R⁄A] :=
  GradedFunLike.map_mem (dlog A) hx

/-- **Every differential symbol is closed**: `d (dlog x) = 0` in the de Rham algebra. -/
@[simp]
theorem extDeriv_dlog (x : MilnorK R) : KaehlerDeRham.extDeriv A R (dlog A x) = 0 := by
  induction x using induction_on_symbol with
  | symbol l =>
    rw [dlog_symbol]
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, KaehlerDeRham.extDeriv_mul,
        KaehlerDeRham.extDeriv_units_inv_smul_ι_D, ih]
      simp
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | zsmul n x hx => rw [map_zsmul, map_zsmul, hx, smul_zero]

/-- **Naturality** of the differential symbol along an `A`-algebra homomorphism `f : R → S`. -/
theorem map_dlog (f : R →ₐ[A] S) (x : MilnorK R) :
    KaehlerDeRham.map f (dlog A x) = dlog A (map (f : R →+* S) x) := by
  have h : (RingHomClass.toRingHom (KaehlerDeRham.map f)).comp (dlog A).toRingHom =
      (dlog A).toRingHom.comp (map (f : R →+* S)) :=
    ringHom_ext fun a ↦ by
      simp only [RingHom.comp_apply, RingHom.coe_coe, GradedRingHom.coe_toRingHom, dlog_ofUnit,
        KaehlerDeRham.map_smul, KaehlerDeRham.map_ι, KaehlerDifferential.mapSemilinear_D,
        map_ofUnit]
      simp
  exact congr($h x)

/-- **Descent of differential symbols along a formally smooth extension.** Let `K` be a faithful
formally smooth `E`-algebra over `F`, for instance a separable extension of fields, let `Ω[E⁄A]` be
projective, and let `ω` be a form on `F`. If the differential symbol of the
image of `y ∈ K_*ᴹ(E)` over `K` is the pullback of `ω` to `K`, then the differential symbol of `y`
is the pullback of `ω` to `E`. -/
theorem dlog_eq_map_of_dlog_map_eq_map {A F E K : Type*} [CommRing A] [CommRing F] [CommRing E]
    [CommRing K] [Algebra A F] [Algebra A E] [Algebra A K] [Algebra F E] [Algebra F K] [Algebra E K]
    [IsScalarTower A F E] [IsScalarTower A F K] [IsScalarTower A E K] [IsScalarTower F E K]
    [Algebra.FormallySmooth E K] [FaithfulSMul E K] [Module.Projective E Ω[E⁄A]]
    {ω : ExteriorAlgebra F Ω[F⁄A]} {y : MilnorK E}
    (h : dlog A (map (algebraMap E K) y) = KaehlerDeRham.map (IsScalarTower.toAlgHom A F K) ω) :
    dlog A y = KaehlerDeRham.map (IsScalarTower.toAlgHom A F E) ω := by
  apply KaehlerDeRham.map_toAlgHom_injective_of_formallySmooth (R := A) (A := E) (B := K)
  have hc : IsScalarTower.toAlgHom A E K = (IsScalarTower.toAlgHom F E K).restrictScalars A := by
    ext; simp
  rw [map_dlog, IsScalarTower.coe_toAlgHom, h, hc, KaehlerDeRham.map_restrictScalars_map_toAlgHom]

/-- **Change of base ring**: the canonical map from the forms over `A` to those over an
`A`-algebra `B` sends the differential symbol over `A` to the differential symbol over `B`. -/
@[simp]
theorem map_kaehlerDifferentialMap_dlog (B : Type*) [CommRing B] [Algebra A B] [Algebra B R]
    [IsScalarTower A B R] (x : MilnorK R) :
    ExteriorAlgebra.map (KaehlerDifferential.map A B R R) (dlog A x) = dlog B x := by
  have h : (RingHomClass.toRingHom (ExteriorAlgebra.map (KaehlerDifferential.map A B R R))).comp
      (dlog A).toRingHom = (dlog B).toRingHom :=
    ringHom_ext fun a ↦ by simp [KaehlerDifferential.map_D]
  exact congr($h x)

/-- If the image of `B` in `R` consists of elements with `db = 0` in `Ω[R⁄A]`, the differential
symbols over `A` and over `B` have the same kernel. -/
theorem dlog_eq_zero_iff_of_forall_D_algebraMap_eq_zero {B : Type*} [CommRing B] [Algebra A B]
    [Algebra B R] [IsScalarTower A B R] (h : ∀ b : B, D A R (algebraMap B R b) = 0)
    (x : MilnorK R) : dlog B x = 0 ↔ dlog A x = 0 := by
  let e := LinearEquiv.ofBijective _ (map_bijective_of_forall_D_algebraMap_eq_zero A B R h)
  have hinj : Function.Injective (ExteriorAlgebra.map (KaehlerDifferential.map A B R R)) :=
    ExteriorAlgebra.map_injective ⟨e.symm.toLinearMap, LinearMap.ext e.symm_apply_apply⟩
  rw [← map_kaehlerDifferentialMap_dlog (A := A) B, map_eq_zero_iff _ hinj]

/-- The differential symbol kills `n K_*ᴹ(R)` whenever the integer `n` vanishes in `R`; in
characteristic `p` it factors through `K_*ᴹ(R)/p`. -/
theorem dlog_nsmul_eq_zero {n : ℕ} (hn : (n : R) = 0) (x : MilnorK R) : dlog A (n • x) = 0 := by
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul R, hn, zero_smul]

/-- In characteristic `p`, if `m ω` is a differential symbol for some `m` prime to `p`, then so is
`ω`: the integer `m` is invertible modulo `p`, and `p` kills all forms. -/
theorem exists_dlog_zsmul_eq_of_coprime (p : ℕ) [CharP R p] {m : ℕ} (hm : m.Coprime p)
    {ω : ExteriorAlgebra R Ω[R⁄A]} {z : MilnorK R} (hz : dlog A z = m • ω) :
    ∃ c : ℤ, dlog A (c • z) = ω := by
  obtain ⟨c, d, hcd⟩ := exists_zsmul_add_zsmul_eq_of_coprime (G := ExteriorAlgebra R Ω[R⁄A]) hm
  have hpω : p • ω = 0 := by rw [← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero, zero_smul]
  exact ⟨c, by simpa [hz, hpω] using hcd ω⟩

end CommRing

section CharP

variable {p : ℕ} [Fact p.Prime] {A k : Type*} [CommRing A] [Field k] [ExpChar k p] [Algebra A k]

/-- In a field of characteristic `p`, the differential symbol of a unit `a` vanishes exactly when
`a` is a `p`-th power, for any base ring `A` whose image lies in `k ^ p`. -/
theorem dlog_ofUnit_eq_zero_iff (hA : ∀ r : A, algebraMap A k r ∈ (frobenius k p).fieldRange)
    (a : kˣ) : dlog A (ofUnit a) = 0 ↔ ∃ b : kˣ, b ^ p = a := by
  rw [dlog_ofUnit_eq_zero_iff_D_eq_zero, D_eq_zero_iff_mem_fieldRange_frobenius hA]
  constructor
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact a.ne_zero
        (by simpa [frobenius_def, zero_pow (Fact.out : p.Prime).ne_zero] using hc.symm)
    exact ⟨Units.mk0 c hc0, Units.ext <| by simpa [frobenius_def] using hc⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, by simp [frobenius_def]⟩

/-- In a field of characteristic `p`, the kernel of the differential symbol on `K₁ᴹ(k) = kˣ` is
`p K₁ᴹ(k)`, for any base ring `A` whose image lies in `k ^ p`: `dlog` is injective on
`K₁ᴹ(k)/p`. -/
theorem dlog_eq_zero_iff_exists_nsmul_eq
    (hA : ∀ r : A, algebraMap A k r ∈ (frobenius k p).fieldRange) {x : MilnorK k}
    (hx : x ∈ degree k 1) : dlog A x = 0 ↔ ∃ y ∈ degree k 1, p • y = x := by
  obtain ⟨a, rfl⟩ := mem_degree_one_iff.mp hx
  constructor
  · intro h
    obtain ⟨b, rfl⟩ := (dlog_ofUnit_eq_zero_iff hA a).mp h
    exact ⟨ofUnit b, ofUnit_mem_degree_one b, (ofUnit_pow b p).symm⟩
  · rintro ⟨y, -, hy⟩
    rw [← hy]
    have : CharP k p := (expChar_prime_iff k Fact.out).mp ‹_›
    exact dlog_nsmul_eq_zero (CharP.cast_eq_zero k p) y

/-- In a commutative ring `R` of characteristic `p`, the kernel of the differential symbol is the
same over all base rings whose image consists of `p`-th powers. -/
theorem dlog_eq_zero_iff_dlog_eq_zero {B R : Type*} [CommRing B] [CommRing R] [CharP R p]
    [Algebra A R] [Algebra B R] (hA : ∀ r : A, algebraMap A R r ∈ (frobenius R p).range)
    (hB : ∀ r : B, algebraMap B R r ∈ (frobenius R p).range) (x : MilnorK R) :
    dlog A x = 0 ↔ dlog B x = 0 := by
  have hD {a : R} (ha : a ∈ (frobenius R p).range) : D ℤ R a = 0 := by
    obtain ⟨b, rfl⟩ := ha
    rw [frobenius_def, (D ℤ R).map_pow_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero R p)]
  rw [dlog_eq_zero_iff_of_forall_D_algebraMap_eq_zero (A := ℤ) (B := A) fun r ↦ hD (hA r),
    dlog_eq_zero_iff_of_forall_D_algebraMap_eq_zero (A := ℤ) (B := B) fun r ↦ hD (hB r)]

end CharP

section InverseCartier

variable (p : ℕ) [Fact p.Prime] (A : Type*) {R : Type*} [CommRing A] [CommRing R] [Algebra A R]
  [CharP R p]

/-- **The inverse Cartier operator fixes differential symbols**: in characteristic `p`, for every
element `x` of the Milnor K-ring, `C⁻¹ (dlog x)` is the cohomology class of the closed form
`dlog x`. -/
theorem inverseCartier_dlog (x : MilnorK R) :
    KaehlerDeRham.inverseCartier p A R (dlog A x) =
      Ideal.Quotient.mk _ ⟨dlog A x, (IsDGAlgebra.mem_cycles _).mpr (extDeriv_dlog x)⟩ := by
  have h : (KaehlerDeRham.inverseCartier p A R).comp (dlog A).toRingHom =
      (Ideal.Quotient.mk (KaehlerDeRham.isDGAlgebra A R).boundaries.asIdeal).comp
        ((dlog A).toRingHom.codRestrict (KaehlerDeRham.isDGAlgebra A R).cycles
          fun x ↦ (IsDGAlgebra.mem_cycles _).mpr (extDeriv_dlog x)) :=
    ringHom_ext fun a ↦ by
      simp only [RingHom.comp_apply, GradedRingHom.coe_toRingHom, dlog_ofUnit,
        KaehlerDeRham.inverseCartier_units_inv_smul_ι_D]
      exact congrArg _ (Subtype.ext (dlog_ofUnit a).symm)
  exact congr($h x)

/-- In characteristic `p`, the differential symbol maps `K_nᴹ(R)` into the logarithmic
`n`-forms: every `dlog {u₁, …, uₙ} = u₁⁻¹ du₁ ∧ ⋯ ∧ uₙ⁻¹ duₙ` is a closed `n`-form whose class is
fixed by the inverse Cartier operator. -/
theorem dlog_mem_logarithmicForms {n : ℕ} {x : MilnorK R} (hx : x ∈ degree R n) :
    dlog A x ∈ KaehlerDeRham.logarithmicForms p A R n :=
  (KaehlerDeRham.mem_logarithmicForms_iff p A R).mpr ⟨dlog_mem_exteriorPower hx,
    (IsDGAlgebra.mem_cycles _).mpr (extDeriv_dlog x), (inverseCartier_dlog p A x).symm⟩

end InverseCartier

section ModP

variable (p : ℕ) [Fact p.Prime] (A : Type*) {R S : Type*} [CommRing A] [CommRing R] [CommRing S]
  [Algebra A R] [Algebra A S] [CharP R p] [CharP S p]

/-- In characteristic `p`, the homomorphism `K_nᴹ(R)/p → ν(n)` into the logarithmic `n`-forms
induced by the differential symbol, `{u₁, …, uₙ} ↦ u₁⁻¹ du₁ ∧ ⋯ ∧ uₙ⁻¹ duₙ`. -/
noncomputable def dlogModP (n : ℕ) :
    degree R n ⧸ (nsmulAddMonoidHom (α := degree R n) p).range →+
      KaehlerDeRham.logarithmicForms p A R n :=
  QuotientAddGroup.lift _
    { toFun := fun x ↦ ⟨dlog A (x : MilnorK R), dlog_mem_logarithmicForms p A x.property⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y ↦ Subtype.ext (by simp) } <| by
    rintro _ ⟨x, rfl⟩
    exact Subtype.ext (dlog_nsmul_eq_zero (CharP.cast_eq_zero R p) (x : MilnorK R))

/-- `dlogModP` sends the class of `x ∈ K_nᴹ(R)` to the differential symbol of `x`. -/
@[simp]
theorem coe_dlogModP_mk {n : ℕ} (x : degree R n) :
    (dlogModP p A n (QuotientAddGroup.mk x) : ExteriorAlgebra R Ω[R⁄A]) =
      dlog A (x : MilnorK R) :=
  (rfl)

/-- `K_nᴹ(R)/p → ν(n)` is injective exactly when every class of `K_nᴹ(R)` with vanishing
differential symbol is divisible by `p` in `K_nᴹ(R)`. -/
theorem injective_dlogModP_iff {n : ℕ} :
    Function.Injective (dlogModP p A (R := R) n) ↔
      ∀ x ∈ degree R n, dlog A x = 0 → ∃ y ∈ degree R n, p • y = x := by
  rw [injective_iff_map_eq_zero, QuotientAddGroup.mk_surjective.forall]
  simp only [Subtype.forall, Subtype.ext_iff, coe_dlogModP_mk, QuotientAddGroup.eq_zero_iff,
    AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, ZeroMemClass.coe_zero, Subtype.exists,
    Submodule.coe_smul_of_tower, exists_prop]

variable {A} in
/-- In characteristic `p`, injectivity of `K_nᴹ(R)/p → ν(n)` does not depend on the base ring, as
long as its image consists of `p`-th powers. -/
theorem injective_dlogModP_iff_injective_dlogModP {B : Type*} [CommRing B] [Algebra B R]
    (hA : ∀ r : A, algebraMap A R r ∈ (frobenius R p).range)
    (hB : ∀ r : B, algebraMap B R r ∈ (frobenius R p).range) {n : ℕ} :
    Function.Injective (dlogModP p A (R := R) n) ↔
      Function.Injective (dlogModP p B (R := R) n) := by
  simp only [injective_dlogModP_iff, dlog_eq_zero_iff_dlog_eq_zero hA hB]

variable {A} in
omit [Algebra A S] in
/-- Injectivity of the differential symbol modulo `p` passes along a ring isomorphism `R ≃+* S`,
from any base ring of `R` to any base ring of `S` whose image consists of `p`-th powers. -/
theorem injective_dlogModP_of_ringEquiv {B : Type*} [CommRing B] [Algebra B S] (e : R ≃+* S)
    (hB : ∀ r : B, algebraMap B S r ∈ (frobenius S p).range) {n : ℕ}
    (h : Function.Injective (dlogModP p A (R := R) n)) :
    Function.Injective (dlogModP p B (R := S) n) := by
  refine (injective_dlogModP_iff p B).2 fun x hx h0 ↦ ?_
  have he : map (e : R →+* S) (map (e.symm : S →+* R) x) = x := by
    rw [map_map, RingEquiv.comp_symm, map_id, RingHom.id_apply]
  rw [dlog_eq_zero_iff_dlog_eq_zero (B := ℤ) hB (by simp)] at h0
  obtain ⟨y, hy, hxy⟩ := (injective_dlogModP_iff p A).1 h (map (e.symm : S →+* R) x)
    (map_mem_degree _ hx) <| by
      have he' : ((e.symm : S →+* R).toIntAlgHom : S →+* R) = e.symm :=
        RingHom.ext (RingHom.toIntAlgHom_apply _)
      rw [← map_kaehlerDifferentialMap_dlog (A := ℤ) A, ← he', ← map_dlog, h0, map_zero, map_zero]
  exact ⟨map (e : R →+* S) y, map_mem_degree _ hy, by rw [← map_nsmul, hxy, he]⟩

/-- `K_nᴹ(R)/p → ν(n)` is surjective exactly when every logarithmic `n`-form is the differential
symbol of a class of `K_nᴹ(R)`. -/
theorem surjective_dlogModP_iff {n : ℕ} :
    Function.Surjective (dlogModP p A (R := R) n) ↔
      ∀ ω ∈ KaehlerDeRham.logarithmicForms p A R n, ∃ x ∈ degree R n, dlog A x = ω := by
  simp only [Function.Surjective, QuotientAddGroup.mk_surjective.exists, Subtype.forall,
    Subtype.ext_iff, coe_dlogModP_mk, Subtype.exists, exists_prop]

/-- **The differential symbol modulo `p` in degree zero**: for a domain `R` of characteristic `p`,
`K_0ᴹ(R)/p = ℤ/p` maps isomorphically onto the logarithmic `0`-forms of `R`, the elements of its
prime field. -/
theorem bijective_dlogModP_zero [IsDomain R] :
    Function.Bijective (dlogModP p A (R := R) 0) := by
  constructor
  · rw [injective_dlogModP_iff]
    intro x hx h
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, (m : MilnorK R) = x :=
      ⟨degreeZeroEquiv.symm ⟨x, hx⟩, by
        rw [← coe_degreeZeroEquiv, LinearEquiv.apply_symm_apply]⟩
    rw [map_intCast, ← map_intCast (algebraMap R (ExteriorAlgebra R Ω[R⁄A])),
      ExteriorAlgebra.algebraMap_eq_zero_iff, CharP.intCast_eq_zero_iff R p] at h
    obtain ⟨c, rfl⟩ := h
    exact ⟨c, SetLike.intCast_mem_graded _ c, by simp⟩
  · rw [surjective_dlogModP_iff]
    intro ω hω
    obtain ⟨a, ha, rfl⟩ := (KaehlerDeRham.mem_logarithmicForms_zero_iff p).mp hω
    -- In the fraction field, the solutions of `a ^ p = a` are the elements of the prime field.
    obtain ⟨m, hm⟩ := (mem_bot_iff_intCast p (FractionRing R)).mp
      ((Subfield.mem_bot_iff_pow_eq_self (FractionRing R) p).mpr
        (by rw [← map_pow, ha] : algebraMap R (FractionRing R) a ^ p = _))
    obtain rfl : (m : R) = a :=
      IsFractionRing.injective R (FractionRing R) (by rw [map_intCast, hm])
    exact ⟨m, SetLike.intCast_mem_graded _ m, by simp⟩

variable {A} in
/-- **Naturality** of `K_nᴹ(R)/p → ν(n)` along an `A`-algebra homomorphism `f : R → S`. -/
theorem map_coe_dlogModP (f : R →ₐ[A] S) (n : ℕ)
    (x : degree R n ⧸ (nsmulAddMonoidHom (α := degree R n) p).range) :
    KaehlerDeRham.map f (dlogModP p A n x : ExteriorAlgebra R Ω[R⁄A]) =
      dlogModP p A n (QuotientAddGroup.map _ (nsmulAddMonoidHom (α := degree S n) p).range
        (degreeMap (f : R →+* S) n : degree R n →+ degree S n) (by
          rintro _ ⟨y, rfl⟩
          exact ⟨degreeMap (f : R →+* S) n y, by simp⟩) x) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp [map_dlog]

end ModP

end TauCeti.MilnorK
