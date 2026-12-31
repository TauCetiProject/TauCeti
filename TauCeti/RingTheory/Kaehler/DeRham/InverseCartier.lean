/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Cohomology
public import TauCeti.RingTheory.Kaehler.DeRham.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.RingTheory.Derivation.AddPow
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Kaehler.Basic

/-!
# The inverse Cartier operator

Let `S` be an `R`-algebra of prime characteristic `p`, with algebraic de Rham complex
`Ω• = ⋀_S Ω[S⁄R]` and de Rham cohomology algebra `H(Ω•)`, the closed forms modulo the exact forms.
The **inverse Cartier operator** is the ring homomorphism

`C⁻¹ : Ω• → H(Ω•)`, `a ↦ [a ^ p]` for `a ∈ S`, `db ↦ [b ^ (p - 1) db]`,

so that `C⁻¹ (a db₁ ∧ ⋯ ∧ dbₙ) = [a ^ p b₁ ^ (p - 1) ⋯ bₙ ^ (p - 1) db₁ ∧ ⋯ ∧ dbₙ]`. The value
`a ^ p` is closed because `d (a ^ p) = p a ^ (p - 1) da = 0`, and every form `b ^ (p - 1) db` is
closed. The map `db ↦ [b ^ (p - 1) db]` is additive only in cohomology: the defect
`(b + c) ^ (p - 1) d(b + c) - b ^ (p - 1) db - c ^ (p - 1) dc` is the differential of a function
(`Derivation.exists_apply_eq_add_pow_sub_one_smul_sub`); informally, of the divided binomial
expansion `((b + c) ^ p - b ^ p - c ^ p) / p`. It satisfies the Leibniz rule for the
action `s • [ω] = [s ^ p ω]` of `S` on cohomology, so it descends to `Ω[S⁄R]`, and the classes of
closed `1`-forms square to zero, so it extends multiplicatively to all of `Ω•`. The operator is
semilinear along the Frobenius of `S` and maps `n`-forms to cohomology classes of degree `n`.

The inverse Cartier operator fixes logarithmic differentials: `C⁻¹ (u⁻¹ du) = [u⁻¹ du]` for a
unit `u`, because `u ^ (-p) u ^ (p - 1) = u⁻¹`. The **logarithmic `n`-forms** `ν(n)` are the
`n`-forms `ω` that are closed with `[ω] = C⁻¹ ω`, the kernel of `1 - C⁻¹ : Ωⁿ → Ωⁿ / dΩⁿ⁻¹`. They
contain every product `u₁⁻¹ du₁ ∧ ⋯ ∧ uₙ⁻¹ duₙ`, the differential symbols of Milnor K-theory
(`TauCeti.MilnorK.dlog_mem_logarithmicForms`). For a field `S` of characteristic `p` and absolute
differentials (`R = ℤ` or `𝔽ₚ`, or more generally a base whose image lies in `S ^ p`), the theorem
of Bloch, Kato and Gabber says that the differential symbol `K_nᴹ(S) / p → ν(n)` is an
isomorphism.

## Main definitions

* `TauCeti.KaehlerDeRham.inverseCartier p R S`: the inverse Cartier operator
  `⋀_S Ω[S⁄R] →+* H(⋀_S Ω[S⁄R])`.
* `TauCeti.KaehlerDeRham.logarithmicForms p R S n`: the logarithmic `n`-forms, those closed
  `n`-forms whose class is fixed by `C⁻¹`.

## Main results

* `TauCeti.KaehlerDeRham.inverseCartier_algebraMap`, `TauCeti.KaehlerDeRham.inverseCartier_ι_D`:
  `C⁻¹ a = [a ^ p]` and `C⁻¹ (db) = [b ^ (p - 1) db]`.
* `TauCeti.KaehlerDeRham.eq_inverseCartier`: these values determine `C⁻¹` among ring
  homomorphisms.
* `TauCeti.KaehlerDeRham.inverseCartier_smul`: `C⁻¹` is semilinear along the Frobenius of `S`.
* `TauCeti.KaehlerDeRham.inverseCartier_prod_ι_D`:
  `C⁻¹ (db₁ ∧ ⋯ ∧ dbₙ) = [(b₁ ⋯ bₙ) ^ (p - 1) db₁ ∧ ⋯ ∧ dbₙ]`.
* `TauCeti.KaehlerDeRham.inverseCartier_mem_cohomologyGrading`: `C⁻¹` maps `n`-forms to classes
  of degree `n`.
* `TauCeti.KaehlerDeRham.inverseCartier_units_inv_smul_ι_D`: `C⁻¹ (u⁻¹ du) = [u⁻¹ du]`.
* `TauCeti.KaehlerDeRham.mul_mem_logarithmicForms`: the wedge product of a logarithmic `m`-form
  and a logarithmic `n`-form is a logarithmic `(m + n)`-form.
* `TauCeti.KaehlerDeRham.mem_logarithmicForms_zero_iff`: `ν(0)` consists of the functions `a`
  with `a ^ p = a`.
* `TauCeti.KaehlerDeRham.units_inv_smul_ι_D_mem_logarithmicForms`: `u⁻¹ du` is a logarithmic
  `1`-form.
* `TauCeti.KaehlerDeRham.cohomologyMap_inverseCartier`,
  `TauCeti.KaehlerDeRham.map_mem_logarithmicForms`: naturality of `C⁻¹` along the cohomology map
  `(KaehlerDeRham.map f).cohomologyMap`, and preservation of logarithmic `n`-forms.

## References

* P. Cartier, *Une nouvelle opération sur les formes différentielles*, C. R. Acad. Sci. Paris
  **244** (1957), 426–428.
* N. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS **39** (1970),
  §7.2.
* S. Bloch and K. Kato, *p-adic étale cohomology*, Publ. Math. IHÉS **63** (1986), §2.
-/

public section

open KaehlerDifferential

namespace TauCeti.KaehlerDeRham

section Cycles

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The form `b ^ n db` is closed, since `d (b ^ n) ∧ db` is a multiple of `db ∧ db = 0`. -/
theorem pow_smul_ι_D_mem_cycles (b : S) (n : ℕ) :
    b ^ n • ExteriorAlgebra.ι S (D R S b) ∈ (isDGAlgebra R S).cycles := by
  simp [Derivation.leibniz_pow, mul_assoc]

/-- The `n`-th power of a function is closed when the integer `n` vanishes in `S`, since
`d (s ^ n) = n s ^ (n - 1) ds`. -/
theorem algebraMap_pow_mem_cycles {n : ℕ} (hn : (n : S) = 0) (s : S) :
    algebraMap S (ExteriorAlgebra S Ω[S⁄R]) (s ^ n) ∈ (isDGAlgebra R S).cycles := by
  rw [IsDGAlgebra.mem_cycles, extDeriv_algebraMap,
    (D R S).map_pow_eq_zero_of_natCast_eq_zero hn, map_zero]

/-- The form `(b₁ ⋯ bₖ) ^ n db₁ ∧ ⋯ ∧ dbₖ` is closed. -/
theorem prod_pow_smul_prod_ι_D_mem_cycles (l : List S) (n : ℕ) :
    l.prod ^ n • (l.map fun b ↦ ExteriorAlgebra.ι S (D R S b)).prod ∈
      (isDGAlgebra R S).cycles := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons, mul_pow, ← smul_mul_smul_comm]
    exact mul_mem (pow_smul_ι_D_mem_cycles b n) ih

/-- The class of a cycle whose underlying form vanishes is zero. -/
private theorem quotientMk_eq_zero_of_coe_eq_zero {z : (isDGAlgebra R S).cycles}
    (h : (z : ExteriorAlgebra S Ω[S⁄R]) = 0) :
    Ideal.Quotient.mk (isDGAlgebra R S).boundaries.asIdeal z = 0 := by
  rw [show z = 0 from Subtype.ext h, map_zero]

end Cycles

variable (p : ℕ) [hp : Fact p.Prime] (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- The class `[b ^ (p - 1) db]` of the image of `db` under the inverse Cartier operator. -/
private noncomputable def powSubOneClass (b : S) : (isDGAlgebra R S).Cohomology :=
  Ideal.Quotient.mk _ ⟨_, pow_smul_ι_D_mem_cycles (R := R) b (p - 1)⟩

/-- `b ↦ [b ^ (p - 1) db]` is additive. -/
private theorem powSubOneClass_add (b c : S) :
    powSubOneClass p R S (b + c) = powSubOneClass p R S b + powSubOneClass p R S c := by
  obtain ⟨q, hq⟩ := (D R S).exists_apply_eq_add_pow_sub_one_smul_sub p b c
  rw [← sub_eq_zero, ← sub_sub, powSubOneClass, powSubOneClass, powSubOneClass, ← map_sub,
    ← map_sub]
  convert (isDGAlgebra R S).quotientMk_map_eq_zero (algebraMap S _ q) using 2
  refine Subtype.ext ?_
  simp [hq]

variable [CharP S p]

/-- The ring homomorphism `S → H(Ω•)`, `s ↦ [s ^ p]`, through which `S` acts on cohomology. -/
private noncomputable def frobeniusClass : S →+* (isDGAlgebra R S).Cohomology :=
  (Ideal.Quotient.mk _).comp
    ((algebraMap S (ExteriorAlgebra S Ω[S⁄R])).comp (frobenius S p) |>.codRestrict
      (isDGAlgebra R S).cycles fun s ↦ algebraMap_pow_mem_cycles (CharP.cast_eq_zero S p) s)

private theorem frobeniusClass_apply (s : S) :
    frobeniusClass p R S s = Ideal.Quotient.mk _
      ⟨_, algebraMap_pow_mem_cycles (R := R) (CharP.cast_eq_zero S p) s⟩ :=
  rfl

private theorem frobeniusClass_mul_comm (s : S) (x : (isDGAlgebra R S).Cohomology) :
    frobeniusClass p R S s * x = x * frobeniusClass p R S s := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [frobeniusClass_apply, ← map_mul, ← map_mul]
  exact congrArg _ (Subtype.ext (Algebra.commutes _ _))

/-- `b ↦ [b ^ (p - 1) db]` satisfies the Leibniz rule for the Frobenius action of `S`. -/
private theorem powSubOneClass_mul (b c : S) :
    powSubOneClass p R S (b * c) =
      frobeniusClass p R S b * powSubOneClass p R S c +
        frobeniusClass p R S c * powSubOneClass p R S b := by
  rw [powSubOneClass, powSubOneClass, powSubOneClass, frobeniusClass_apply, frobeniusClass_apply,
    ← map_mul, ← map_mul, ← map_add]
  refine congrArg _ (Subtype.ext ?_)
  simp only [Derivation.leibniz, map_add, LinearMap.map_smul, smul_add, smul_smul,
    Subalgebra.coe_add, Subalgebra.coe_mul, ← Algebra.smul_def]
  rw [← pow_sub_one_mul hp.out.ne_zero b, ← pow_sub_one_mul hp.out.ne_zero c]
  congr 2 <;> ring

/-- The additive map `S →₀ S → H(Ω•)` sending `single b c` to `[c ^ p b ^ (p - 1) db]`. -/
private noncomputable def preOneFormClass : (S →₀ S) →+ (isDGAlgebra R S).Cohomology :=
  Finsupp.liftAddHom fun b ↦
    (AddMonoidHom.mulRight (powSubOneClass p R S b)).comp (frobeniusClass p R S).toAddMonoidHom

private theorem preOneFormClass_single (b c : S) :
    preOneFormClass p R S (Finsupp.single b c) = frobeniusClass p R S c * powSubOneClass p R S b :=
  Finsupp.liftAddHom_apply_single _ _ _

private theorem preOneFormClass_smul (s : S) (v : S →₀ S) :
    preOneFormClass p R S (s • v) = frobeniusClass p R S s * preOneFormClass p R S v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [smul_add, map_add, map_add, hv, hw, mul_add]
  | single b c => rw [Finsupp.smul_single, smul_eq_mul, preOneFormClass_single,
      preOneFormClass_single, map_mul, mul_assoc]

/-- The additive map `Ω[S⁄R] → H(Ω•)`, `c db ↦ [c ^ p b ^ (p - 1) db]`. -/
private noncomputable def oneFormClass : Ω[S⁄R] →ₗ[ℤ] (isDGAlgebra R S).Cohomology :=
  TauCeti.KaehlerDifferential.liftOfKerTotal R (preOneFormClass p R S).toIntLinearMap
    fun _ hv ↦ TauCeti.KaehlerDifferential.map_eq_zero_of_mem_kerTotal (preOneFormClass p R S)
      (fun b c ↦ by
        simp [preOneFormClass_single, powSubOneClass_add])
      (fun b c ↦ by
        simp [preOneFormClass_single, powSubOneClass_mul])
      (fun r ↦ by
        rw [preOneFormClass_single, map_one, one_mul, powSubOneClass]
        exact quotientMk_eq_zero_of_coe_eq_zero (by simp))
      (fun s v _ hv ↦ by rw [preOneFormClass_smul, hv, mul_zero])
      hv

private theorem oneFormClass_linearCombination (v : S →₀ S) :
    oneFormClass p R S (Finsupp.linearCombination S (D R S) v) = preOneFormClass p R S v :=
  TauCeti.KaehlerDifferential.liftOfKerTotal_linearCombination _ _ v

private theorem oneFormClass_D (b : S) :
    oneFormClass p R S (D R S b) = powSubOneClass p R S b := by
  simpa [preOneFormClass_single] using oneFormClass_linearCombination p R S (Finsupp.single b 1)

private theorem oneFormClass_smul (s : S) (ω : Ω[S⁄R]) :
    oneFormClass p R S (s • ω) = frobeniusClass p R S s * oneFormClass p R S ω := by
  obtain ⟨v, rfl⟩ := linearCombination_surjective R S ω
  rw [← LinearMap.map_smul, oneFormClass_linearCombination, oneFormClass_linearCombination,
    preOneFormClass_smul]

/-- Every value of `oneFormClass` is the class of a closed `1`-form. -/
private theorem exists_oneFormClass_eq (ω : Ω[S⁄R]) :
    ∃ z : (isDGAlgebra R S).cycles, (z : ExteriorAlgebra S Ω[S⁄R]) ∈
      LinearMap.range (ExteriorAlgebra.ι S) ∧ oneFormClass p R S ω = Ideal.Quotient.mk _ z := by
  induction ω using KaehlerDifferential.inductionOn with
  | D b =>
    exact ⟨_, ⟨_, LinearMap.map_smul (ExteriorAlgebra.ι S) (b ^ (p - 1)) (D R S b)⟩,
      oneFormClass_D p R S b⟩
  | smul s ω ih =>
    obtain ⟨z, ⟨η, hη⟩, h⟩ := ih
    refine ⟨⟨_, algebraMap_pow_mem_cycles (R := R) (CharP.cast_eq_zero S p) s⟩ * z,
      ⟨s ^ p • η, ?_⟩, ?_⟩
    · rw [LinearMap.map_smul, hη, Subalgebra.coe_mul, Algebra.smul_def]
    · rw [oneFormClass_smul, h, frobeniusClass_apply, map_mul]
  | add ω₁ ω₂ ih₁ ih₂ =>
    obtain ⟨z₁, ⟨η₁, hη₁⟩, h₁⟩ := ih₁
    obtain ⟨z₂, ⟨η₂, hη₂⟩, h₂⟩ := ih₂
    exact ⟨z₁ + z₂, ⟨η₁ + η₂, by rw [map_add, hη₁, hη₂, Subalgebra.coe_add]⟩,
      by rw [map_add, h₁, h₂, map_add]⟩

private theorem oneFormClass_mul_self (ω : Ω[S⁄R]) :
    oneFormClass p R S ω * oneFormClass p R S ω = 0 := by
  obtain ⟨z, ⟨η, hη⟩, h⟩ := exists_oneFormClass_eq p R S ω
  rw [h, ← map_mul]
  exact quotientMk_eq_zero_of_coe_eq_zero (by rw [Subalgebra.coe_mul, ← hη,
    ExteriorAlgebra.ι_sq_zero])

private theorem oneFormClass_mem_cohomologyGrading (ω : Ω[S⁄R]) :
    oneFormClass p R S ω ∈ (isDGAlgebra R S).cohomologyGrading 1 := by
  obtain ⟨z, ⟨η, hη⟩, h⟩ := exists_oneFormClass_eq p R S ω
  exact (isDGAlgebra R S).mem_cohomologyGrading.mpr
    ⟨z, hη ▸ ExteriorAlgebra.ι_mem_restrictScalarsIntegerGrading_one η, h.symm⟩

/-- The Frobenius action `s • [ω] = [s ^ p ω]` of `S` on de Rham cohomology, as an algebra
structure. -/
private noncomputable abbrev frobeniusAlgebra : Algebra S (isDGAlgebra R S).Cohomology :=
  (frobeniusClass p R S).toAlgebra' (frobeniusClass_mul_comm p R S)

/-- The inverse Cartier operator as an `S`-algebra homomorphism for the Frobenius action. -/
private noncomputable def inverseCartierAlgHom :
    letI := frobeniusAlgebra p R S
    ExteriorAlgebra S Ω[S⁄R] →ₐ[S] (isDGAlgebra R S).Cohomology :=
  letI := frobeniusAlgebra p R S
  ExteriorAlgebra.lift S ⟨{ toFun := oneFormClass p R S
                            map_add' := map_add _
                            map_smul' := oneFormClass_smul p R S },
    oneFormClass_mul_self p R S⟩

/-- The **inverse Cartier operator** `C⁻¹ : ⋀_S Ω[S⁄R] → H(⋀_S Ω[S⁄R])` of an `R`-algebra `S` of
prime characteristic `p`: the ring homomorphism with `C⁻¹ a = [a ^ p]` for `a ∈ S` and
`C⁻¹ (db) = [b ^ (p - 1) db]`. -/
noncomputable def inverseCartier :
    ExteriorAlgebra S Ω[S⁄R] →+* (isDGAlgebra R S).Cohomology :=
  letI := frobeniusAlgebra p R S
  (inverseCartierAlgHom p R S).toRingHom

private theorem inverseCartier_ι (ω : Ω[S⁄R]) :
    inverseCartier p R S (ExteriorAlgebra.ι S ω) = oneFormClass p R S ω :=
  letI := frobeniusAlgebra p R S
  ExteriorAlgebra.lift_ι_apply _ _ _ _

private theorem inverseCartier_algebraMap_eq_frobeniusClass (a : S) :
    inverseCartier p R S (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) a) = frobeniusClass p R S a :=
  letI := frobeniusAlgebra p R S
  (inverseCartierAlgHom p R S).commutes a

/-- The inverse Cartier operator sends a function `a` to the class of `a ^ p`. -/
@[simp]
theorem inverseCartier_algebraMap (a : S) :
    inverseCartier p R S (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) a) = Ideal.Quotient.mk _
      ⟨_, algebraMap_pow_mem_cycles (R := R) (CharP.cast_eq_zero S p) a⟩ :=
  inverseCartier_algebraMap_eq_frobeniusClass p R S a

/-- The inverse Cartier operator sends `db` to the class of `b ^ (p - 1) db`. -/
@[simp]
theorem inverseCartier_ι_D (b : S) :
    inverseCartier p R S (ExteriorAlgebra.ι S (D R S b)) =
      Ideal.Quotient.mk _ ⟨_, pow_smul_ι_D_mem_cycles (R := R) b (p - 1)⟩ := by
  rw [inverseCartier_ι, oneFormClass_D, powSubOneClass]

/-- **Uniqueness of the inverse Cartier operator**: a ring homomorphism
`⋀_S Ω[S⁄R] → H(⋀_S Ω[S⁄R])` with `a ↦ [a ^ p]` and `db ↦ [b ^ (p - 1) db]` is `C⁻¹`. -/
theorem eq_inverseCartier {f : ExteriorAlgebra S Ω[S⁄R] →+* (isDGAlgebra R S).Cohomology}
    (h_algebraMap : ∀ a : S, f (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) a) = Ideal.Quotient.mk _
      ⟨_, algebraMap_pow_mem_cycles (R := R) (CharP.cast_eq_zero S p) a⟩)
    (h_ι_D : ∀ b : S, f (ExteriorAlgebra.ι S (D R S b)) =
      Ideal.Quotient.mk _ ⟨_, pow_smul_ι_D_mem_cycles (R := R) b (p - 1)⟩) :
    f = inverseCartier p R S :=
  ringHom_ext (fun a ↦ by rw [h_algebraMap, inverseCartier_algebraMap])
    fun b ↦ by rw [h_ι_D, inverseCartier_ι_D]

/-- The inverse Cartier operator is semilinear along the Frobenius of `S`:
`C⁻¹ (a • x) = [a ^ p] * C⁻¹ x`. -/
theorem inverseCartier_smul (a : S) (x : ExteriorAlgebra S Ω[S⁄R]) :
    inverseCartier p R S (a • x) =
      inverseCartier p R S (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) a) *
        inverseCartier p R S x := by
  rw [Algebra.smul_def, map_mul]

/-- The inverse Cartier operator on a product of exact `1`-forms:
`C⁻¹ (db₁ ∧ ⋯ ∧ dbₖ) = [(b₁ ⋯ bₖ) ^ (p - 1) db₁ ∧ ⋯ ∧ dbₖ]`. -/
theorem inverseCartier_prod_ι_D (l : List S) :
    inverseCartier p R S (l.map fun b ↦ ExteriorAlgebra.ι S (D R S b)).prod =
      Ideal.Quotient.mk _ ⟨_, prod_pow_smul_prod_ι_D_mem_cycles (R := R) l (p - 1)⟩ := by
  induction l with
  | nil =>
    conv_lhs => rw [List.map_nil, List.prod_nil, map_one, ← map_one (Ideal.Quotient.mk _)]
    exact congrArg _ (Subtype.ext (by simp))
  | cons b l ih =>
    conv_lhs => rw [List.map_cons, List.prod_cons, map_mul, inverseCartier_ι_D, ih, ← map_mul]
    exact congrArg _ (Subtype.ext (by simp [mul_pow, mul_smul, smul_comm (b ^ (p - 1))]))

/-- The inverse Cartier operator maps `n`-forms to cohomology classes of degree `n`. -/
theorem inverseCartier_mem_cohomologyGrading {n : ℕ} {x : ExteriorAlgebra S Ω[S⁄R]}
    (hx : x ∈ ⋀[S]^n Ω[S⁄R]) :
    inverseCartier p R S x ∈ (isDGAlgebra R S).cohomologyGrading n := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap a =>
    rw [inverseCartier_algebraMap, Nat.cast_zero]
    exact (isDGAlgebra R S).mem_cohomologyGrading.mpr ⟨_,
      ExteriorAlgebra.algebraMap_mem_restrictScalarsIntegerGrading_zero _, rfl⟩
  | add x y i _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mem_mul m hm i x _ hx =>
    obtain ⟨ω, rfl⟩ := hm
    rw [map_mul, inverseCartier_ι, Nat.cast_succ, add_comm]
    exact SetLike.mul_mem_graded (oneFormClass_mem_cohomologyGrading p R S ω) hx

/-- The inverse Cartier operator fixes the logarithmic differential `u⁻¹ du` of a unit `u`. -/
theorem inverseCartier_units_inv_smul_ι_D (u : Sˣ) :
    inverseCartier p R S ((↑u⁻¹ : S) • ExteriorAlgebra.ι S (D R S u)) =
      Ideal.Quotient.mk _
        ⟨_, (IsDGAlgebra.mem_cycles _).mpr (extDeriv_units_inv_smul_ι_D u)⟩ := by
  rw [inverseCartier_smul, inverseCartier_algebraMap, inverseCartier_ι_D, ← map_mul]
  refine congrArg _ (Subtype.ext ?_)
  rw [Subalgebra.coe_mul, ← Algebra.smul_def, smul_smul]
  congr 1
  simp [← mul_pow_sub_one hp.out.ne_zero, mul_assoc, ← mul_pow]

/-- The **logarithmic `n`-forms** `ν(n)`: the `n`-forms `ω` that are closed and whose cohomology
class is fixed by the inverse Cartier operator, `[ω] = C⁻¹ ω`. Equivalently, `ν(n)` is the kernel
of `1 - C⁻¹ : Ωⁿ → Ωⁿ / dΩⁿ⁻¹`. -/
def logarithmicForms (n : ℕ) : AddSubgroup (ExteriorAlgebra S Ω[S⁄R]) where
  carrier := {ω | ω ∈ ⋀[S]^n Ω[S⁄R] ∧ ∃ h : ω ∈ (isDGAlgebra R S).cycles,
    Ideal.Quotient.mk (isDGAlgebra R S).boundaries.asIdeal ⟨ω, h⟩ = inverseCartier p R S ω}
  zero_mem' := ⟨zero_mem _, zero_mem _, by
    rw [map_zero]
    exact quotientMk_eq_zero_of_coe_eq_zero rfl⟩
  add_mem' := by
    rintro ω₁ ω₂ ⟨h₁, hc₁, he₁⟩ ⟨h₂, hc₂, he₂⟩
    refine ⟨add_mem h₁ h₂, add_mem hc₁ hc₂, ?_⟩
    rw [map_add, ← he₁, ← he₂, ← map_add]
    exact congrArg _ (Subtype.ext (Subalgebra.coe_add _ ⟨ω₁, hc₁⟩ ⟨ω₂, hc₂⟩).symm)
  neg_mem' := by
    rintro ω ⟨h, hc, he⟩
    refine ⟨neg_mem h, neg_mem hc, ?_⟩
    rw [map_neg, ← he, ← map_neg]
    exact congrArg _ (Subtype.ext (Subalgebra.coe_neg ⟨ω, hc⟩).symm)

/-- Membership in the logarithmic `n`-forms: an `n`-form that is closed and whose cohomology
class is its image under the inverse Cartier operator. -/
@[simp]
theorem mem_logarithmicForms_iff {n : ℕ} {ω : ExteriorAlgebra S Ω[S⁄R]} :
    ω ∈ logarithmicForms p R S n ↔ ω ∈ ⋀[S]^n Ω[S⁄R] ∧ ∃ h : ω ∈ (isDGAlgebra R S).cycles,
      Ideal.Quotient.mk (isDGAlgebra R S).boundaries.asIdeal ⟨ω, h⟩ = inverseCartier p R S ω :=
  Iff.rfl

variable {R S}

/-- **Logarithmic forms of degree zero**: `ν(0)` consists of the functions `a` with
`a ^ p = a`. -/
theorem mem_logarithmicForms_zero_iff {ω : ExteriorAlgebra S Ω[S⁄R]} :
    ω ∈ logarithmicForms p R S 0 ↔
      ∃ a : S, a ^ p = a ∧ algebraMap S (ExteriorAlgebra S Ω[S⁄R]) a = ω := by
  rw [mem_logarithmicForms_iff]
  constructor
  · rintro ⟨h0, hc, he⟩
    obtain ⟨a, rfl⟩ : ∃ a : S, algebraMap S _ a = ω :=
      ⟨_, (exteriorPower.coe_eq_algebraMap_zeroEquiv ⟨ω, h0⟩).symm⟩
    rw [inverseCartier_algebraMap, IsDGAlgebra.quotientMk_eq_quotientMk_iff, ← map_sub,
      algebraMap_mem_range_extDeriv_iff, sub_eq_zero] at he
    exact ⟨a, he.symm, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨SetLike.algebraMap_mem_graded (fun n : ℕ ↦ ⋀[S]^n Ω[S⁄R]) a,
      ha ▸ algebraMap_pow_mem_cycles (CharP.cast_eq_zero S p) a, ?_⟩
    rw [inverseCartier_algebraMap]
    exact congrArg _ (Subtype.ext (congrArg (algebraMap S _) ha.symm))

/-- The product of a logarithmic `m`-form and a logarithmic `n`-form is a logarithmic
`(m + n)`-form. -/
theorem mul_mem_logarithmicForms {m n : ℕ} {ω₁ ω₂ : ExteriorAlgebra S Ω[S⁄R]}
    (h₁ : ω₁ ∈ logarithmicForms p R S m) (h₂ : ω₂ ∈ logarithmicForms p R S n) :
    ω₁ * ω₂ ∈ logarithmicForms p R S (m + n) := by
  rcases h₁ with ⟨hd₁, hc₁, he₁⟩
  rcases h₂ with ⟨hd₂, hc₂, he₂⟩
  refine ⟨SetLike.mul_mem_graded hd₁ hd₂, mul_mem hc₁ hc₂, ?_⟩
  rw [map_mul, ← he₁, ← he₂, ← map_mul]
  exact congrArg _ (Subtype.ext (Subalgebra.coe_mul _ ⟨ω₁, hc₁⟩ ⟨ω₂, hc₂⟩).symm)

/-- The logarithmic differential `u⁻¹ du` of a unit `u` is a logarithmic `1`-form. -/
theorem units_inv_smul_ι_D_mem_logarithmicForms (u : Sˣ) :
    (↑u⁻¹ : S) • ExteriorAlgebra.ι S (D R S u) ∈ logarithmicForms p R S 1 := by
  refine (mem_logarithmicForms_iff p R S).mpr
    ⟨?_, _, (inverseCartier_units_inv_smul_ι_D p R S u).symm⟩
  exact Submodule.smul_mem _ _ (ExteriorAlgebra.ι_mem_exteriorPower_one _)

section Naturality

variable (p : ℕ) [hp : Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing T] [Algebra R T] [CharP S p] [CharP T p]

/-- **Naturality of the inverse Cartier operator.** For every `R`-algebra homomorphism
`f : S →ₐ[R] T`, the induced cohomology map intertwines the inverse Cartier operators. -/
theorem cohomologyMap_comp_inverseCartier (f : S →ₐ[R] T) :
    ((map f).cohomologyMap : _ →+* _).comp (inverseCartier p R S) =
      (inverseCartier p R T).comp (map f : _ →+* _) := by
  refine ringHom_ext (fun a ↦ ?_) (fun b ↦ ?_)
  · simp only [RingHom.comp_apply, RingHom.coe_coe, inverseCartier_algebraMap,
      DGAlgHom.cohomologyMap_mk, map_algebraMap]
    refine congrArg _ (Subtype.ext ?_)
    rw [DGAlgHom.cyclesMap_apply_coe, map_algebraMap, map_pow]
  · simp only [RingHom.comp_apply, RingHom.coe_coe, inverseCartier_ι_D,
      DGAlgHom.cohomologyMap_mk, map_ι, KaehlerDifferential.mapSemilinear_D]
    refine congrArg _ (Subtype.ext ?_)
    rw [DGAlgHom.cyclesMap_apply_coe, map_smul, map_pow, map_ι,
      KaehlerDifferential.mapSemilinear_D]

/-- Pointwise naturality of the inverse Cartier operator. -/
@[simp]
theorem cohomologyMap_inverseCartier (f : S →ₐ[R] T) (ω : ExteriorAlgebra S Ω[S⁄R]) :
    (map f).cohomologyMap (inverseCartier p R S ω) = inverseCartier p R T (map f ω) := by
  simpa only [RingHom.comp_apply, RingHom.coe_coe] using
    RingHom.congr_fun (cohomologyMap_comp_inverseCartier p f) ω

/-- `KaehlerDeRham.map f` carries logarithmic `n`-forms of `S` into logarithmic `n`-forms of `T`. -/
theorem map_mem_logarithmicForms (f : S →ₐ[R] T) {n : ℕ} {ω : ExteriorAlgebra S Ω[S⁄R]}
    (hω : ω ∈ logarithmicForms p R S n) :
    map f ω ∈ logarithmicForms p R T n := by
  rw [mem_logarithmicForms_iff] at hω ⊢
  obtain ⟨hdeg, hcyc, hfix⟩ := hω
  have hcyc' : map f ω ∈ (isDGAlgebra R T).cycles := by
    rw [← DGAlgHom.cyclesMap_apply_coe (map f) ⟨ω, hcyc⟩]
    exact ((map f).cyclesMap ⟨ω, hcyc⟩).property
  refine ⟨ExteriorAlgebra.mem_restrictScalarsIntegerGrading_natCast.mp (GradedFunLike.map_mem
    (map f) (ExteriorAlgebra.mem_restrictScalarsIntegerGrading_natCast.mpr hdeg)),
    hcyc', ?_⟩
  rw [← cohomologyMap_inverseCartier, ← hfix, DGAlgHom.cohomologyMap_mk]
  exact congrArg _ (Subtype.ext ((map f).cyclesMap_apply_coe ⟨ω, hcyc⟩).symm)

end Naturality

end TauCeti.KaehlerDeRham
