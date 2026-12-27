/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.HabiroRing
public import TauCeti.RingTheory.LambdaRing.Arithmetic.Perfection
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.Algebra.Algebra.Hom
import TauCeti.RingTheory.AdicCompletion.Extended
import TauCeti.RingTheory.LambdaRing.Arithmetic.FrobeniusLift
import TauCeti.RingTheory.Smooth.Epi

/-!
# The scalar embedding into an arithmetic Habiro ring

Let `R` be a formally étale `ℤ`-algebra. The constant families do not embed `R` into its arithmetic
Habiro ring `H_R` in general: the constant family of `a` satisfies the gluing equation at `p` only
if the Frobenius `φ_p` of the `p`-adic completion fixes `a`. If the `φ_p` come from commuting
automorphisms of `R`, the constants can be corrected. Precisely, suppose that `R` has a
`Λ`-structure which is perfect: its Adams operations `ψ_m` are bijective. Then

`a ↦ (ψ_m⁻¹ a)_m`

is an injective ring homomorphism `R →+* H_R`. The inverse is forced by the direction of the gluing
equation, which for a family of constants `(c_m)` reads `c_m = φ_p (c_{pm})`.

Now let `R` be a finite algebra over a ring `A` which is epi and formally étale over `ℤ`, for
instance `A = ℤ[1/Δ]`. We show that the scalar embedding and extension of coefficients induce an
isomorphism of `R`-algebras `R ⊗[ℤ] H_A ≃ H_R`.

For the proof, choose a basis `(b_i)` of `R` over `A`. As `ψ_m` is `A`-linear, `(ψ_m⁻¹ b_i)_i` is a
basis for each `m`. So every family `f` over `R` is uniquely of the form
`f_m = ∑ i, ψ_m⁻¹ b_i * g_{i,m}` with families `g_i` over `A`. The difference of the two sides
of the gluing equation for `f` at the edge `m → pm` is the combination of those for the `g_i` with
coefficients `ψ_m⁻¹ b_i`. These stay linearly independent over the `p`-adic completion, so `f` is
glued exactly when all `g_i` are.

## Main definitions

* `TauCeti.arithmeticHabiroRing.scalarMap h`: the scalar embedding `R →+* H_R`, for a perfect
  `Λ`-structure on `R`.
* `TauCeti.arithmeticHabiroRing.scalarAlgebra h`: the resulting `R`-algebra structure on `H_R`.
* `TauCeti.arithmeticHabiroRing.baseChangeEquiv h A`: the isomorphism `R ⊗[ℤ] H_A ≃ₐ[R] H_R`.

## Main results

* `TauCeti.arithmeticHabiroRing.scalarMap_injective`: the scalar embedding is injective.
* `TauCeti.arithmeticHabiroRing.taylor_scalarMap`,
  `TauCeti.arithmeticHabiroRing.coord_scalarMap_mul`: its components, and its effect on coordinates.
* `TauCeti.arithmeticHabiroRing.bijective_sum_scalarMap_mul_map`: a basis of `R` over `A` gives a
  basis of `H_R` over `H_A`.
* `TauCeti.arithmeticHabiroRing.taylor_baseChangeEquiv_tmul`: the components of the base-change
  isomorphism.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2 (2025), §1.4, footnote 1, p. 6, and (13), p. 7.
-/

public section

open Ideal Polynomial TensorProduct
open scoped Nat

namespace TauCeti

open DeltaRing

variable {R : Type*} [CommRing R] [Algebra.FormallyEtale ℤ R]

/-- The Adams operation `ψ_p` of a `Λ`-structure on `R` is a model on `R` of the Frobenius of the
`p`-adic completion of `R`. -/
theorem ArithmeticLambdaStructure.completedEtaleFrobenius_algebraMap
    (Λ : ArithmeticLambdaStructure R) {p : ℕ+} [hp : Fact (p : ℕ).Prime] (a : R) :
    isFrobeniusLift_id_int.completedEtaleFrobenius (p := p) R (algebraMap R _ a) =
      algebraMap R _ (Λ.adams p a) :=
  isFrobeniusLift_id_int.completedEtaleFrobenius_algebraMap_of_isFrobeniusLift
    (Λ.isFrobeniusLift_adams hp.out) (Subsingleton.elim _ _) a

namespace arithmeticHabiroRing

variable {Λ : ArithmeticLambdaStructure R} (h : Λ.IsPerfect)

/-- The **scalar embedding** `R →+* H_R` attached to a perfect `Λ`-structure on `R` with Adams
operations `ψ_m`: the component of order `m` of the image of `a` is the constant `ψ_m⁻¹ a`. -/
noncomputable def scalarMap : R →+* arithmeticHabiroRing R :=
  ((TaylorProduct.constants R).comp
    (RingHom.pi fun m ↦ (h.adamsEquiv m).symm.toRingHom)).codRestrict _ fun a ↦
    constants_mem_arithmeticHabiroRing_iff.mpr fun p hp m n hmn ↦ by
      lift p to ℕ+ using hp.out.pos
      obtain rfl : n = m * p := PNat.coe_inj.mp (by rw [hmn, PNat.mul_coe, mul_comm])
      exact (Λ.completedEtaleFrobenius_algebraMap _).trans <| by simp

/-- The image of `a` under the scalar embedding is the family of the constants `ψ_m⁻¹ a`. -/
theorem coe_scalarMap (a : R) :
    (scalarMap h a : TaylorProduct R) = TaylorProduct.constants R fun m ↦ (h.adamsEquiv m).symm a :=
  (rfl)

/-- The component of order `m` of the image of `a` under the scalar embedding is `ψ_m⁻¹ a`. -/
theorem taylor_scalarMap (a : R) (m : ℕ+) :
    taylor m (scalarMap h a) = algebraMap R _ ((h.adamsEquiv m).symm a) := by
  simp [coe_scalarMap]

/-- Multiplication by the image of `a` under the scalar embedding multiplies the coordinates of
order `m` by `ψ_m⁻¹ a`. -/
theorem coord_scalarMap_mul (a : R) (f : arithmeticHabiroRing R) (m : ℕ+) (k j : ℕ) :
    TaylorProduct.coord m k j (scalarMap h a * f : arithmeticHabiroRing R) =
      (h.adamsEquiv m).symm a * TaylorProduct.coord m k j (f : TaylorProduct R) := by
  simp [coe_scalarMap]

/-- The scalar embedding is injective: its component of order `1` is the inclusion of constants. -/
theorem scalarMap_injective : Function.Injective (scalarMap h) := fun a b hab ↦ by
  simpa [coe_scalarMap] using congr(TaylorProduct.coord 1 0 0 ($hab : TaylorProduct R))

section BaseChange

variable {A : Type*} [CommRing A] [Algebra A R] [Algebra.IsEpi ℤ A] [Algebra.FormallyEtale ℤ A]

omit [Algebra.FormallyEtale ℤ R] [Algebra.FormallyEtale ℤ A] in
private theorem adamsEquiv_symm_algebraMap (m : ℕ+) (a : A) :
    (h.adamsEquiv m).symm (algebraMap A R a) = algebraMap A R a :=
  RingHom.congr_fun (Algebra.IsEpi.ringHom_ext (R := ℤ) (Subsingleton.elim _ _) :
    ((h.adamsEquiv m).symm.toRingHom).comp (algebraMap A R) = algebraMap A R) a

omit [Algebra.FormallyEtale ℤ A] in
/-- On the image of a ring `A` that is epi over `ℤ`, the scalar embedding is given by the constant
families. -/
theorem coe_scalarMap_algebraMap (a : A) :
    (scalarMap h (algebraMap A R a) : TaylorProduct R) = algebraMap R _ (algebraMap A R a) := by
  simp only [coe_scalarMap, adamsEquiv_symm_algebraMap]
  exact TaylorProduct.constants_const _

/-- The difference of the two sides of the gluing equation of a family at `m → n = p * m`. -/
private noncomputable def defect (R : Type*) [CommRing R] [Algebra.FormallyEtale ℤ R]
    (p : ℕ) [Fact p.Prime] {m n : ℕ+} (hmn : (n : ℕ) = p * m) :
    TaylorProduct R →+ PowerSeries (AdjoinRoot (cyclotomic (n : ℕ)
      (AdicCompletion (span {(p : R)}) R))) :=
  AddMonoidHom.mk' (fun f ↦
    cyclotomicReexpand (AdicCompletion (span {(p : R)}) R) p hmn
        (TaylorProduct.map (algebraMap R _) f m) -
      TaylorProduct.map (isFrobeniusLift_id_int.completedEtaleFrobenius R)
        (TaylorProduct.map (algebraMap R (AdicCompletion (span {(p : R)}) R)) f) n) fun f g ↦ by
    simp only [map_add, Pi.add_apply, add_sub_add_comm]

private theorem defect_apply (p : ℕ) [Fact p.Prime] {m n : ℕ+} (hmn : (n : ℕ) = p * m)
    (f : TaylorProduct R) : defect R p hmn f =
      cyclotomicReexpand (AdicCompletion (span {(p : R)}) R) p hmn
          (TaylorProduct.map (algebraMap R _) f m) -
        TaylorProduct.map (isFrobeniusLift_id_int.completedEtaleFrobenius R)
          (TaylorProduct.map (algebraMap R (AdicCompletion (span {(p : R)}) R)) f) n :=
  (rfl)

private theorem mem_iff_defect {f : TaylorProduct R} : f ∈ arithmeticHabiroRing R ↔
    ∀ (p : ℕ) [Fact p.Prime] ⦃m n : ℕ+⦄ (hmn : (n : ℕ) = p * m), defect R p hmn f = 0 := by
  simp only [mem_arithmeticHabiroRing_iff, defect_apply, sub_eq_zero]

variable (A R) in
/-- The homomorphism `Â_p → R̂_p` of `p`-adic completions. -/
private noncomputable abbrev completionMap (p : ℕ) :
    AdicCompletion (span {(p : A)}) A →+* AdicCompletion (span {(p : R)}) R :=
  AdicCompletion.mapₐ (algebraMap A R).toIntAlgHom (span_natCast_le_comap (n := p))

omit [Algebra.IsEpi ℤ A] in
/-- The defect of the product of `scalarMap h a` with a family over `A` is `ψ_m⁻¹ a` times the image
of the defect of the family over `A`. -/
private theorem defect_scalarMap_mul (p : ℕ) [Fact p.Prime] {m n : ℕ+} (hmn : (n : ℕ) = p * m)
    (a : R) (x : TaylorProduct A) :
    defect R p hmn (scalarMap h a * TaylorProduct.map (algebraMap A R) x) =
      algebraMap _ _ (algebraMap R (AdicCompletion (span {(p : R)}) R) ((h.adamsEquiv m).symm a)) *
        PowerSeries.map (AdjoinRoot.map (completionMap R A p) _ _ (map_cyclotomic n _).symm.dvd)
          (defect A p hmn x) := by
  have hc := AdicCompletion.mapₐ_comp_algebraMap (algebraMap A R).toIntAlgHom
    (span_natCast_le_comap (n := p))
  have hF := isFrobeniusLift_id_int.completedEtaleFrobenius_comp_mapₐ (p := p)
    (algebraMap A R).toIntAlgHom span_natCast_le_comap
  have hφ := (mem_arithmeticHabiroRing_iff.mp (scalarMap h a).property) p hmn
  have hm : TaylorProduct.map (algebraMap R (AdicCompletion (span {(p : R)}) R))
      (TaylorProduct.map (algebraMap A R) x) =
        TaylorProduct.map (completionMap R A p) (TaylorProduct.map (algebraMap A _) x) := by
    rw [TaylorProduct.map_map, TaylorProduct.map_map, hc, RingHom.toIntAlgHom_toRingHom]
  rw [defect_apply, map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, map_mul, ← hφ, ← mul_sub, hm,
    TaylorProduct.map_map _ (completionMap R A p), hF, ← TaylorProduct.map_map, defect_apply,
    map_sub, map_cyclotomicReexpand, ← TaylorProduct.map_apply, ← TaylorProduct.map_apply,
    coe_scalarMap, TaylorProduct.map_constants, TaylorProduct.constants_apply, AlgHom.commutes,
    Function.comp_apply]

/-- The basis `ψ_m⁻¹ (b i)` of `R` over `A` obtained from a basis `b`. -/
private noncomputable def twistedBasis {ι : Type*} (b : Module.Basis ι A R) (m : ℕ+) :
    Module.Basis ι A R :=
  b.map { (h.adamsEquiv m).symm with
    map_smul' := fun a x ↦ by
      simp [Algebra.smul_def, adamsEquiv_symm_algebraMap h m a] }

omit [Algebra.FormallyEtale ℤ R] [Algebra.FormallyEtale ℤ A] in
private theorem twistedBasis_apply {ι : Type*} (b : Module.Basis ι A R) (m : ℕ+) (i : ι) :
    twistedBasis h b m i = (h.adamsEquiv m).symm (b i) :=
  (rfl)

omit [Algebra.FormallyEtale ℤ A] in
private theorem coord_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι A R)
    (x : ι → TaylorProduct A) (m : ℕ+) (k j : ℕ) :
    TaylorProduct.coord m k j
        (∑ i, scalarMap h (b i) * TaylorProduct.map (algebraMap A R) (x i) : TaylorProduct R) =
      ∑ i, TaylorProduct.coord m k j (x i) • twistedBasis h b m i := by
  simp [coe_scalarMap, twistedBasis_apply, Algebra.smul_def, mul_comm]

/-- If `∑ i, scalarMap h (b i) * x i` is glued over `R`, each family `x i` is glued over `A`. -/
private theorem mem_of_sum_mem {ι : Type*} [Fintype ι] (b : Module.Basis ι A R)
    {x : ι → TaylorProduct A}
    (hx : ∑ i, (scalarMap h (b i) : TaylorProduct R) * TaylorProduct.map (algebraMap A R) (x i) ∈
      arithmeticHabiroRing R) (i : ι) : x i ∈ arithmeticHabiroRing A := by
  revert i
  suffices ∀ (p : ℕ) [Fact p.Prime] ⦃m n : ℕ+⦄ (hmn : (n : ℕ) = p * m) (k j : ℕ),
      (fun i ↦ TaylorProduct.coord n k j (Pi.single n (defect A p hmn (x i)))) = 0 by
    refine fun i ↦ mem_iff_defect.mpr fun p _ m n hmn ↦ PowerSeries.ext fun k ↦ ?_
    simpa using TaylorProduct.coeff_eq_zero_iff_coord_eq_zero.mpr
      fun j _ ↦ congr_fun (this p hmn k j) i
  intro p _ m n hmn k j
  have h0 := mem_iff_defect.mp hx p hmn
  simp only [map_sum, defect_scalarMap_mul] at h0
  refine AdicCompletion.eq_zero_of_sum_algebraMap_basis_mul_mapₐ_eq_zero (twistedBasis h b m)
    (span_natCast_le_comap (n := p)) (by simp [Ideal.map_span]) ?_
  let y : TaylorProduct (AdicCompletion (span {(p : R)}) R) :=
    ∑ i, algebraMap _ _ (algebraMap R (AdicCompletion (span {(p : R)}) R) (twistedBasis h b m i)) *
      TaylorProduct.map (completionMap R A p) (Pi.single n (defect A p hmn (x i)))
  have hy : y n = 0 := by
    simpa [y, twistedBasis_apply] using h0
  trans TaylorProduct.coord n k j y
  · simp only [y, map_sum, ← Algebra.smul_def, map_smul, TaylorProduct.coord_map, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg _ <| AdicCompletion.mapₐ_congr
      (f₁ := Algebra.ofId A R) (f₂ := (algebraMap A R).toIntAlgHom) (fun _ ↦ rfl) _
  · simp [TaylorProduct.coord_apply, hy]

/-- **Bases.** Let `b` be a basis of `R` over `A`. Every element of `H_R` is a unique linear
combination of the elements `scalarMap h (b i)` with coefficients in `H_A`. -/
theorem bijective_sum_scalarMap_mul_map {ι : Type*} [Fintype ι] (b : Module.Basis ι A R) :
    Function.Bijective fun g : ι → arithmeticHabiroRing A ↦
      ∑ i, scalarMap h (b i) * map (algebraMap A R) (g i) := by
  constructor
  · intro g g' hg
    have hg' := congr(($hg : TaylorProduct R))
    push_cast [coe_map] at hg'
    refine funext fun i ↦ Subtype.ext <| TaylorProduct.ext_coord fun m k j _ ↦ ?_
    have := congr((twistedBasis h b m).repr (TaylorProduct.coord m k j $hg') i)
    rwa [coord_sum, coord_sum, Module.Basis.repr_sum_self, Module.Basis.repr_sum_self] at this
  · intro f
    choose x hx using fun i ↦ TaylorProduct.exists_coord_eq fun m k j ↦
      (twistedBasis h b m).repr (TaylorProduct.coord m k j (f : TaylorProduct R)) i
    have hf : ∑ i, (scalarMap h (b i) : TaylorProduct R) *
        TaylorProduct.map (algebraMap A R) (x i) = f := TaylorProduct.ext_coord fun m k j hj ↦ by
      rw [coord_sum]
      simp only [hx _ m k j hj, Module.Basis.sum_repr]
    refine ⟨fun i ↦ ⟨x i, mem_of_sum_mem h b (hf ▸ f.property) i⟩, Subtype.ext ?_⟩
    simpa using hf

variable (A) in
/-- The ring homomorphism `R ⊗[ℤ] H_A →+* H_R` that sends `a ⊗ₜ f` to the product of the image of
`a` under the scalar embedding and the image of `f` under extension of coefficients. -/
noncomputable def baseChange : R ⊗[ℤ] arithmeticHabiroRing A →+* arithmeticHabiroRing R :=
  (Algebra.TensorProduct.lift (scalarMap h).toIntAlgHom (map (algebraMap A R)).toIntAlgHom
    fun _ _ ↦ .all _ _).toRingHom

omit [Algebra.IsEpi ℤ A] in
@[simp]
theorem baseChange_tmul (a : R) (f : arithmeticHabiroRing A) :
    baseChange h A (a ⊗ₜ f) = scalarMap h a * map (algebraMap A R) f := by
  simp [baseChange]

omit [Algebra.FormallyEtale ℤ R] in
variable (R A) in
/-- Every element of `R ⊗[ℤ] H_A` is a combination `∑ i, b i ⊗ₜ g i`, for a basis `b` of `R` over
`A`. -/
private theorem exists_eq_sum_tmul {ι : Type*} [Fintype ι] (b : Module.Basis ι A R)
    (t : R ⊗[ℤ] arithmeticHabiroRing A) :
    ∃ g : ι → arithmeticHabiroRing A, t = ∑ i, b i ⊗ₜ g i := by
  -- The constant families make `H_A` an `A`-module, and scalars from `A` cross the tensor product.
  let _ : Algebra A (arithmeticHabiroRing A) :=
    ((algebraMap A (TaylorProduct A)).codRestrict _
      (algebraMap_algebraMap_mem_arithmeticHabiroRing (A := A) (R := A))).toAlgebra
  have := Algebra.IsEpi.compatibleSMul ℤ A R (arithmeticHabiroRing A)
  induction t with
  | add t t' ht ht' =>
    obtain ⟨g, rfl⟩ := ht
    obtain ⟨g', rfl⟩ := ht'
    exact ⟨g + g', by simp [tmul_add, Finset.sum_add_distrib]⟩
  | tmul a f =>
    refine ⟨fun i ↦ b.repr a i • f, ?_⟩
    simp only [← smul_tmul, ← sum_tmul, b.sum_repr]

variable (R A) in
/-- `A` is zero or a principal ideal domain, and `R` is étale over `A`, hence flat. -/
private theorem free_of_finite [Module.Finite A R] : Module.Free A R := by
  have := Algebra.IsEpi.isTorsionFree_of_formallySmooth ℤ A
  rcases subsingleton_or_nontrivial A with _ | _
  · have := Module.subsingleton A R
    infer_instance
  have := Algebra.IsEpi.isDomain ℤ A
  have := Algebra.IsEpi.isPrincipalIdealRing ℤ A
  have : Algebra.FormallyEtale A R := .of_restrictScalars (R := ℤ)
  have : Algebra.FinitePresentation A R := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale A R := {}
  have : Module.IsTorsionFree A R := inferInstance
  exact Module.free_of_finite_type_torsion_free'

variable (A) in
/-- **Base change.** If `R` is a finite `A`-algebra, the homomorphism `R ⊗[ℤ] H_A →+* H_R` is
bijective. -/
theorem baseChange_bijective [Module.Finite A R] : Function.Bijective (baseChange h A) := by
  have := free_of_finite R A
  have key := bijective_sum_scalarMap_mul_map h (Module.Free.chooseBasis A R)
  refine ⟨fun t t' htt' ↦ ?_, fun f ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := exists_eq_sum_tmul R A (Module.Free.chooseBasis A R) t
    obtain ⟨g', rfl⟩ := exists_eq_sum_tmul R A (Module.Free.chooseBasis A R) t'
    have : g = g' := key.injective (by simpa using htt')
    rw [this]
  · obtain ⟨g, rfl⟩ := key.surjective f
    exact ⟨∑ i, Module.Free.chooseBasis A R i ⊗ₜ g i, by simp⟩

/-- The `R`-algebra structure on `H_R` given by the scalar embedding of a perfect `Λ`-structure on
`R`. It is not an instance, as it depends on the `Λ`-structure; the constant families do not define
an `R`-algebra structure on `H_R` in general. -/
@[implicit_reducible]
noncomputable def scalarAlgebra : Algebra R (arithmeticHabiroRing R) :=
  (scalarMap h).toAlgebra

theorem algebraMap_scalarAlgebra (a : R) :
    letI := scalarAlgebra h
    algebraMap R (arithmeticHabiroRing R) a = scalarMap h a :=
  (rfl)

variable (A) in
/-- **Base change of the arithmetic Habiro ring.** Let `R` carry a perfect `Λ`-structure, and let
`R` be a finite algebra over a ring `A` which is epi and formally étale over `ℤ`, such as a
localization of `ℤ`. Then `R ⊗[ℤ] H_A ≃ H_R` as algebras over `R`, which acts on `H_R` through the
scalar embedding. -/
noncomputable def baseChangeEquiv [Module.Finite A R] :
    letI := scalarAlgebra h
    R ⊗[ℤ] arithmeticHabiroRing A ≃ₐ[R] arithmeticHabiroRing R :=
  letI := scalarAlgebra h
  .ofCommutes (.ofBijective _ (baseChange_bijective h A)) fun a ↦
    (baseChange_tmul h a 1).trans (by rw [map_one, mul_one]; rfl)

@[simp]
theorem baseChangeEquiv_tmul [Module.Finite A R] (a : R) (f : arithmeticHabiroRing A) :
    letI := scalarAlgebra h
    baseChangeEquiv h A (a ⊗ₜ f) = scalarMap h a * map (algebraMap A R) f :=
  baseChange_tmul h a f

/-- The component of order `m` of the image of `a ⊗ₜ f` under the base-change isomorphism. -/
theorem taylor_baseChangeEquiv_tmul [Module.Finite A R] (a : R) (f : arithmeticHabiroRing A)
    (m : ℕ+) :
    letI := scalarAlgebra h
    taylor m (baseChangeEquiv h A (a ⊗ₜ f)) =
      algebraMap R _ ((h.adamsEquiv m).symm a) *
        PowerSeries.map (AdjoinRoot.map (algebraMap A R) _ _ (map_cyclotomic m _).symm.dvd)
          (taylor m f) := by
  rw [baseChangeEquiv_tmul, map_mul, taylor_scalarMap, taylor_apply, coe_map,
    TaylorProduct.map_apply, taylor_apply]

end BaseChange

end arithmeticHabiroRing

end TauCeti

