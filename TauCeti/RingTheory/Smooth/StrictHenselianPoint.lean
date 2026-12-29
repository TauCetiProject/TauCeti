/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.RingTheory.Henselian.Strict
import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Henselian.SmoothSection
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.Smooth.SeparablePoint
import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# Strictly henselian points of smooth algebras

Let `A` be a smooth algebra over a local ring `R`, and `S` a strictly henselian local ring with a
local homomorphism `R → S`. The points `A → S` over `R` are dense in the special fiber: an element
of `A` lies in `𝔪_R A` as soon as all its values at these points lie in `𝔪_S`. Indeed every point
of the special fiber with values in the residue field of `S` lifts to `S`, because `S` is henselian
and `A` is smooth, and these points detect the nonzero elements of the special fiber, because the
residue field of `S` is separably closed.

Now let `R = O` be a discrete valuation ring with fraction field `K`, and let `S = B` be a subring
of a `K`-algebra `L`. Dividing by a uniformizer repeatedly shows that the integral functions on
the generic fiber are determined by the points: an element `f` of `K ⊗[O] A` comes from `A` exactly
when it takes values in `B` at all points `K ⊗[O] A → L` that come from points `A → B`. Hence a map
`K ⊗[O] A' → K ⊗[O] A` of generic fibers is the scalar extension of a map `A' → A`, which is then
unique, exactly when it carries the points of `A` with values in `B` to points of `A'` with values
in `B`. This is the Bruhat–Tits extension principle for smooth affine schemes. It applies with
`B = O` when `O` is itself strictly henselian, and in general with `B` a strict henselization of
`O`.

## Main results

* `TauCeti.IsStrictlyHenselianLocalRing.mem_map_maximalIdeal_iff_forall_algHom`: an element of a
  smooth `R`-algebra lies in the extension of `𝔪_R` exactly when its values at all `S`-points lie
  in `𝔪_S`.
* `TauCeti.IsStrictlyHenselianLocalRing.algebraMap_dvd_iff_forall_algHom`: over a discrete
  valuation ring, divisibility by a nonzero scalar is tested at `S`-points.
* `TauCeti.IsStrictlyHenselianLocalRing.eq_zero_iff_forall_lTensor_algHom` and
  `TauCeti.IsStrictlyHenselianLocalRing.mem_range_rTensor_subtype_iff_forall_algHom`: the analogous
  statements for `A` with coefficients in a torsion module, and for membership in `N ⊗[O] A` of an
  element of `M ⊗[O] A`, where `M / N` is torsion.
* `TauCeti.IsStrictlyHenselianLocalRing.bijective_of_baseChange_bijective_of_forall_exists_comp_eq`:
  a map from `A` to a torsion-free algebra that is bijective on generic fibers is bijective if all
  `S`-points of `A` factor through it.
* `TauCeti.IsStrictlyHenselianLocalRing.mem_range_includeRight_iff_forall_algHom`: the elements of
  the generic fiber that come from `A` are those with integral values at integral points.
* `TauCeti.IsStrictlyHenselianLocalRing.existsUnique_map_eq_iff_forall_algHom`: a map of generic
  fibers extends, uniquely, exactly when it preserves integral points.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local II*, Publ. Math. IHÉS 60 (1984),
  1.7.1–1.7.6, pp. 37–39.
-/

public section

open IsLocalRing TensorProduct

namespace TauCeti.IsStrictlyHenselianLocalRing

section Local

variable {R A : Type*} (S : Type*) [CommRing R] [IsLocalRing R] [CommRing S]
  [IsStrictlyHenselianLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] [CommRing A]
  [Algebra R A] [Algebra.Smooth R A]

/-- **Strictly henselian points are dense in the special fiber.** Let `A` be a smooth algebra over
a local ring `R` and `R → S` a local homomorphism to a strictly henselian local ring. An element of
`A` lies in `𝔪_R A` exactly when its value at every point `A → S` over `R` lies in `𝔪_S`. -/
theorem mem_map_maximalIdeal_iff_forall_algHom {a : A} :
    a ∈ (maximalIdeal R).map (algebraMap R A) ↔ ∀ x : A →ₐ[R] S, x a ∈ maximalIdeal S := by
  refine ⟨fun ha x ↦ ?_, fun h ↦ ?_⟩
  · have hle : (maximalIdeal R).map (algebraMap R A) ≤ (maximalIdeal S).comap x := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      simpa using map_nonunit (algebraMap R S) r hr
    exact hle ha
  · have := isSepClosed_residueField (S := S)
    -- If `a ∉ 𝔪_R A`, some `κ(S)`-point of the special fiber does not vanish at `a`; lift it.
    by_contra ha
    have hne : (1 : ResidueField R) ⊗ₜ[R] a ≠ 0 := fun h0 ↦ ha <| by
      rw [← ker_residue, ← ResidueField.algebraMap_eq,
        ← Algebra.TensorProduct.ker_includeRight_of_surjective residue_surjective]
      simpa [RingHom.mem_ker] using h0
    obtain ⟨y, hy⟩ := Algebra.Smooth.exists_algHom_apply_ne_zero
      (k := ResidueField R) (ResidueField S) hne
    obtain ⟨x, hx⟩ := HenselianLocalRing.comp_surjective_of_smooth_of_algebra (S := S)
      ((y.restrictScalars R).comp Algebra.TensorProduct.includeRight)
    refine hy ?_
    have hxa := AlgHom.congr_fun hx a
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', ResidueField.algebraMap_eq,
      AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply] at hxa
    rw [← hxa, residue_eq_zero_iff]
    exact h x

end Local

section DiscreteValuationRing

variable {O A : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CommRing A] [Algebra O A] [Algebra.Smooth O A]

private theorem uniformizer_dvd_of_forall_algHom (S : Type*) [CommRing S]
    [IsStrictlyHenselianLocalRing S] [Algebra O S] [IsLocalHom (algebraMap O S)]
    {ϖ : O} (hϖ : Irreducible ϖ) {a : A}
    (h : ∀ x : A →ₐ[O] S, algebraMap O S ϖ ∣ x a) : algebraMap O A ϖ ∣ a := by
  have ha : a ∈ (maximalIdeal O).map (algebraMap O A) := by
    refine (mem_map_maximalIdeal_iff_forall_algHom S).mpr fun x ↦ ?_
    have hS : algebraMap O S ϖ ∈ maximalIdeal S :=
      map_nonunit (algebraMap O S) ϖ ((mem_maximalIdeal ϖ).mpr hϖ.not_isUnit)
    exact Ideal.mem_of_dvd _ (h x) hS
  rwa [hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at ha

/-- **Divisibility on a smooth algebra is tested at strictly henselian points.** Let `A` be a smooth
algebra over a discrete valuation ring `O`, and `S` a torsion-free strictly henselian local
`O`-algebra with `O → S` local. A nonzero `r : O` divides `a : A` exactly when it divides the value
of `a` at every point `A → S` over `O`. -/
theorem algebraMap_dvd_iff_forall_algHom (S : Type*) [CommRing S] [IsStrictlyHenselianLocalRing S]
    [Algebra O S] [IsLocalHom (algebraMap O S)] [Module.IsTorsionFree O S] {r : O} (hr : r ≠ 0)
    {a : A} : algebraMap O A r ∣ a ↔ ∀ x : A →ₐ[O] S, algebraMap O S r ∣ x a := by
  refine ⟨fun h x ↦ by simpa using map_dvd x h, fun h ↦ ?_⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hϖ
  simp only [map_mul, map_pow, (u.isUnit.map (algebraMap O S)).mul_left_dvd,
    (u.isUnit.map (algebraMap O A)).mul_left_dvd] at h ⊢
  clear hr
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    -- The values of `a` lie in `𝔪_S`, so `a = ϖ b`; cancel `ϖ` in the values of `a`.
    have ha := uniformizer_dvd_of_forall_algHom S hϖ (fun x ↦
      (dvd_pow_self _ n.succ_ne_zero).trans (h x))
    obtain ⟨b, rfl⟩ := ha
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih fun x ↦ ?_)
    obtain ⟨s, hs⟩ := h x
    refine ⟨s, ?_⟩
    have hreg : IsSMulRegular S ϖ :=
      (IsRegular.of_ne_zero hϖ.ne_zero).isSMulRegular
    apply hreg
    simpa [Algebra.smul_def, pow_succ', mul_assoc] using hs

/-- The cyclic case of `eq_zero_iff_forall_lTensor_algHom`. -/
private theorem eq_zero_of_forall_lTensor_algHom_quotient (S : Type*) [CommRing S]
    [IsStrictlyHenselianLocalRing S] [Algebra O S] [IsLocalHom (algebraMap O S)]
    [Module.IsTorsionFree O S] {r : O} (hr : r ≠ 0) {z : (O ⧸ Ideal.span {r}) ⊗[O] A}
    (h : ∀ x : A →ₐ[O] S, x.toLinearMap.lTensor _ z = 0) : z = 0 := by
  obtain ⟨a, rfl⟩ := TensorProduct.exists_one_tmul_eq _ z
  obtain ⟨y, rfl⟩ : algebraMap O A r ∣ a :=
    (algebraMap_dvd_iff_forall_algHom S hr).mpr fun x ↦ by
      obtain ⟨y, hy⟩ := (TensorProduct.one_tmul_eq_zero_iff_exists_smul_eq r (x a)).mp (h x)
      exact ⟨y, by rw [← hy, Algebra.smul_def]⟩
  exact (TensorProduct.one_tmul_eq_zero_iff_exists_smul_eq _ _).mpr ⟨y, Algebra.smul_def r y⟩

/-- **Tensors with a torsion module are tested at strictly henselian points.** Let `A` be a smooth
algebra over a discrete valuation ring `O`, and `S` a torsion-free strictly henselian local
`O`-algebra with `O → S` local. If `Q` is a torsion `O`-module, an element of `Q ⊗[O] A` vanishes
exactly when its image in `Q ⊗[O] S` vanishes for every point `A → S` over `O`. For `Q = O / r` this
is `algebraMap_dvd_iff_forall_algHom`. -/
theorem eq_zero_iff_forall_lTensor_algHom (S : Type*) [CommRing S] [IsStrictlyHenselianLocalRing S]
    [Algebra O S] [IsLocalHom (algebraMap O S)] [Module.IsTorsionFree O S] {Q : Type*}
    [AddCommGroup Q] [Module O Q] (hQ : Module.IsTorsion O Q) {z : Q ⊗[O] A} :
    z = 0 ↔ ∀ x : A →ₐ[O] S, x.toLinearMap.lTensor Q z = 0 := by
  refine ⟨fun h x ↦ by rw [h, map_zero], fun h ↦ ?_⟩
  classical
  -- `z` comes from `T ⊗ A` for a finitely generated submodule `T` of `Q`.
  obtain ⟨T, _, hT⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite {z}
    (Set.finite_singleton z)
  obtain ⟨t, rfl⟩ := hT rfl
  have ht (x : A →ₐ[O] S) : x.toLinearMap.lTensor T t = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := S) T.subtype T.injective_subtype
    rw [map_zero, ← h x, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  -- `T` is a finite sum of cyclic modules `O / pᵢ ^ eᵢ`; test each component of `t`.
  obtain ⟨ι, _, p, hp, e, ⟨φ⟩⟩ := Module.equiv_directSum_of_isTorsion (R := O) (M := T)
    fun {m} ↦ by
      obtain ⟨r, hr⟩ := @hQ m
      exact ⟨r, Subtype.ext hr⟩
  let f (i : ι) : T →ₗ[O] O ⧸ Ideal.span {p i ^ e i} := DirectSum.component O ι _ i ∘ₗ φ.toLinearMap
  have hf (i : ι) (t : T ⊗[O] A) :
      TensorProduct.directSumLeft O O _ A (φ.rTensor A t) i = (f i).rTensor A t := by
    induction t with
    | add s t hs ht => simp only [map_add, DirectSum.add_apply, hs, ht]
    | tmul m a =>
      rw [LinearEquiv.rTensor_tmul, TensorProduct.directSumLeft_tmul, LinearMap.rTensor_tmul]
      rfl
  suffices ht0 : t = 0 by rw [ht0, map_zero]
  apply (TensorProduct.directSumLeft O O _ A).injective.comp (φ.rTensor A).injective
  ext i
  rw [Function.comp_apply, Function.comp_apply, map_zero, map_zero, hf]
  refine eq_zero_of_forall_lTensor_algHom_quotient S (pow_ne_zero _ (hp i).ne_zero) fun x ↦ ?_
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.comp_apply, ht x, map_zero]

/-- **Submodules of a scalar extension are tested at strictly henselian points.** Let `A` be a
smooth algebra over a discrete valuation ring `O`, and `S` a torsion-free strictly henselian local
`O`-algebra with `O → S` local. Let `N` be a submodule of an `O`-module `M` such that `M / N` is
torsion. An element of `M ⊗[O] A` comes from `N ⊗[O] A` exactly when its image in `M ⊗[O] S` comes
from `N ⊗[O] S` for every point `A → S` over `O`. -/
theorem mem_range_rTensor_subtype_iff_forall_algHom (S : Type*) [CommRing S]
    [IsStrictlyHenselianLocalRing S] [Algebra O S] [IsLocalHom (algebraMap O S)]
    [Module.IsTorsionFree O S] {M : Type*} [AddCommGroup M] [Module O M] {N : Submodule O M}
    (hN : Module.IsTorsion O (M ⧸ N)) {z : M ⊗[O] A} :
    z ∈ LinearMap.range (N.subtype.rTensor A) ↔
      ∀ x : A →ₐ[O] S, x.toLinearMap.lTensor M z ∈ LinearMap.range (N.subtype.rTensor S) := by
  simp only [← rTensor_mkQ, LinearMap.mem_ker]
  rw [eq_zero_iff_forall_lTensor_algHom S hN]
  refine forall_congr' fun x ↦ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

section Recovery

variable (S : Type*) [CommRing S] [IsStrictlyHenselianLocalRing S] [Algebra O S]
  [IsLocalHom (algebraMap O S)] {C : Type*} [CommRing C] [Algebra O C]
  [Module.IsTorsionFree O C] {f : A →ₐ[O] C}

/-- **Surjectivity is tested at strictly henselian points.** Let `A` be a smooth algebra over a
discrete valuation ring `O`, and `S` a strictly henselian local `O`-algebra with `O → S` local.
A map `f : A → C` to a torsion-free `O`-algebra is surjective if every element of `C` has a nonzero
`O`-multiple in the range of `f` and every point `A → S` over `O` factors through `f`. -/
theorem surjective_of_forall_exists_comp_eq
    (hC : ∀ c : C, ∃ r : O, r ≠ 0 ∧ r • c ∈ f.range)
    (h : ∀ x : A →ₐ[O] S, ∃ y : C →ₐ[O] S, y.comp f = x) : Function.Surjective f := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  refine TauCeti.surjective_of_injective_quotSMulTop_map (f := f.toLinearMap)
    (IsRegular.of_ne_zero hϖ.ne_zero).isSMulRegular (fun c ↦ ?_)
    (QuotSMulTop.map_injective_iff_comap_smul_top_le.mpr ?_)
  · obtain ⟨r, hr, hrc⟩ := hC c
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hϖ
    rw [mul_smul] at hrc
    exact ⟨n, (Submodule.smul_mem_iff_of_isUnit _ u.isUnit).mp hrc⟩
  · intro a ha
    obtain ⟨c, _, hc⟩ := (Submodule.mem_smul_pointwise_iff_exists (f a) ϖ ⊤).mp ha
    obtain ⟨b, hb⟩ := uniformizer_dvd_of_forall_algHom S hϖ (a := a) fun x ↦ by
      obtain ⟨y, rfl⟩ := h x
      rw [AlgHom.comp_apply, ← hc, map_smul, Algebra.smul_def]
      exact dvd_mul_right _ _
    exact (Submodule.mem_smul_pointwise_iff_exists a ϖ ⊤).mpr
      ⟨b, Submodule.mem_top, by rw [Algebra.smul_def, hb]⟩

/-- **Integral recovery from strictly henselian points.** Let `A` be a smooth algebra over a
discrete valuation ring `O` with fraction field `K`, and `S` a strictly henselian local `O`-algebra
with `O → S` local. A map `f : A → C` to a torsion-free `O`-algebra is bijective if it is bijective
after base change to `K` and every point `A → S` over `O` factors through `f`. -/
theorem bijective_of_baseChange_bijective_of_forall_exists_comp_eq (K : Type*) [CommRing K]
    [Algebra O K] [IsFractionRing O K]
    (hf : Function.Bijective (f.toLinearMap.baseChange K))
    (h : ∀ x : A →ₐ[O] S, ∃ y : C →ₐ[O] S, y.comp f = x) : Function.Bijective f := by
  obtain ⟨hinj, htors⟩ :=
    (LinearMap.baseChange_bijective_iff_injective_and_isTorsion'_coker _ K le_rfl).mp hf
  refine ⟨hinj, surjective_of_forall_exists_comp_eq S (fun c ↦ ?_) h⟩
  obtain ⟨r, hr, hrc⟩ := (Submodule.isTorsion'_quotient_iff _ _).mp htors c
  obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hrc
  exact ⟨r, nonZeroDivisors.ne_zero hr, f.mem_range.mpr ⟨a, ha⟩⟩

end Recovery

variable {K L : Type*} [Field K] [Algebra O K] [IsFractionRing O K] [CommRing L] [Algebra K L]
  [Algebra O L] [IsScalarTower O K L] (B : Subalgebra O L) [IsStrictlyHenselianLocalRing B]
  [IsLocalHom (algebraMap O B)]

/-- **The integral functions on the generic fiber of a smooth algebra.** Let `A` be a smooth algebra
over a discrete valuation ring `O` with fraction field `K`, and `B` a strictly henselian local
`O`-subalgebra of a `K`-algebra `L` with `O → B` local. An element `f` of `K ⊗[O] A` comes from `A`
exactly when `y f ∈ B` for every point `y : K ⊗[O] A → L` that takes values in `B` on `A`
([Bruhat–Tits II], 1.7.1–1.7.3). -/
theorem mem_range_includeRight_iff_forall_algHom {f : K ⊗[O] A} :
    f ∈ (Algebra.TensorProduct.includeRight : A →ₐ[O] K ⊗[O] A).range ↔
      ∀ y : K ⊗[O] A →ₐ[K] L, (∀ a : A, y (1 ⊗ₜ[O] a) ∈ B) → y f ∈ B := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨a, rfl⟩ y hy
    exact hy a
  -- Clear denominators: `r • f = 1 ⊗ a` with `r ≠ 0`.
  obtain ⟨⟨a, r⟩, hra⟩ := IsLocalizedModule.surj (nonZeroDivisors O) (TensorProduct.mk O K A 1) f
  have hr : (r : O) ≠ 0 := nonZeroDivisors.coe_ne_zero r
  have hra' : (r : O) • f = (1 : K) ⊗ₜ[O] a := by
    simpa only [Submonoid.smul_def, TensorProduct.mk_apply] using hra
  have hrK : algebraMap O K r ≠ 0 := by simp
  have : Module.IsTorsionFree O L := .trans_faithfulSMul O K L
  -- The values of `a` at the points `A → B` are divisible by `r`, so `a` is divisible by `r`.
  obtain ⟨b, rfl⟩ := (algebraMap_dvd_iff_forall_algHom B hr (a := a)).mpr fun x ↦ by
    let y : K ⊗[O] A →ₐ[K] L :=
      Algebra.TensorProduct.lift (Algebra.ofId K L) (B.val.comp x) fun _ _ ↦ .all _ _
    have hy (c : A) : y (1 ⊗ₜ[O] c) = x c := by simp [y]
    refine ⟨⟨y f, h y fun c ↦ hy c ▸ (x c).property⟩, Subtype.ext ?_⟩
    rw [← hy a, ← hra', ← AlgHom.restrictScalars_apply O y, map_smul, Algebra.smul_def]
    simp
  refine ⟨b, ?_⟩
  -- Cancel `r` in the `K`-vector space `K ⊗[O] A`.
  have hcancel : algebraMap O K r • ((1 : K) ⊗ₜ[O] b) = algebraMap O K r • f := by
    rw [algebraMap_smul, algebraMap_smul, hra', ← Algebra.smul_def, TensorProduct.tmul_smul]
  exact smul_right_injective _ hrK hcancel

/-- **The Bruhat–Tits extension principle for smooth affine schemes.** Let `A` be a smooth algebra
over a discrete valuation ring `O` with fraction field `K`, `A'` any commutative `O`-algebra, and
`B` a strictly henselian local `O`-subalgebra of a `K`-algebra `L` with `O → B` local. A map
`f : K ⊗[O] A' → K ⊗[O] A` over `K` is the scalar extension of a map `A' → A` over `O` exactly when
composition with `f` carries points of `K ⊗[O] A` that take values in `B` on `A` to points of
`K ⊗[O] A'` that take values in `B` on `A'`; the map `A' → A` is then unique
([Bruhat–Tits II], 1.7.1–1.7.6). -/
theorem existsUnique_map_eq_iff_forall_algHom {A' : Type*} [CommRing A'] [Algebra O A']
    (f : K ⊗[O] A' →ₐ[K] K ⊗[O] A) :
    (∃! F : A' →ₐ[O] A, Algebra.TensorProduct.map (AlgHom.id K K) F = f) ↔
      ∀ y : K ⊗[O] A →ₐ[K] L, (∀ a : A, y (1 ⊗ₜ[O] a) ∈ B) →
        ∀ a' : A', y (f (1 ⊗ₜ[O] a')) ∈ B := by
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[O] K ⊗[O] A) :=
    Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective O K)
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨F, rfl, -⟩ y hy a'
    simpa using hy (F a')
  -- By integrality, `f` maps `A'` into the image of `A`.
  let g : A' →ₐ[O] K ⊗[O] A :=
    (f.restrictScalars O).comp Algebra.TensorProduct.includeRight
  let F : A' →ₐ[O] A := (AlgEquiv.ofInjective _ hinj).symm.toAlgHom.comp <|
    g.codRestrict _ fun a' ↦ (mem_range_includeRight_iff_forall_algHom B).mpr fun y hy ↦ h y hy a'
  have hF (a' : A') : (1 : K) ⊗ₜ[O] F a' = f (1 ⊗ₜ[O] a') := by
    rw [← Algebra.TensorProduct.includeRight_apply, ← AlgEquiv.ofInjective_apply _ hinj]
    simp [F, g]
  refine ⟨F, Algebra.TensorProduct.ext' fun s a' ↦ ?_, fun F' hF' ↦ AlgHom.ext fun a' ↦ hinj ?_⟩
  · rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ← mul_one s, ← smul_eq_mul,
      ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_smul, hF]
  · simpa [hF] using DFunLike.congr_fun hF' (1 ⊗ₜ[O] a')

end DiscreteValuationRing

end TauCeti.IsStrictlyHenselianLocalRing
