/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.DaggerAlgebra.Map
public import TauCeti.RingTheory.Dagger.DaggerAlgebra.TensorProduct

/-!
# Rational localisation of dagger algebras

Let `K` be a complete nontrivially normed ultrametric field, `A` a `K`-dagger algebra and
`g, f₁, …, fₘ ∈ A`. The *rational localisation*

`A⟨f/g⟩† = A⟨X₁, …, Xₘ⟩† ⧸ (g Xᵢ - fᵢ)`

is the quotient of the relative overconvergent polydisc algebra `A⟨X⟩† = A ⊗†_K K⟨X⟩†` (the dagger
tensor product `TauCeti.Dagger.DaggerTensorProduct`) by the relations `g Xᵢ = fᵢ`. The class of
`Xᵢ` is the ratio `fᵢ/g`. It is meant as the ring of overconvergent functions on the rational
domain `R(f/g) = {x ∈ Sp A : |fᵢ(x)| ≤ |g(x)| for all i}`, the overconvergent counterpart of the
affinoid rational fraction algebra `TauCeti.RationalFraction`; this file establishes its universal
property.

The algebraic localisation `A[1/g]` is the wrong object: for `0 < |a| < 1` the function
`1/(X - a)` is overconvergent on the annulus `|X| = 1` but has a pole at `a` in the disc, so it lies
in `W₁⟨X⁻¹⟩†` but not in `W₁[1/X]`.

When `g, f₁, …, fₘ` generate the unit ideal of `A`, the structure map `A → A⟨f/g⟩†` has the
universal property of the rational domain among dagger algebras. A `K`-algebra map `φ : A → C`
into a dagger algebra factors through `A⟨f/g⟩†` if and only if `|φ(fᵢ)(y)| ≤ |φ(g)(y)|` at every
classical point `y` of `C`, that is, if and only if `Sp C → Sp A` lands in `R(f/g)`, and the
factorisation is then unique. No continuity is imposed. The pointwise condition cannot be replaced
by the inequality `|φ fᵢ|sup ≤ |φ g|sup` of supremum seminorms: for `g = X` and `f₁ = 1` in
`A = C = W₁`, the identity satisfies `|1|sup = |X|sup = 1`, but it fails the pointwise condition at
`x = 0` and does not factor through `W₁⟨1/X⟩†`, in which `X` is a unit.

The universal property is proved in the point-free form `TauCeti.Dagger.RationalLocalization.lift`:
for `φ : A → C` and elements `bᵢ ∈ C` with `|bᵢ|sup ≤ 1` and `φ(g) bᵢ = φ(fᵢ)`, weak completeness
of `C` (`TauCeti.Dagger.washnitzerAlgebra.lift`) sends `Xᵢ ↦ bᵢ`, and the universal property of
the dagger tensor product combines this with `φ`. It needs no hypothesis on `g` and `f`.
Uniqueness uses that `g` becomes a unit, which is where the unit-ideal hypothesis enters. The
pointwise form then follows from the description of units and of `|b / c|sup ≤ 1` by absolute
values at classical points (`TauCeti.Dagger.IsDaggerAlgebra.isUnit_iff_forall_pointNorm_ne_zero`,
`TauCeti.Dagger.IsDaggerAlgebra.supSeminorm_mul_inverse_le_one_iff`).

## Main definitions

* `TauCeti.Dagger.RationalLocalization K g f`: the rational localisation `A⟨f/g⟩†`, a `K`-dagger
  algebra and an `A`-algebra, defined as the quotient of `A ⊗†_K K⟨X⟩†` by
  `TauCeti.Dagger.RationalLocalization.relIdeal`.
* `TauCeti.Dagger.RationalLocalization.ratio K g f i`: the ratio `fᵢ/g`, the class of `Xᵢ`.
* `TauCeti.Dagger.RationalLocalization.lift`: the map `A⟨f/g⟩† → C` extending `φ : A → C` and
  sending `fᵢ/g` to `bᵢ`.
* `TauCeti.Dagger.RationalLocalization.algEquivOfIsUnit`: `A⟨f/g⟩† ≃ A` when `g` is already a
  unit and every `fᵢ/g` has supremum seminorm at most one.

## Main results

* `TauCeti.Dagger.RationalLocalization.algebraMap_mul_ratio`: `g · (fᵢ/g) = fᵢ`.
* `TauCeti.Dagger.RationalLocalization.isUnit_algebraMap`: `g` becomes a unit when
  `(g, f₁, …, fₘ) = A`.
* `TauCeti.Dagger.RationalLocalization.supSeminorm_ratio_le_one`: `|fᵢ/g|sup ≤ 1`.
* `TauCeti.Dagger.RationalLocalization.algHom_ext`: maps into a dagger algebra are determined on
  `A`.
* `TauCeti.Dagger.RationalLocalization.existsUnique_algHom`: the point-free universal property.
* `TauCeti.Dagger.RationalLocalization.existsUnique_algHom_iff_forall_pointNorm_le`: the universal
  property in terms of classical points.

## References

* E. Grosse-Klönne, *Rigid analytic spaces with overconvergent structure sheaf*,
  J. reine angew. Math. 519 (2000), §1, 1.18.
* [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §7.2.3 (the
  affinoid rational domains).
-/

public section

namespace TauCeti.Dagger

open washnitzerAlgebra (X)

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

local notation "W " σ:max => washnitzerAlgebra σ K

variable {A : Type*} [CommRing A] [Algebra K A] [IsDaggerAlgebra K A] {m : ℕ}

/-- The inclusion of `A` into the relative polydisc algebra `A⟨X₁, …, Xₘ⟩† = A ⊗†_K K⟨X⟩†`. -/
local notation "inlₘ" => DaggerTensorProduct.inl K K A (W (Fin m))

/-- The inclusion of `K⟨X₁, …, Xₘ⟩†` into `A⟨X₁, …, Xₘ⟩† = A ⊗†_K K⟨X⟩†`. -/
local notation "inrₘ" => DaggerTensorProduct.inr K K A (W (Fin m))

variable (K) in
/-- The **relations of the rational localisation** `A⟨f/g⟩†`: the ideal of the relative polydisc
algebra `A⟨X₁, …, Xₘ⟩† = A ⊗†_K K⟨X⟩†` generated by the elements `g Xᵢ - fᵢ`. -/
noncomputable def RationalLocalization.relIdeal (g : A) (f : Fin m → A) :
    Ideal (DaggerTensorProduct K K A (W (Fin m))) :=
  Ideal.span (Set.range fun i ↦ inlₘ g * inrₘ (X (Fin m) K i) - inlₘ (f i))

variable (K) in
/-- The **rational localisation** `A⟨f/g⟩† = A⟨X₁, …, Xₘ⟩† ⧸ (g Xᵢ - fᵢ)` of a dagger algebra `A`,
the quotient of the dagger tensor product `A ⊗†_K K⟨X⟩†` by the relations `g Xᵢ = fᵢ`. When
`g, f₁, …, fₘ` generate the unit ideal, `A → A⟨f/g⟩†` is universal among maps of dagger algebras
whose classical points land in the rational domain `{x ∈ Sp A : |fᵢ(x)| ≤ |g(x)|}`
(`TauCeti.Dagger.RationalLocalization.existsUnique_algHom_iff_forall_pointNorm_le`). -/
@[expose]
def RationalLocalization (g : A) (f : Fin m → A) : Type _ :=
  DaggerTensorProduct K K A (W (Fin m)) ⧸ RationalLocalization.relIdeal K g f

namespace RationalLocalization

section Instances

variable (g : A) (f : Fin m → A)

noncomputable instance : CommRing (RationalLocalization K g f) :=
  Ideal.Quotient.commRing _

noncomputable instance : Algebra K (RationalLocalization K g f) :=
  Ideal.Quotient.algebra K

/-- The rational localisation of a dagger algebra is a dagger algebra. -/
instance : IsDaggerAlgebra K (RationalLocalization K g f) :=
  IsDaggerAlgebra.quotient (A := DaggerTensorProduct K K A (W (Fin m))) _

/-- The structure map `A → A⟨f/g⟩†`. -/
noncomputable instance : Algebra A (RationalLocalization K g f) :=
  ((Ideal.Quotient.mkₐ K (relIdeal K g f)).comp inlₘ).toRingHom.toAlgebra

instance : IsScalarTower K A (RationalLocalization K g f) :=
  IsScalarTower.of_algebraMap_eq fun c ↦
    (((Ideal.Quotient.mkₐ K (relIdeal K g f)).comp inlₘ).commutes c).symm

end Instances

variable {g : A} {f : Fin m → A}

/-- The quotient map from `A⟨X⟩†` onto the rational localisation. -/
private noncomputable def mkₐ :
    DaggerTensorProduct K K A (W (Fin m)) →ₐ[K] RationalLocalization K g f :=
  Ideal.Quotient.mkₐ K _

private theorem algebraMap_eq (a : A) :
    algebraMap A (RationalLocalization K g f) a = mkₐ (inlₘ a) :=
  (rfl)

variable (K g f) in
/-- The ratio `fᵢ/g` in `A⟨f/g⟩†`: the class of the variable `Xᵢ`. -/
noncomputable def ratio (i : Fin m) : RationalLocalization K g f :=
  mkₐ (inrₘ (X (Fin m) K i))

/-- **`g · (fᵢ/g) = fᵢ`** in the rational localisation. -/
@[simp]
theorem algebraMap_mul_ratio (i : Fin m) :
    algebraMap A (RationalLocalization K g f) g * ratio K g f i = algebraMap A _ (f i) := by
  rw [← sub_eq_zero, algebraMap_eq, algebraMap_eq, ratio, ← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)

/-- **The denominator becomes a unit.** If `g, f₁, …, fₘ` generate the unit ideal of `A`, then `g`
is a unit of `A⟨f/g⟩†`. -/
theorem isUnit_algebraMap (h : Ideal.span (insert g (Set.range f)) = ⊤) :
    IsUnit (algebraMap A (RationalLocalization K g f) g) := by
  -- The images of `g, f₁, …, fₘ` generate the unit ideal, and each `fᵢ` is a multiple of `g`.
  rw [← Ideal.span_singleton_eq_top, eq_top_iff, ← Ideal.map_top (algebraMap A _), ← h,
    Ideal.map_span, Ideal.span_le]
  rintro _ ⟨a, ha, rfl⟩
  rcases ha with rfl | ⟨i, rfl⟩
  · exact Ideal.subset_span rfl
  · rw [← algebraMap_mul_ratio i]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

/-- If `g, f₁, …, fₘ` generate the unit ideal of `A`, then `fᵢ/g` is `fᵢ` times the inverse of
`g` in `A⟨f/g⟩†`. -/
theorem ratio_eq_algebraMap_mul_inverse (h : Ideal.span (insert g (Set.range f)) = ⊤)
    (i : Fin m) :
    ratio K g f i =
      algebraMap A _ (f i) * Ring.inverse (algebraMap A (RationalLocalization K g f) g) := by
  rw [← algebraMap_mul_ratio i, mul_comm, ← mul_assoc,
    Ring.inverse_mul_cancel _ (isUnit_algebraMap h), one_mul]

/-- **Each ratio is bounded by one**: `|fᵢ/g|sup ≤ 1` in `A⟨f/g⟩†`. -/
theorem supSeminorm_ratio_le_one (i : Fin m) : supSeminorm K (ratio K g f i) ≤ 1 :=
  washnitzerAlgebra.supSeminorm_apply_X_le_one (mkₐ.comp inrₘ) i

section Lift

variable {C : Type*} [CommRing C] [Algebra K C] [IsDaggerAlgebra K C]

/-- **The extension of `φ : A → C` to `A⟨f/g⟩†` sending `fᵢ/g` to `bᵢ`**, for a dagger algebra
`C` and elements `b₁, …, bₘ ∈ C` with `|bᵢ|sup ≤ 1` and `φ g * bᵢ = φ fᵢ`. No continuity is
assumed. -/
noncomputable def lift (φ : A →ₐ[K] C) {b : Fin m → C} (hb : ∀ i, supSeminorm K (b i) ≤ 1)
    (hφ : ∀ i, φ g * b i = φ (f i)) : RationalLocalization K g f →ₐ[K] C :=
  Ideal.Quotient.liftₐ _ (DaggerTensorProduct.lift φ (washnitzerAlgebra.lift b hb) fun c ↦ by simp)
    fun _ hx ↦ RingHom.mem_ker.mp <| (Ideal.span_le (I := RingHom.ker _)).mpr
      (by rintro _ ⟨i, rfl⟩; simp [hφ]) hx

variable (φ : A →ₐ[K] C) {b : Fin m → C} (hb : ∀ i, supSeminorm K (b i) ≤ 1)
  (hφ : ∀ i, φ g * b i = φ (f i))

private theorem lift_mkₐ (x : DaggerTensorProduct K K A (W (Fin m))) :
    lift φ hb hφ (mkₐ x) =
      DaggerTensorProduct.lift φ (washnitzerAlgebra.lift b hb) (fun c ↦ by simp) x :=
  Ideal.Quotient.liftₐ_apply _ _ _ _

/-- `lift` extends `φ` on `A`. -/
@[simp]
theorem lift_algebraMap (a : A) :
    lift φ hb hφ (algebraMap A (RationalLocalization K g f) a) = φ a := by
  rw [algebraMap_eq, lift_mkₐ]
  exact DaggerTensorProduct.lift_inl _ _ _ a

/-- `lift` sends each ratio `fᵢ/g` to `bᵢ`. -/
@[simp]
theorem lift_ratio (i : Fin m) : lift φ hb hφ (ratio K g f i) = b i := by
  rw [ratio, lift_mkₐ]
  exact (DaggerTensorProduct.lift_inr _ _ _ _).trans (washnitzerAlgebra.lift_X _ _ i)

/-- `lift` extends `φ`, as an equality of algebra maps. -/
@[simp]
theorem lift_comp_toAlgHom :
    (lift φ hb hφ).comp (IsScalarTower.toAlgHom K A (RationalLocalization K g f)) = φ :=
  AlgHom.ext (lift_algebraMap φ hb hφ)

/-- **`K`-algebra maps from `A⟨f/g⟩†` into a dagger algebra are determined on `A`** when
`g, f₁, …, fₘ` generate the unit ideal: the image of `fᵢ/g` is then forced to be
`φ fᵢ · (φ g)⁻¹`. No continuity is assumed. -/
theorem algHom_ext (h : Ideal.span (insert g (Set.range f)) = ⊤)
    {ψ₁ ψ₂ : RationalLocalization K g f →ₐ[K] C}
    (hA : ∀ a, ψ₁ (algebraMap A _ a) = ψ₂ (algebraMap A _ a)) : ψ₁ = ψ₂ := by
  refine Ideal.Quotient.algHom_ext K (DaggerTensorProduct.algHom_ext (AlgHom.ext hA)
    (washnitzerAlgebra.algHom_ext fun i ↦ ?_))
  -- Both maps send `fᵢ/g` to the quotient of the images of `fᵢ` and of the unit `g`.
  have hratio : ψ₁ (ratio K g f i) = ψ₂ (ratio K g f i) :=
    ((isUnit_algebraMap (K := K) h).map ψ₂).mul_left_cancel <| calc
      ψ₂ (algebraMap A _ g) * ψ₁ (ratio K g f i) = ψ₁ (algebraMap A _ g * ratio K g f i) := by
        rw [map_mul, hA]
      _ = ψ₂ (algebraMap A _ g * ratio K g f i) := by rw [algebraMap_mul_ratio, hA]
      _ = ψ₂ (algebraMap A _ g) * ψ₂ (ratio K g f i) := map_mul _ _ _
  -- The goal is `hratio`, with `ratio` unfolded to the class of the variable `Xᵢ`.
  exact hratio

/-- **The universal property of the rational localisation.** Let `g, f₁, …, fₘ` generate the unit
ideal of the dagger algebra `A`, and let `C` be a dagger algebra. A `K`-algebra map `φ : A → C`
extends to a `K`-algebra map `A⟨f/g⟩† → C` if and only if `φ g` is a unit and every
`φ fᵢ · (φ g)⁻¹` has supremum seminorm at most one, and the extension is then unique. -/
theorem existsUnique_algHom (h : Ideal.span (insert g (Set.range f)) = ⊤) (φ : A →ₐ[K] C) :
    (∃! ψ : RationalLocalization K g f →ₐ[K] C, ∀ a, ψ (algebraMap A _ a) = φ a) ↔
      IsUnit (φ g) ∧ ∀ i, supSeminorm K (φ (f i) * Ring.inverse (φ g)) ≤ 1 := by
  refine ⟨fun ⟨ψ, hψ, _⟩ ↦ ?_, fun ⟨hg, hb⟩ ↦ ?_⟩
  · have hu : IsUnit (φ g) := hψ g ▸ (isUnit_algebraMap h).map ψ
    refine ⟨hu, fun i ↦ ?_⟩
    have hi : φ g * ψ (ratio K g f i) = φ (f i) := by
      rw [← hψ, ← hψ, ← map_mul, algebraMap_mul_ratio]
    rw [← hi, mul_comm (φ g), mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
    exact (AlgHom.supSeminorm_map_le_of_isDaggerAlgebra ψ _).trans (supSeminorm_ratio_le_one i)
  · have hφ (i : Fin m) : φ g * (φ (f i) * Ring.inverse (φ g)) = φ (f i) := by
      rw [mul_left_comm, Ring.mul_inverse_cancel _ hg, mul_one]
    exact ⟨lift φ hb hφ, lift_algebraMap φ hb hφ, fun ψ hψ ↦
      algHom_ext h fun a ↦ by rw [hψ, lift_algebraMap]⟩

/-- **The universal property of the rational localisation in terms of classical points.** Let
`g, f₁, …, fₘ` generate the unit ideal of the dagger algebra `A`, and let `C` be a dagger algebra.
A `K`-algebra map `φ : A → C` extends to a `K`-algebra map `A⟨f/g⟩† → C` if and only if
`|φ(fᵢ)(y)| ≤ |φ(g)(y)|` at every classical point `y` of `C` and for every `i`, that is, if and only
if `Sp C → Sp A` lands in the rational domain `R(f/g)`; the extension is then unique. -/
theorem existsUnique_algHom_iff_forall_pointNorm_le
    (h : Ideal.span (insert g (Set.range f)) = ⊤) (φ : A →ₐ[K] C) :
    (∃! ψ : RationalLocalization K g f →ₐ[K] C, ∀ a, ψ (algebraMap A _ a) = φ a) ↔
      ∀ y : MaximalSpectrum C, ∀ i, pointNorm K y (φ (f i)) ≤ pointNorm K y (φ g) := by
  rw [existsUnique_algHom h]
  refine ⟨fun ⟨hg, hb⟩ y i ↦
    (IsDaggerAlgebra.supSeminorm_mul_inverse_le_one_iff hg).mp (hb i) y, fun hle ↦ ?_⟩
  -- The images of `g, f₁, …, fₘ` still generate the unit ideal, so `φ g` has no zero on `Sp C`.
  have hφ : Ideal.span (insert (φ g) (Set.range (φ ∘ f))) = ⊤ := by
    rw [Set.range_comp, ← Set.image_insert_eq, ← Ideal.map_span, h, Ideal.map_top]
  have hg := IsDaggerAlgebra.isUnit_of_forall_pointNorm_le hφ hle
  exact ⟨hg, fun i ↦ (IsDaggerAlgebra.supSeminorm_mul_inverse_le_one_iff hg).mpr (hle · i)⟩

end Lift

section Trivial

/-- **A rational localisation that does not shrink `Sp A`.** If `g` is already a unit of `A` and
every `fᵢ · g⁻¹` has supremum seminorm at most one, the rational domain `R(f/g)` is all of `Sp A`,
and the structure map `A → A⟨f/g⟩†` is an isomorphism. -/
noncomputable def algEquivOfIsUnit (hg : IsUnit g)
    (hf : ∀ i, supSeminorm K (f i * Ring.inverse g) ≤ 1) : RationalLocalization K g f ≃ₐ[K] A :=
  AlgEquiv.ofAlgHom
    (lift (AlgHom.id K A) hf fun i ↦ by
      rw [AlgHom.id_apply, AlgHom.id_apply, mul_left_comm, Ring.mul_inverse_cancel _ hg, mul_one])
    (IsScalarTower.toAlgHom K A _) (lift_comp_toAlgHom _ _ _)
    (algHom_ext (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert g _)) hg)
      fun a ↦ by rw [AlgHom.comp_apply, lift_algebraMap, AlgHom.id_apply, AlgHom.id_apply,
        IsScalarTower.coe_toAlgHom'])

@[simp]
theorem algEquivOfIsUnit_algebraMap (hg : IsUnit g)
    (hf : ∀ i, supSeminorm K (f i * Ring.inverse g) ≤ 1) (a : A) :
    algEquivOfIsUnit hg hf (algebraMap A (RationalLocalization K g f) a) = a := by
  simp [algEquivOfIsUnit]

@[simp]
theorem algEquivOfIsUnit_symm_apply (hg : IsUnit g)
    (hf : ∀ i, supSeminorm K (f i * Ring.inverse g) ≤ 1) (a : A) :
    (algEquivOfIsUnit hg hf).symm a = algebraMap A (RationalLocalization K g f) a :=
  (algEquivOfIsUnit hg hf).symm_apply_eq.mpr (algEquivOfIsUnit_algebraMap hg hf a).symm

end Trivial

/-! ### Edge-case checks -/

section Examples

-- Degenerate: for `g = f₁ = 1` the rational localisation is `A` itself.
noncomputable example : RationalLocalization K (1 : A) (fun _ : Fin 1 ↦ 1) ≃ₐ[K] A :=
  algEquivOfIsUnit isUnit_one fun _ ↦ supSeminorm_le zero_le_one fun _ ↦ by simp

-- For `0 < |π| < 1`, the identity of `W₁` does not factor through the smaller disc
-- `W₁⟨X/π⟩† = {|x| ≤ |π|}`: it would write `X = π · r` with `|r|sup ≤ 1`, while `|X|sup = 1`.
example {π : K} (hπ : ‖π‖ < 1) :
    ¬∃ ψ : RationalLocalization K (algebraMap K (W (Fin 1)) π) (fun _ : Fin 1 ↦ X (Fin 1) K 0)
      →ₐ[K] W (Fin 1), ∀ a, ψ (algebraMap (W (Fin 1)) _ a) = a := by
  rintro ⟨ψ, hψ⟩
  have hX := congrArg ψ (algebraMap_mul_ratio (K := K) (g := algebraMap K (W (Fin 1)) π)
    (f := fun _ : Fin 1 ↦ X (Fin 1) K 0) 0)
  rw [map_mul, hψ, hψ, ← Algebra.smul_def] at hX
  have hr := (AlgHom.supSeminorm_map_le_of_isDaggerAlgebra ψ _).trans
    (supSeminorm_ratio_le_one (K := K) (g := algebraMap K (W (Fin 1)) π)
      (f := fun _ : Fin 1 ↦ X (Fin 1) K 0) 0)
  have h1 := congrArg (supSeminorm K) hX
  simp only [supSeminorm_smul, washnitzerAlgebra.supSeminorm_eq_norm,
    washnitzerAlgebra.norm_X] at h1 hr
  nlinarith [norm_nonneg π, norm_nonneg (ψ (ratio K _ _ 0))]

end Examples

end RationalLocalization

end TauCeti.Dagger
