/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Algebra.Module.SpanRank
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Tactic.LinearCombination

/-!
# The number of equations from tangent and obstruction spaces

Let `I` be an ideal of an `R`-algebra `P`, and let `L` be a Noetherian local ring that is a
localization of `P`, with residue field `κ`. This file bounds the number of generators of `I L` by
deformation theory. A space `T` of derivations `P → κ` that vanish on `I` is a space of tangent
vectors of `P ⧸ I`. A linear form `φ` on `I L` defines the small extension `L ⧸ ker φ` of
`L ⧸ I L`. If a linear map `o` to a space `O` detects the linear forms for which the point lifts to
the small extension, then `I L` has at most `dim Der_R(P, κ) - dim T + dim O` generators.

For a lift, the difference of the two maps `P → L ⧸ ker φ` is a derivation with values in `κ`, and
it restricts to `φ` on `I`. Hence each form in the kernel of `o` comes from a derivation of `P`.

## Main results

* `IsLocalRing.spanFinrank_eq_finrank_linearMap_residueField`: the number of generators of an ideal
  is the dimension of the space of its linear forms with values in the residue field.
* `Ideal.exists_derivation_residueField_of_lift`: the derivation of a lift to a small extension.
* `Ideal.finrank_add_spanFinrank_map_le`: the bound for the number of equations.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, proof of Theorem VIII.1.3.
* B. Mazur, *Deforming Galois representations*, in: Galois Groups over ℚ, MSRI Publications 16
  (1989), Section 1.6.
-/

public section

open IsLocalRing Module

namespace IsLocalRing

variable {L : Type*} [CommRing L] [IsLocalRing L]

/-- The minimal number of generators of a finitely generated ideal `J` of a local ring is the
dimension of the space of `L`-linear maps from `J` to the residue field. -/
theorem spanFinrank_eq_finrank_linearMap_residueField (J : Ideal L) (hJ : J.FG) :
    J.spanFinrank = finrank (ResidueField L) (J →ₗ[L] ResidueField L) := by
  let K := L ⧸ maximalIdeal L
  let : Field K := Ideal.Quotient.field _
  let N := maximalIdeal L • (⊤ : Submodule L J)
  have : Module.Finite L J := Module.Finite.iff_fg.mpr hJ
  have : Module.Finite K (J ⧸ N) := Module.Finite.of_restrictScalars_finite L K _
  let ρ : ((J ⧸ N) →ₗ[K] K) →ₗ[K] (J →ₗ[L] K) :=
    { toFun := fun g ↦ (g.restrictScalars L).comp N.mkQ
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hinj : Function.Injective ρ := fun g h eq ↦ LinearMap.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N x
    exact congr($eq y)
  have hsurj : Function.Surjective ρ := fun g ↦ by
    have hN : N ≤ LinearMap.ker g := Submodule.smul_le.mpr fun r hr x _ ↦ by
      rw [LinearMap.mem_ker, map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul]
    exact ⟨(N.liftQ g hN).extendScalarsOfSurjective Ideal.Quotient.mk_surjective,
      LinearMap.ext fun _ ↦ rfl⟩
  rw [spanFinrank_eq_finrank_quotient J hJ]
  refine Eq.trans ?_ (LinearEquiv.ofBijective ρ ⟨hinj, hsurj⟩).finrank_eq
  rw [Module.finrank_linearMap, Module.finrank_self, mul_one]

end IsLocalRing

variable {R P L : Type*} [CommRing R] [CommRing P] [CommRing L] [IsLocalRing L]
  [Algebra R P] [Algebra R L] [Algebra P L] [IsScalarTower R P L]

/-- Let `J` be a proper ideal of a local `P`-algebra `L`, and let `φ : J → κ` be linear, with
values in the residue field. If the map `P → L ⧸ J` has a lift `w` to the small extension
`L ⧸ ker φ`, then the difference of `w` and the given map `P → L ⧸ ker φ` is a derivation of `P`
with values in `κ`. At an element `x` with image in `J` and with `w x = 0`, it has the value `φ x`.
-/
theorem Ideal.exists_derivation_residueField_of_lift {J : Ideal L} (hJ : J ≤ maximalIdeal L)
    (φ : J →ₗ[L] IsLocalRing.ResidueField L) (w : P →ₐ[R] L ⧸ (LinearMap.ker φ).map J.subtype)
    (hw : ∀ x, Ideal.Quotient.factor (J.map_subtype_le (LinearMap.ker φ)) (w x) =
      Ideal.Quotient.mk J (algebraMap P L x)) :
    ∃ d : Derivation R P (IsLocalRing.ResidueField L),
      ∀ x (hx : algebraMap P L x ∈ J), w x = 0 → d x = φ ⟨algebraMap P L x, hx⟩ := by
  let H := (LinearMap.ker φ).map J.subtype
  let π := Ideal.Quotient.mk H
  let u := algebraMap P L
  have lift (x : P) : ∃ t : J, π t.val = π (u x) - w x := by
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (w x)
    refine ⟨⟨u x - y, Ideal.Quotient.eq.mp ?_⟩, ?_⟩
    · rw [← hw x, ← hy, Ideal.Quotient.factor_mk]
    · exact (map_sub π _ _).trans (by rw [show π y = w x from hy])
  choose t ht using lift
  have same (x : P) (y : J) (hy : π y.val = π (u x) - w x) : φ (t x) = φ y := by
    obtain ⟨z, hz, he⟩ := Submodule.mem_map.mp (Ideal.Quotient.eq.mp ((ht x).trans hy.symm))
    rwa [show z = t x - y from Subtype.ext he, LinearMap.mem_ker, map_sub,
      sub_eq_zero] at hz
  let d : P →ₗ[R] IsLocalRing.ResidueField L :=
    { toFun := fun x ↦ φ (t x)
      map_add' := fun x y ↦ by
        rw [← map_add]
        apply same
        rw [Submodule.coe_add, map_add, ht, ht, map_add, map_add, map_add]
        abel
      map_smul' := fun r x ↦ by
        change φ _ = r • φ _
        rw [← IsScalarTower.algebraMap_smul L r (φ (t x)), ← map_smul]
        apply same
        change π (algebraMap R L r * (t x).val) = _
        rw [map_mul, ht, Algebra.smul_def, map_mul u, map_mul w, w.commutes,
          show u (algebraMap R P r) = algebraMap R L r from
            (IsScalarTower.algebraMap_apply R P L r).symm, map_mul π, mul_sub,
          Ideal.Quotient.mk_algebraMap] }
  -- The kernel `J ⧸ ker φ` of the small extension has square zero.
  have prod (x y : P) : π (t x).val * π (t y).val = 0 := by
    rw [← map_mul]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_map.mpr ⟨(t x).val • t y, ?_, rfl⟩)
    rw [LinearMap.mem_ker, map_smul, Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq,
      (residue_eq_zero_iff _).mpr (hJ (t x).property), zero_mul]
  have rule (x y : P) : d (x * y) = x • d y + y • d x := by
    change φ _ = x • φ _ + y • φ _
    rw [← IsScalarTower.algebraMap_smul L x, ← IsScalarTower.algebraMap_smul L y,
      ← map_smul, ← map_smul, ← map_add]
    apply same
    have h := prod x y
    rw [ht, ht] at h
    change π (u x * (t y).val + u y * (t x).val) = _
    rw [map_add, map_mul, map_mul, ht, ht, map_mul, map_mul, map_mul]
    linear_combination h
  exact ⟨Derivation.mk' d rule, fun x hx h ↦ same x _ ((sub_zero _).symm.trans (by rw [h]))⟩

namespace Ideal

variable [IsNoetherianRing L]

/-- **The number of equations from tangent and obstruction spaces.** Let `I` be an ideal of an
`R`-algebra `P`, and let `L` be a Noetherian local ring that is a localization of `P`, with residue
field `κ`. Let `T` be a space of derivations `P → κ` that vanish on `I`, and let `o` be a linear
map from the linear forms on `I L` to a space `O` of obstructions: if `o φ = 0`, then the point
`P ⧸ I → L ⧸ I L` lifts to the small extension `L ⧸ ker φ` of `L ⧸ I L`. Then the number of
generators of `I L` is at most `dim Der_R(P, κ) - dim T + dim O`. -/
theorem finrank_add_spanFinrank_map_le (S : Submonoid P) [IsLocalization S L] (I : Ideal P)
    (hI : I.map (algebraMap P L) ≤ maximalIdeal L)
    [Module.Finite (IsLocalRing.ResidueField L) (Derivation R P (IsLocalRing.ResidueField L))]
    (T : Submodule (IsLocalRing.ResidueField L) (Derivation R P (IsLocalRing.ResidueField L)))
    (hT : ∀ d ∈ T, ∀ x ∈ I, d x = 0)
    {O : Type*} [AddCommGroup O] [Module (IsLocalRing.ResidueField L) O]
    [Module.Finite (IsLocalRing.ResidueField L) O]
    (o : (I.map (algebraMap P L) →ₗ[L] IsLocalRing.ResidueField L) →ₗ[IsLocalRing.ResidueField L] O)
    (ho : ∀ φ, o φ = 0 → ∃ w : P →ₐ[R]
      L ⧸ (LinearMap.ker φ).map (I.map (algebraMap P L)).subtype,
      (∀ x ∈ I, w x = 0) ∧
      ∀ x, Ideal.Quotient.factor ((I.map (algebraMap P L)).map_subtype_le (LinearMap.ker φ)) (w x) =
        Ideal.Quotient.mk _ (algebraMap P L x)) :
    finrank (IsLocalRing.ResidueField L) T + (I.map (algebraMap P L)).spanFinrank ≤
      finrank (IsLocalRing.ResidueField L) (Derivation R P (IsLocalRing.ResidueField L)) +
        finrank (IsLocalRing.ResidueField L) O := by
  let K := IsLocalRing.ResidueField L
  let J := I.map (algebraMap P L)
  have : Module.Finite K (J →ₗ[L] K) := Module.Finite.of_restrictScalars_finite L K _
  -- Restrict derivations and linear forms to functions on `I`.
  let σ : Derivation R P K →ₗ[K] (I → K) :=
    { toFun := fun d x ↦ d x.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let ρ : (J →ₗ[L] K) →ₗ[K] (I → K) :=
    { toFun := fun φ x ↦ φ ⟨_, Ideal.mem_map_of_mem (algebraMap P L) x.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hρ : Function.Injective ρ := fun φ ψ h ↦ LinearMap.ext fun y ↦ by
    obtain ⟨⟨x, s⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff S L).mp y.property
    apply (IsLocalization.map_units L s).smul_left_cancel.mp
    rw [← map_smul, ← map_smul, show algebraMap P L s.val • y =
      (⟨_, Ideal.mem_map_of_mem (algebraMap P L) x.property⟩ : J) from
        Subtype.ext ((mul_comm _ _).trans hs)]
    exact congrFun h x
  have hker : T ≤ LinearMap.ker σ := fun d hd ↦
    LinearMap.mem_ker.mpr (funext fun x ↦ hT d hd x.val x.property)
  have hrange : LinearMap.range (ρ.comp (LinearMap.ker o).subtype) ≤ LinearMap.range σ := by
    rintro _ ⟨φ, rfl⟩
    obtain ⟨w, hw, hwJ⟩ := ho φ.val φ.property
    obtain ⟨d, hd⟩ := exists_derivation_residueField_of_lift hI φ.val w hwJ
    exact ⟨d, funext fun x ↦ hd x.val (Ideal.mem_map_of_mem _ x.property) (hw x x.property)⟩
  have h₁ := Submodule.finrank_mono hker
  have h₂ := Submodule.finrank_mono hrange
  have hinj : Function.Injective (ρ.comp (LinearMap.ker o).subtype) :=
    fun _ _ h ↦ Subtype.ext (hρ h)
  rw [LinearMap.finrank_range_of_inj hinj] at h₂
  have h₃ := LinearMap.finrank_range_add_finrank_ker σ
  have h₄ := LinearMap.finrank_range_add_finrank_ker o
  have h₅ := (LinearMap.range o).finrank_le
  rw [spanFinrank_eq_finrank_linearMap_residueField _ (IsNoetherian.noetherian _)]
  refine (Nat.add_le_add h₁ (h₄.ge.trans (Nat.add_le_add h₅ h₂))).trans
    (le_of_eq_of_le ?_ (Nat.add_le_add_right h₃.le _))
  exact (by lia : ∀ a b c : ℕ, a + (c + b) = b + a + c) _ _ _

end Ideal
