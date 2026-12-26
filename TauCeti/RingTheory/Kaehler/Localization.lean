/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.LocalProperties.Submodule
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Integer
import TauCeti.RingTheory.Finiteness.Nakayama.Basic
import TauCeti.RingTheory.Localization.Module
import TauCeti.LinearAlgebra.Basis.SumExtend

/-!
# Localization of Kähler differentials

Let `A` be an `R`-algebra and `F` a commutative `A`-algebra. For a localization `B` of `A`
receiving a compatible map to `F`, the image of `Ω[B⁄R]` in `Ω[F⁄R]` is the localization of
the image of `Ω[A⁄R]`. Consequently, a differential in `Ω[F⁄R]` comes from `Ω[A⁄R]` if and
only if it comes from the differentials of `A` localized at every maximal ideal. No
domain, fraction-field, perfectness, finite type, or Noetherian hypothesis is needed.

The main application is to a domain `A` with fraction field `F`: there the criterion says that
regularity of a rational differential can be checked in the local rings of `A`. When
`Ω[A⁄R]` is torsion-free, for instance when `A` is formally smooth over `R`, the map
`Ω[A⁄R] → Ω[F⁄R]` is injective, so regular differentials can be treated as rational
differentials. This injectivity is not restated here: it follows from Mathlib's
`IsLocalizedModule.injective_iff_isRegular`, applied to the instance
`KaehlerDifferential.isLocalizedModule_map`, together with
`Module.Flat.isSMulRegular_of_nonZeroDivisors` in the formally smooth case.

Differentials forming a basis along a closed subscheme `V(J)` form a basis on a neighbourhood
of it: if `Ω[A⁄R]` is finite projective and the classes of `D xᵢ` form a basis of
`Ω[A⁄R] ⧸ J • Ω[A⁄R]` over `A ⧸ J`, then the `D xᵢ` form a basis of `Ω[A[1/g]⁄R]` for some
`g ≡ 1 (mod J)`. This is Nakayama's lemma for the map `Aⁿ → Ω[A⁄R]` they define.

For a local ring `L` obtained by localizing `A`, clearing denominators lifts a family in
its maximal ideal to `A` while preserving linear independence of its differentials in the
cotangent fibre over the residue field and each equation up to a unit of `L`.

## Main results

* `Submonoid.exists_lift_linearIndependent_tmul_D`: lift a family with independent
  differentials from a local ring to the original ring.
* `Submonoid.exists_castLE_eq_and_basis_tmul_D_of_linearIndependent`:
  for a local ring
  `L` obtained by localizing `A`, if `κ ⊗[L] Ω[L⁄R]` is finite over the residue field `κ`,
  a family of elements of `A` with independent differentials extends to a family whose
  differentials form a basis of that fibre.
* `TauCeti.KaehlerDifferential.range_map_eq_localized₀_range`: localization of differentials
  localizes their image in the target differential module.
* `TauCeti.KaehlerDifferential.mem_range_map_iff_forall_isMaximal`: membership in the global
  image can be checked using any family of maximal localizations.
* `TauCeti.KaehlerDifferential.exists_sub_one_mem_and_basis_localizationAway`: if `Ω[A⁄R]` is
  finite projective and differentials `D xᵢ` reduce to a basis of `Ω[A⁄R] ⧸ J • Ω[A⁄R]`, they
  form a basis of `Ω[A[1/g]⁄R]` for some `g ≡ 1 (mod J)`.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Section 8.
* The Stacks Project, Tag 00RM (localization of differentials) and Tag 031J
  (projectivity of differentials of a formally smooth algebra).
* The Stacks Project, Lemma 15.9.14 (Tag 07M7): the proof of its free case contains the step
  where a lifted basis of `Ω[A⁄R] ⧸ J • Ω[A⁄R]` becomes a basis after inverting some
  `g ≡ 1 (mod J)`.
-/

public section

noncomputable section

namespace TauCeti

open KaehlerDifferential
open scoped nonZeroDivisors

namespace KaehlerDifferential

variable (R A B F : Type*) [CommRing R] [CommRing A] [CommRing B] [CommRing F]
  [Algebra R A] [Algebra R B] [Algebra R F] [Algebra A B] [Algebra A F]
  [Algebra B F] [IsScalarTower R A B] [IsScalarTower R A F]
  [IsScalarTower R B F] [IsScalarTower A B F]

/-- The image of the differentials of `S⁻¹A` in `Ω[F⁄R]` is the localization at `S` of the
image of the differentials of `A`. Here `F` is any commutative algebra receiving `B`, and
the equality is in `A`-submodules of `Ω[F⁄R]`. -/
theorem range_map_eq_localized₀_range (S : Submonoid A) [IsLocalization S B] :
    haveI := isLocalizedModule_id S Ω[F⁄R] B
    ((map R R B F).restrictScalars A).range =
      (map R R A F).range.localized₀ S (LinearMap.id : Ω[F⁄R] →ₗ[A] Ω[F⁄R]) := by
  have : IsLocalizedModule S (LinearMap.id : Ω[F⁄R] →ₗ[A] Ω[F⁄R]) :=
    isLocalizedModule_id S Ω[F⁄R] B
  have hmap : IsLocalizedModule.map S (map R R A B)
      (LinearMap.id : Ω[F⁄R] →ₗ[A] Ω[F⁄R]) (map R R A F) =
        (map R R B F).restrictScalars A := by
    apply IsLocalizedModule.linearMap_ext S (map R R A B)
      (LinearMap.id : Ω[F⁄R] →ₗ[A] Ω[F⁄R])
    rw [IsLocalizedModule.map_comp]
    apply LinearMap.ext_on (span_range_derivation R A)
    rintro _ ⟨a, rfl⟩
    simp [map_D, ← IsScalarTower.algebraMap_apply A B F]
  rw [← hmap]
  exact LinearMap.range_localizedMap_eq_localized₀_range _ _ _ _

section Maximal

variable (Aₚ : ∀ (P : Ideal A) [P.IsMaximal], Type*)
  [∀ (P : Ideal A) [P.IsMaximal], CommRing (Aₚ P)]
  [∀ (P : Ideal A) [P.IsMaximal], Algebra A (Aₚ P)]
  [∀ (P : Ideal A) [P.IsMaximal], IsLocalization.AtPrime (Aₚ P) P]
  [∀ (P : Ideal A) [P.IsMaximal], Algebra R (Aₚ P)]
  [∀ (P : Ideal A) [P.IsMaximal], Algebra (Aₚ P) F]
  [∀ (P : Ideal A) [P.IsMaximal], IsScalarTower R A (Aₚ P)]
  [∀ (P : Ideal A) [P.IsMaximal], IsScalarTower R (Aₚ P) F]
  [∀ (P : Ideal A) [P.IsMaximal], IsScalarTower A (Aₚ P) F]

/-- A differential in `Ω[F⁄R]` comes from `Ω[A⁄R]` exactly when it comes from the
differentials of every maximal localization, using any family of localization models
mapping compatibly to `F`. -/
theorem mem_range_map_iff_forall_isMaximal (ω : Ω[F⁄R]) :
    ω ∈ (map R R A F).range ↔
      ∀ (P : Ideal A) [P.IsMaximal],
        ω ∈ ((map R R (Aₚ P) F).restrictScalars A).range := by
  have hlocal (P : Ideal A) [P.IsMaximal] :
      IsLocalizedModule P.primeCompl (LinearMap.id : Ω[F⁄R] →ₗ[A] Ω[F⁄R]) :=
    isLocalizedModule_id P.primeCompl Ω[F⁄R] (Aₚ P)
  refine ⟨fun h P _ ↦ ?_, fun h ↦ ?_⟩
  · rw [range_map_eq_localized₀_range R A (Aₚ P) F P.primeCompl]
    exact ⟨ω, h, 1, by simp⟩
  · -- Pass the localization family explicitly: instance synthesis does not recover this
    -- higher-order family from `hlocal`. Name the module and map families to fix their roles.
    refine @Submodule.mem_of_localization_maximal (R := A) (M := Ω[F⁄R])
      (Mₚ := fun _ _ ↦ Ω[F⁄R]) (f := fun _ _ ↦ LinearMap.id) _ _ _ _ _ hlocal ω _
      fun P _ ↦ ?_
    rw [← range_map_eq_localized₀_range R A (Aₚ P) F P.primeCompl]
    exact h P

end Maximal

section Basis

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- **Differentials forming a basis along `V(J)` form a basis nearby.** Let `Ω[A⁄R]` be finite
projective, as when `A` is smooth over `R`, and let `D xᵢ` be differentials whose classes form a
basis of `Ω[A⁄R] ⧸ J • Ω[A⁄R]` over `A ⧸ J`. Then for some `g ≡ 1 (mod J)` the `D xᵢ` form a basis
of `Ω[A[1/g]⁄R]`.

This is a step of the proof of Stacks Lemma 15.9.14 (Tag 07M7). The proof is adapted from the end
of Mathlib's `Algebra.IsSmoothAt.exists_notMem_isStandardSmooth`, with the prime replaced by the
condition `g ≡ 1 (mod J)`. -/
theorem exists_sub_one_mem_and_basis_localizationAway [Module.Finite A Ω[A⁄R]]
    [Module.Projective A Ω[A⁄R]] (J : Ideal A) {ι : Type*} [Finite ι] {x : ι → A}
    (b : Module.Basis ι (A ⧸ J) (Ω[A⁄R] ⧸ J • (⊤ : Submodule A Ω[A⁄R])))
    (hb : ∀ i, b i = Submodule.Quotient.mk (D R A (x i))) :
    ∃ g : A, g - 1 ∈ J ∧ ∃ b' : Module.Basis ι (Localization.Away g) Ω[Localization.Away g⁄R],
      ∀ i, b' i = D R _ (algebraMap A _ (x i)) := by
  classical
  have := Fintype.ofFinite ι
  let mkQ := (J • (⊤ : Submodule A Ω[A⁄R])).mkQ
  let φ : (ι →₀ A) →ₗ[A] Ω[A⁄R] := Finsupp.linearCombination A fun i ↦ D R A (x i)
  have hφ (v : ι →₀ A) : mkQ (φ v) = ∑ i, Ideal.Quotient.mk J (v i) • b i := by
    simp [mkQ, φ, Finsupp.linearCombination_apply, Finsupp.sum_fintype, hb, map_sum]
  -- `φ` is surjective modulo `J`, and its kernel lies in `J • Aⁿ` as `b` is linearly independent.
  have hrange : LinearMap.range φ ⊔ J • ⊤ = ⊤ := by
    refine eq_top_iff.mpr fun ω _ ↦ ?_
    choose c hc using fun i ↦ Ideal.Quotient.mk_surjective (b.repr (mkQ ω) i)
    let v : ι →₀ A := Finsupp.equivFunOnFinite.symm c
    have hv : mkQ (ω - φ v) = 0 := by
      rw [map_sub, hφ, sub_eq_zero]
      simp [v, hc]
    rw [← sub_add_cancel ω (φ v)]
    exact add_mem (Submodule.mem_sup_right ((Submodule.Quotient.mk_eq_zero _).mp hv))
      (Submodule.mem_sup_left ⟨v, rfl⟩)
  have hker : LinearMap.ker φ ≤ J • ⊤ := fun v hv ↦ by
    have hvi (i : ι) : v i ∈ J := by
      have := hφ v
      rw [LinearMap.mem_ker.mp hv, map_zero, eq_comm] at this
      exact Ideal.Quotient.eq_zero_iff_mem.mp
        (Fintype.linearIndependent_iff.mp b.linearIndependent _ this i)
    rw [← Finsupp.sum_single v, Finsupp.sum]
    exact sum_mem fun i _ ↦ by
      simpa using
        Submodule.smul_mem_smul (hvi i) (Submodule.mem_top (x := Finsupp.single i (1 : A)))
  -- Nakayama's lemma gives `g ≡ 1 (mod J)` such that `φ` is bijective after inverting `g`.
  obtain ⟨g, hgJ, hgr, hgk⟩ :=
    φ.exists_sub_one_mem_and_smul_mem_range_and_smul_eq_zero J hrange hker
  let W := Localization.Away g
  let l₁ : (ι →₀ A) →ₗ[A] (ι →₀ W) := Finsupp.mapRange.linearMap (Algebra.linearMap A W)
  let l₂ : Ω[A⁄R] →ₗ[A] Ω[W⁄R] := map R R A W
  let φW : (ι →₀ W) →ₗ[W] Ω[W⁄R] := IsLocalizedModule.mapExtendScalars (.powers g) l₁ l₂ W φ
  have hφW : Function.Bijective φW :=
    (IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective l₁ l₂).mpr
      (LocalizedModule.bijective_map_of_smul_mem_range (Submonoid.mem_powers g) hgr hgk)
  refine ⟨g, hgJ, .ofRepr (LinearEquiv.ofBijective φW hφW).symm, fun i ↦ ?_⟩
  simp [W, φW, l₁, l₂, IsLocalizedModule.map_linearCombination, φ]

end Basis


open IsLocalRing TensorProduct

section Lift

variable {K A L : Type*} [CommRing K] [CommRing A] [CommRing L] [Algebra A L]
  [Algebra K L] [IsLocalRing L]

variable (K) in
/-- In the cotangent fibre, differentiating a multiple of an element of the maximal
ideal only retains the term differentiating that element. -/
theorem tmul_D_mul_of_mem_maximalIdeal
    (s : L) (f : maximalIdeal L) :
    (1 : ResidueField L) ⊗ₜ[L] D K L ((f : L) * s) =
      residue L s • ((1 : ResidueField L) ⊗ₜ[L] D K L (f : L)) := by
  have hf := (residue_eq_zero_iff (f : L)).mpr f.property
  simp [Derivation.leibniz, tmul_add, ← IsScalarTower.algebraMap_smul (ResidueField L),
    ResidueField.algebraMap_eq, hf]

/-- Clear denominators in a family in `maximalIdeal L` whose differentials `1 ⊗ d fᵢ`
are `κ`-linearly independent in `κ ⊗[L] Ω[L⁄K]`, preserving independence and each equation up to a
unit. -/
theorem _root_.Submonoid.exists_lift_linearIndependent_tmul_D (M : Submonoid A)
    [IsLocalization M L] {ι : Type*} (f : ι → maximalIdeal L)
    (hli : LinearIndependent (ResidueField L)
      fun i ↦ (1 : ResidueField L) ⊗ₜ[L] D K L (f i : L)) :
    ∃ b : ι → A,
      LinearIndependent (ResidueField L)
        (fun i ↦ (1 : ResidueField L) ⊗ₜ[L] D K L (algebraMap A L (b i))) ∧
      ∃ u : ι → Lˣ, ∀ i, algebraMap A L (b i) = (f i : L) * (u i : L) := by
  choose s b hb using fun i ↦ IsLocalization.exists_integer_multiple' M (f i : L)
  have hus (i : ι) : IsUnit (algebraMap A L (s i)) := IsLocalization.map_units L (s i)
  refine ⟨b, ?_, fun i ↦ (hus i).unit, hb⟩
  let w (i : ι) : (ResidueField L)ˣ := (hus i).unit.map (residue L)
  convert hli.units_smul w using 1
  ext i
  rw [hb i, tmul_D_mul_of_mem_maximalIdeal K _ (f i)]
  simp [w, Units.smul_def]

end Lift

end KaehlerDifferential

end TauCeti

open KaehlerDifferential IsLocalRing Submodule TensorProduct

variable {R : Type*} [CommRing R]

/-- **Completing elements with independent differentials to coordinates.** Let `L` be a
localization of an `R`-algebra `A` which is a local ring, with finite cotangent fibre.
Elements `f₀, …, f_{r-1}` of `A` whose differentials `1 ⊗ d(fᵢ)` are `κ`-linearly independent
in `κ ⊗[L] Ω[L⁄R]` extend to elements `a₀, …, a_{n-1}` of `A`, the first `r` being the `fᵢ`,
whose differentials `1 ⊗ d aⱼ` form a basis of `κ ⊗[L] Ω[L⁄R]`. -/
theorem Submonoid.exists_castLE_eq_and_basis_tmul_D_of_linearIndependent
    {A L : Type*} [CommRing A]
    [Algebra R A] [CommRing L] [Algebra A L] [Algebra R L] [IsScalarTower R A L] [IsLocalRing L]
    (M : Submonoid A) [IsLocalization M L]
    [Module.Finite (ResidueField L) (ResidueField L ⊗[L] Ω[L⁄R])] {r : ℕ} (f : Fin r → A)
    (hli : LinearIndependent (ResidueField L)
      fun i ↦ (1 : ResidueField L) ⊗ₜ[L] D R L (algebraMap A L (f i))) :
    ∃ (n : ℕ) (h : r ≤ n) (a : Fin n → A), (∀ i, a (Fin.castLE h i) = f i) ∧
      LinearIndependent (ResidueField L)
        (fun j ↦ (1 : ResidueField L) ⊗ₜ[L] D R L (algebraMap A L (a j))) ∧
      span (ResidueField L)
        (Set.range fun j ↦ (1 : ResidueField L) ⊗ₜ[L] D R L (algebraMap A L (a j))) = ⊤ := by
  set κ := ResidueField L
  let δ : A → κ ⊗[L] Ω[L⁄R] := fun x ↦ (1 : κ) ⊗ₜ[L] D R L (algebraMap A L x)
  -- The differentials of elements of `A` span the fibre of `Ω[L⁄R]`.
  have hspan : span κ (Set.range δ) = ⊤ := by
    have h := congrArg (Submodule.baseChange κ)
      (span_range_map_derivation_of_isLocalization R A L M)
    rw [baseChange_span, baseChange_top, ← Set.range_comp] at h
    convert h using 3
    ext x
    simp [δ, map_D]
  obtain ⟨b, hbl, hbr⟩ := hli.exists_basis_sum_fin_of_span_union_eq_top
    (eq_top_iff.mpr (hspan ▸ span_mono Set.subset_union_right))
  -- Choose preimages in `A` of the vectors added to the `fᵢ`.
  choose g hg using hbr
  have hcomp : (δ ∘ Fin.append f g) ∘ finSumFinEquiv = b := by
    ext (i | j) <;> simp [δ, hbl, hg]
  refine ⟨r + _, Nat.le_add_right r _, Fin.append f g, Fin.append_left' f g,
    (linearIndependent_equiv' finSumFinEquiv hcomp).mp b.linearIndependent, ?_⟩
  refine (congrArg (span κ) ?_).trans b.span_eq
  exact (finSumFinEquiv.surjective.range_comp _).symm.trans (congrArg Set.range hcomp)
