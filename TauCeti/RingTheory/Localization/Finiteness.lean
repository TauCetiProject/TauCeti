/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.Finiteness
public import TauCeti.RingTheory.Localization.AtPrime.FractionRing
import Mathlib.RingTheory.Finiteness.Ideal
import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-!
# Finiteness and clearing denominators under localization

Applying the membership criterion for localized submodules to the image of a linear map
characterizes the scalar span of that image by clearing denominators. For an injective map,
the resulting criterion pulls back to membership in the original span.
This applies to arbitrary spanning sets in
modules, including lifts of a basis along an injective algebra map, and to subalgebras generated
over a fraction field inside an extension of prime localizations.

Finiteness of a module is local on `Spec R` (Mathlib's `Module.Finite.of_localizationSpan`). In
the form recorded here, it suffices to find, around every closed point of `Spec R`, a basic open
`D(r)` over which the module is finite.

If the product of two ideals `I` and `J` is finitely generated, for instance zero, then away from
the common zeros of `I` and `J` the ideal `I` is locally the unit ideal or equal to this product. So
`I` is finitely generated as soon as it is so near the common zeros, for instance if the ring is
Noetherian there.

## Main results

* `Submodule.exists_finset_smul_mem_span_of_fg_span_image`: a submodule whose image in a module
  over a localization spans a finitely generated submodule is finitely generated up to the
  localizing submonoid.
* `LinearMap.mem_span_image_iff_exists_smul_eq`: a vector lies in the span of the image
  of a submodule over a localization exactly when a denominator multiple lies in the image.
* `LinearMap.apply_mem_span_image_iff_exists_smul_mem_span`: an injective linear map sends an
  element into the localized span of the image of a set if and only if a multiple of that element
  by a denominator lies in the original span.
* `LinearMap.mem_span_residueField_image_iff_exists_smul_eq`: an element lies in the span of the
  image of a submodule over the residue field of a prime `p` exactly when a multiple of it by a
  scalar outside `p` lies in the image.
* `TauCeti.Localization.AtPrime.exists_mul_mem_adjoin`: in commuting domain/fraction-ring squares
  `B → L` and `B₁ → E` with primes `Q` over `P`, any element of `Localization.AtPrime Q` whose image
  in `E` lies in `L[s]` lands in `(Localization.AtPrime P)[s]` after multiplication by a nonzero
  element of `Localization.AtPrime P`.
* `Module.Finite.of_forall_isMaximal_exists_notMem`: a module is finite as soon as every maximal
  ideal `q` avoids some `r` such that the localization `M_r` is a finite `R_r`-module.
* `Ideal.fg_of_fg_mul`: if `I * J` is finitely generated and `I` is so near each common zero of `I`
  and `J`, then `I` is finitely generated.
-/

public section

namespace LinearMap

variable {A K B L : Type*} [CommSemiring A] [CommSemiring K] [Algebra A K]
  [AddCommMonoid B] [AddCommMonoid L] [Module A B] [Module A L] [Module K L]
  [IsScalarTower A K L]

/-- An element belongs to the scalar span of the image of a submodule if and only if a
denominator multiple belongs to the image. No injectivity of the linear map is required. -/
theorem mem_span_image_iff_exists_smul_eq (f : B →ₗ[A] L) (M : Submonoid A)
    [IsLocalization M K] (P : Submodule A B) {y : L} :
    y ∈ Submodule.span K (f '' P) ↔ ∃ a ∈ M, ∃ x ∈ P, a • y = f x := by
  let := isLocalizedModule_id M L K
  simpa only [Submodule.localized'_eq_span, Submodule.map_coe, LinearMap.id_apply,
    Set.image_id', Submodule.mem_map, Subtype.exists, exists_prop, eq_comm] using
    (P.map f).map_mem_localized'_iff K M LinearMap.id y

/-- An injective linear map sends `x` into the span over a localization of the image of `s` if
and only if a multiple of `x` by an element of the localizing submonoid lies in the original span
of `s`. -/
theorem apply_mem_span_image_iff_exists_smul_mem_span {f : B →ₗ[A] L} (hf : Function.Injective f)
    (M : Submonoid A) [IsLocalization M K] {s : Set B} {x : B} :
    f x ∈ Submodule.span K (f '' s) ↔ ∃ a ∈ M, a • x ∈ Submodule.span A s := by
  rw [← Submodule.span_span_of_tower A, ← Submodule.map_span, Submodule.map_coe,
    mem_span_image_iff_exists_smul_eq f M]
  simp only [← map_smul, hf.eq_iff, exists_eq_right']

/-- An element lies in the span over the residue field of a prime `p` of the image of a submodule
`U` if and only if its multiple by some `s ∈ R` outside `p` lies in the image. This is the
analogue of `LinearMap.mem_span_image_iff_exists_smul_eq` for the residue field. -/
theorem mem_span_residueField_image_iff_exists_smul_eq {R E X : Type*} [CommRing R]
    [AddCommMonoid E] [Module R E] [AddCommMonoid X] [Module R X] (f : E →ₗ[R] X) (p : Ideal R)
    [p.IsPrime] [Module p.ResidueField X] [IsScalarTower R p.ResidueField X] (U : Submodule R E)
    {x : X} : x ∈ Submodule.span p.ResidueField (f '' U) ↔ ∃ s ∉ p, ∃ u ∈ U, s • x = f u := by
  -- The residue field is the fraction field of `R ⧸ p`, so denominators can be cleared there.
  let : Module (R ⧸ p) X := .compHom X (algebraMap (R ⧸ p) p.ResidueField)
  have : IsScalarTower (R ⧸ p) p.ResidueField X := .of_compHom _ _ _
  have : IsScalarTower R (R ⧸ p) X := .of_algebraMap_smul fun r y ↦ by
    rw [← algebraMap_smul p.ResidueField, ← IsScalarTower.algebraMap_apply, algebraMap_smul]
  have hP : (Submodule.span (R ⧸ p) (f '' U) : Set X) = f '' U := by
    rw [← Submodule.coe_restrictScalars R,
      Submodule.restrictScalars_span R (R ⧸ p) Ideal.Quotient.mk_surjective, ← Submodule.map_coe,
      Submodule.span_eq]
  have key := mem_span_image_iff_exists_smul_eq (K := p.ResidueField) (id (R := R ⧸ p) (M := X))
    (nonZeroDivisors (R ⧸ p)) (Submodule.span (R ⧸ p) (f '' U)) (y := x)
  rw [id_coe, Set.image_id, hP] at key
  have hs (s : R) : Ideal.Quotient.mk p s • x = s • x := by
    rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
  simp only [key, ← SetLike.mem_coe (p := Submodule.span (R ⧸ p) (f '' U)), hP,
    Ideal.Quotient.mk_surjective.exists, mem_nonZeroDivisors_iff_ne_zero, ne_eq,
    Ideal.Quotient.eq_zero_iff_mem, hs, Set.exists_mem_image, SetLike.mem_coe, id_eq]

end LinearMap

namespace Submodule

variable {A K B L : Type*} [CommSemiring A] [CommSemiring K] [Algebra A K]
  [AddCommMonoid B] [AddCommMonoid L] [Module A B] [Module A L] [Module K L]
  [IsScalarTower A K L]

/-- Let `f : B →ₗ[A] L` be injective, with `L` a module over a localization `K` of `A` at `M`. If
the image of a submodule `N` spans a finitely generated `K`-submodule, then `N` is finitely
generated up to `M`: a finite subset of `N` spans a submodule containing a multiple `a • x`, with
`a ∈ M`, of every `x ∈ N`. -/
theorem exists_finset_smul_mem_span_of_fg_span_image {f : B →ₗ[A] L}
    (hf : Function.Injective f) (M : Submonoid A) [IsLocalization M K] {N : Submodule A B}
    (hN : (span K (f '' N)).FG) :
    ∃ s : Finset B, (s : Set B) ⊆ N ∧ ∀ x ∈ N, ∃ a ∈ M, a • x ∈ span A (s : Set B) := by
  classical
  obtain ⟨s', hs'N, hspan⟩ := (fg_span_iff_fg_span_finset_subset (f '' N)).mp hN
  obtain ⟨s, hsN, rfl⟩ := Finset.subset_set_image_iff.mp hs'N
  refine ⟨s, hsN, fun x hx ↦
    (LinearMap.apply_mem_span_image_iff_exists_smul_mem_span (K := K) hf M).mp ?_⟩
  rw [← Finset.coe_image, ← hspan]
  exact subset_span ⟨x, hx, rfl⟩

end Submodule

namespace TauCeti.Localization.AtPrime

variable {B L B₁ E : Type*} [CommRing B] [IsDomain B] [CommRing L] [Algebra B L]
  [IsFractionRing B L] [CommRing B₁] [IsDomain B₁] [Algebra B B₁]
  [CommRing E] [Algebra B E] [Algebra L E] [Algebra B₁ E]
  [IsScalarTower B L E] [IsScalarTower B B₁ E] [IsFractionRing B₁ E]

/-- Let `B → B₁` be an extension of domains with fraction rings `L` and `E` forming a commuting
square, and let `Q` be a prime of `B₁` lying over a prime `P` of `B`. If the image in `E` of
`c : Localization.AtPrime Q` lies in the `L`-subalgebra generated by the image of `s : Set B₁`, then
multiplying `c` by a nonzero element of `Localization.AtPrime P` places it in the
`Localization.AtPrime P`-subalgebra generated by the image of `s`. -/
theorem exists_mul_mem_adjoin (P : Ideal B) [P.IsPrime] (Q : Ideal B₁) [Q.IsPrime] [Q.LiesOver P]
    {s : Set B₁} {c : Localization.AtPrime Q}
    (hc : algebraMap (Localization.AtPrime Q) E c ∈ Algebra.adjoin L (algebraMap B₁ E '' s)) :
    letI := Localization.AtPrime.algebraOfLiesOver P Q
    ∃ t : Localization.AtPrime P, t ≠ 0 ∧
      algebraMap (Localization.AtPrime P) (Localization.AtPrime Q) t * c ∈
        Algebra.adjoin (Localization.AtPrime P)
          (algebraMap B₁ (Localization.AtPrime Q) '' s) := by
  let := Localization.AtPrime.algebraOfLiesOver P Q
  have : IsScalarTower B (Localization.AtPrime Q) E := .to₁₃₄ B B₁ (Localization.AtPrime Q) E
  let j : Localization.AtPrime Q →ₐ[B] E := IsScalarTower.toAlgHom B (Localization.AtPrime Q) E
  have hj : Function.Injective j := IsFractionRing.injective (Localization.AtPrime Q) E
  have himg : j '' (algebraMap B₁ (Localization.AtPrime Q) '' s) = algebraMap B₁ E '' s := by
    rw [← Set.image_comp]
    exact Set.image_congr fun b _ ↦
      (IsScalarTower.algebraMap_apply B₁ (Localization.AtPrime Q) E b).symm
  have hc' : j.toLinearMap c ∈
      Submodule.span L (j.toLinearMap ''
        (Submonoid.closure (algebraMap B₁ (Localization.AtPrime Q) '' s) : Set _)) := by
    rw [← himg, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span,
      ← MonoidHom.map_mclosure j, Submonoid.coe_map, ← AlgHom.coe_toLinearMap] at hc
    exact hc
  obtain ⟨a, ha, hac⟩ :=
    (LinearMap.apply_mem_span_image_iff_exists_smul_mem_span hj (nonZeroDivisors B)).mp hc'
  rw [← Algebra.adjoin_eq_span, Subalgebra.mem_toSubmodule, Algebra.smul_def,
    IsScalarTower.algebraMap_apply B (Localization.AtPrime P) (Localization.AtPrime Q)] at hac
  refine ⟨algebraMap B (Localization.AtPrime P) a,
    (map_ne_zero_iff _ (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp ha), ?_⟩
  exact Algebra.adjoin_le (R := B)
    (S := (Algebra.adjoin (Localization.AtPrime P)
      (algebraMap B₁ (Localization.AtPrime Q) '' s)).restrictScalars B)
    (fun _ hx ↦ Algebra.subset_adjoin hx) hac

end TauCeti.Localization.AtPrime

namespace Module.Finite

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- **Finiteness is local around closed points.** If every maximal ideal `q` of `R` avoids an
element `r` such that the localization `M_r` is a finite `R_r`-module, then `M` is a finite
`R`-module. -/
theorem of_forall_isMaximal_exists_notMem
    (H : ∀ q : Ideal R, q.IsMaximal →
      ∃ r ∉ q, Module.Finite (Localization.Away r) (LocalizedModule.Away r M)) :
    Module.Finite R M := by
  -- The elements `r` with `M_r` finite generate the unit ideal: no maximal ideal contains them.
  refine of_localizationSpan
    {r | Module.Finite (Localization.Away r) (LocalizedModule.Away r M)} ?_ fun r ↦ r.property
  by_contra h
  obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨r, hrq, hr⟩ := H q hq
  exact hrq (hle (Ideal.subset_span hr))

end Module.Finite

namespace Ideal

/-- **An ideal is finitely generated if a product with it is, and if it is so near the common
zeros.** Let `I` and `J` be ideals with `I * J` finitely generated, for instance zero, as for
`J = (0 : I)`. If every maximal ideal containing both `I` and `J` lies in a basic open `D(g)` such
that `I` is finitely generated after inverting `g`, for instance if the localization at the powers
of `g` is Noetherian, then `I` is finitely generated. -/
theorem fg_of_fg_mul {R : Type*} [CommSemiring R] {I J : Ideal R} (hIJ : (I * J).FG)
    (h : ∀ m : Ideal R, m.IsMaximal → I ≤ m → J ≤ m →
      ∃ g ∉ m, (I.map (algebraMap R (Localization.Away g))).FG) : I.FG := by
  -- The elements `g` such that `I` is finitely generated on `D(g)` generate the unit ideal.
  refine fg_of_localizationSpan {g | (I.map (algebraMap R (Localization.Away g))).FG} ?_
    Subtype.property
  by_contra hne
  obtain ⟨m, hm, hle⟩ := exists_le_maximal _ hne
  have key (g : R) (hg : (I.map (algebraMap R (Localization.Away g))).FG) : g ∈ m :=
    hle (subset_span hg)
  have htop {K : Ideal R} {g : R} (hg : g ∈ K) :
      K.map (algebraMap R (Localization.Away g)) = ⊤ :=
    eq_top_of_isUnit_mem _ (mem_map_of_mem _ hg) (IsLocalization.Away.algebraMap_isUnit g)
  by_cases hI : I ≤ m
  · by_cases hJ : J ≤ m
    · obtain ⟨g, hg, hfg⟩ := h m hm hI hJ
      exact hg (key g hfg)
    · obtain ⟨g, hgJ, hg⟩ := not_le_iff_exists_mem_notMem.mp hJ
      refine hg (key g ?_)
      rw [← mul_top (I.map _), ← htop hgJ, ← Ideal.map_mul]
      exact FG.map hIJ _
  · obtain ⟨g, hgI, hg⟩ := not_le_iff_exists_mem_notMem.mp hI
    exact hg (key g (htop hgI ▸ fg_top _))

end Ideal

end
