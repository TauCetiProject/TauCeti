/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Algebra.Algebra.Hom
import TauCeti.RingTheory.Ideal.IsAugmentation

/-!
# Ideals of codimension one and algebra characters

Let `A` be a ring equipped with an algebra structure over a commutative semiring `R`. Every
`R`-algebra homomorphism `φ : A →ₐ[R] R` retracts `algebraMap R A`, so each `x : A` decomposes as
`algebraMap R A (φ x)` plus an element of `RingHom.ker φ`
(`AlgHom.sub_algebraMap_apply_mem_ker`). Consequently an inclusion `RingHom.ker φ ≤ RingHom.ker ψ`
between kernels of augmentations already forces `φ = ψ` (`AlgHom.ker_le_ker_iff`), and `φ` is
uniquely determined by its kernel (`AlgHom.ker_inj`, `AlgHom.ker_injective`). When `R` satisfies
the strong rank condition, `A ⧸ RingHom.ker φ` has `R`-finrank one (`AlgHom.finrank_quotient_ker`).

When the base is a field `K`, the left ideals `I : Ideal A` whose quotient `A ⧸ I` has
`K`-finrank one are automatically two-sided (`Ideal.isTwoSided_of_finrank_quotient_eq_one`) and
maximal (`Ideal.isMaximal_of_finrank_quotient_eq_one`), and they are characterized equivalently by:

* `Module.finrank K (A ⧸ I) = 1`;
* `I ≠ ⊤ ∧ Function.Surjective (algebraMap K (A ⧸ I))` (for two-sided `I`, in particular for
  every ideal when `A` is commutative, `Ideal.finrank_quotient_eq_one_iff_surjective_algebraMap`);
* `∃ φ : A →ₐ[K] K, RingHom.ker φ = I`, with `φ` unique
  (`Ideal.finrank_quotient_eq_one_iff_exists_algHom`,
  `Ideal.finrank_quotient_eq_one_iff_existsUnique_algHom`).

Passing to kernels therefore defines a canonical bijection
`TauCeti.algHomEquivIdealFinrankQuotientEqOne` between characters `A →ₐ[K] K` and ideals of
`K`-codimension one, used to pass between the character space of a function algebra and its
codimension-one maximal ideals.
-/

public section

namespace AlgHom

/-- An inclusion between kernels of `R`-algebra augmentations `A →ₐ[R] R` forces equality of the
augmentations, since every element differs from its scalar image by an element of the kernel. -/
theorem ker_le_ker_iff {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    {φ ψ : A →ₐ[R] R} :
    RingHom.ker φ ≤ RingHom.ker ψ ↔ φ = ψ := by
  refine ⟨fun h ↦ AlgHom.ext fun x ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  calc
    φ x = ψ (algebraMap R A (φ x)) := (ψ.commutes (φ x)).symm
    _ = ψ (x - algebraMap R A (φ x)) + ψ (algebraMap R A (φ x)) := by
      rw [RingHom.mem_ker.mp (h (φ.sub_algebraMap_apply_mem_ker x)), zero_add]
    _ = ψ x := by rw [← map_add, sub_add_cancel]

/-- Two `R`-algebra augmentations `A →ₐ[R] R` have the same kernel if and only if they are
equal. -/
@[simp]
theorem ker_inj {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    {φ ψ : A →ₐ[R] R} :
    RingHom.ker φ = RingHom.ker ψ ↔ φ = ψ :=
  ⟨fun h ↦ ker_le_ker_iff.mp h.le, fun h ↦ h ▸ rfl⟩

/-- Sending an `R`-algebra augmentation `A →ₐ[R] R` to its kernel is injective. -/
theorem ker_injective (R A : Type*) [CommSemiring R] [Ring A] [Algebra R A] :
    Function.Injective (fun φ : A →ₐ[R] R ↦ RingHom.ker φ) :=
  fun _ _ ↦ ker_inj.mp

/-- Over a commutative semiring satisfying `StrongRankCondition`, the quotient of an algebra by the
kernel of an augmentation `A →ₐ[R] R` has `R`-finrank one. -/
@[simp]
theorem finrank_quotient_ker {R A : Type*} [CommSemiring R] [StrongRankCondition R]
    [Ring A] [Algebra R A] (φ : A →ₐ[R] R) :
    Module.finrank R (A ⧸ RingHom.ker φ) = 1 := by
  rw [(Ideal.quotientKerAlgEquivOfRightInverse φ.commutes).toLinearEquiv.finrank_eq,
    Module.finrank_self]

end AlgHom

namespace Ideal

/-- Over a field `K`, every left ideal `I` of a `K`-algebra `A` with `Module.finrank K (A ⧸ I) = 1`
is automatically two-sided: the class of `1` spans `A ⧸ I` over `K`, so every element of `A` is
congruent modulo `I` to a central scalar from `K`. -/
theorem isTwoSided_of_finrank_quotient_eq_one {K A : Type*} [Field K] [Ring A]
    [Algebra K A] {I : Ideal A} (hI : Module.finrank K (A ⧸ I) = 1) :
    I.IsTwoSided := by
  have h1 : (Submodule.Quotient.mk 1 : A ⧸ I) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, ← Ideal.eq_top_iff_one]
    rintro rfl
    have : Subsingleton (A ⧸ (⊤ : Ideal A)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    exact zero_ne_one (Module.finrank_zero_of_subsingleton.symm.trans hI)
  have hspan : Submodule.span K {(Submodule.Quotient.mk 1 : A ⧸ I)} = ⊤ :=
    (finrank_eq_one_iff_of_ne_zero _ h1).mp hI
  refine ⟨fun {x} y hx ↦ ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top :
    (Submodule.Quotient.mk y : A ⧸ I) ∈ _)
  rw [← Submodule.Quotient.mk_smul, ← Algebra.algebraMap_eq_smul_one,
    eq_comm, Submodule.Quotient.eq] at hc
  have hmul : x * y = x * (y - algebraMap K A c) + algebraMap K A c * x := by
    rw [mul_sub, Algebra.commutes c x, sub_add_cancel]
  rw [hmul]
  exact I.add_mem (I.mul_mem_left x hc) (I.mul_mem_left _ hx)

/-- Over a field `K`, a two-sided ideal `I` of a `K`-algebra `A` has `K`-codimension one if and
only if `I` is proper and `algebraMap K (A ⧸ I)` is surjective. -/
theorem finrank_quotient_eq_one_iff_surjective_algebraMap {K A : Type*} [Field K]
    [Ring A] [Algebra K A] {I : Ideal A} [I.IsTwoSided] :
    Module.finrank K (A ⧸ I) = 1 ↔
      I ≠ ⊤ ∧ Function.Surjective (algebraMap K (A ⧸ I)) := by
  rw [Algebra.finrank_eq_one_iff_bijective_algebraMap]
  refine ⟨fun ⟨hinj, hsurj⟩ ↦ ⟨?_, hsurj⟩, fun ⟨hne, hsurj⟩ ↦ ⟨?_, hsurj⟩⟩
  · rintro rfl
    have : Subsingleton (A ⧸ (⊤ : Ideal A)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    have := hinj.nontrivial
    exact false_of_nontrivial_of_subsingleton (A ⧸ (⊤ : Ideal A))
  · have : Nontrivial (A ⧸ I) := Submodule.Quotient.nontrivial_iff.mpr hne
    exact (algebraMap K (A ⧸ I)).injective

/-- Over a field `K`, a two-sided ideal `I` of a `K`-algebra `A` is proper with
`algebraMap K (A ⧸ I)` surjective if and only if `I` is the kernel of a `K`-algebra homomorphism
`A →ₐ[K] K`. -/
theorem surjective_algebraMap_quotient_iff_exists_algHom {K A : Type*} [Field K]
    [Ring A] [Algebra K A] {I : Ideal A} [I.IsTwoSided] :
    I ≠ ⊤ ∧ Function.Surjective (algebraMap K (A ⧸ I)) ↔
      ∃ φ : A →ₐ[K] K, RingHom.ker φ = I := by
  rw [← finrank_quotient_eq_one_iff_surjective_algebraMap]
  refine ⟨fun hI ↦ ?_, ?_⟩
  · have hbij : Function.Bijective (algebraMap K (A ⧸ I)) :=
      Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hI
    let e : (A ⧸ I) ≃ₐ[K] K := (AlgEquiv.ofBijective (Algebra.ofId K (A ⧸ I)) hbij).symm
    refine ⟨e.toAlgHom.comp (Ideal.Quotient.mkₐ K I), ?_⟩
    exact (RingHom.ker_comp_of_injective (Ideal.Quotient.mk I) e.injective).trans
      (Ideal.Quotient.mkₐ_ker K I)
  · rintro ⟨φ, rfl⟩
    exact φ.finrank_quotient_ker

/-- Over a field `K`, an ideal `I` of a `K`-algebra `A` has `Module.finrank K (A ⧸ I) = 1` if and
only if `I` is the kernel of a `K`-algebra homomorphism `A →ₐ[K] K`. -/
theorem finrank_quotient_eq_one_iff_exists_algHom {K A : Type*} [Field K]
    [Ring A] [Algebra K A] {I : Ideal A} :
    Module.finrank K (A ⧸ I) = 1 ↔ ∃ φ : A →ₐ[K] K, RingHom.ker φ = I := by
  refine ⟨fun hI ↦ ?_, ?_⟩
  · have := isTwoSided_of_finrank_quotient_eq_one hI
    exact surjective_algebraMap_quotient_iff_exists_algHom.mp
      (finrank_quotient_eq_one_iff_surjective_algebraMap.mp hI)
  · rintro ⟨φ, rfl⟩
    exact φ.finrank_quotient_ker

/-- Over a field `K`, an ideal `I` of a `K`-algebra `A` has `Module.finrank K (A ⧸ I) = 1` if and
only if `I` is the kernel of a unique `K`-algebra homomorphism `A →ₐ[K] K`. -/
theorem finrank_quotient_eq_one_iff_existsUnique_algHom {K A : Type*} [Field K]
    [Ring A] [Algebra K A] {I : Ideal A} :
    Module.finrank K (A ⧸ I) = 1 ↔ ∃! φ : A →ₐ[K] K, RingHom.ker φ = I := by
  rw [finrank_quotient_eq_one_iff_exists_algHom]
  exact ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ, hφ, fun ψ hψ ↦ AlgHom.ker_inj.mp (hψ.trans hφ.symm)⟩,
    fun ⟨φ, hφ, _⟩ ↦ ⟨φ, hφ⟩⟩

/-- Over a field `K`, every ideal `I` of a `K`-algebra `A` with `Module.finrank K (A ⧸ I) = 1` is a
maximal ideal. -/
theorem isMaximal_of_finrank_quotient_eq_one {K A : Type*} [Field K] [Ring A]
    [Algebra K A] {I : Ideal A} (hI : Module.finrank K (A ⧸ I) = 1) :
    I.IsMaximal := by
  obtain ⟨φ, rfl⟩ := finrank_quotient_eq_one_iff_exists_algHom.mp hI
  exact AlgHom.ker_isMaximal φ

end Ideal

namespace TauCeti

/-- The canonical bijection between `K`-algebra characters `A →ₐ[K] K` and ideals of `A` of
`K`-codimension one, sending a character `φ` to `RingHom.ker φ`. -/
noncomputable def algHomEquivIdealFinrankQuotientEqOne (K A : Type*) [Field K]
    [Ring A] [Algebra K A] :
    (A →ₐ[K] K) ≃ {I : Ideal A // Module.finrank K (A ⧸ I) = 1} :=
  Equiv.ofBijective (fun φ ↦ ⟨RingHom.ker φ, φ.finrank_quotient_ker⟩)
    ⟨fun _ _ h ↦ AlgHom.ker_inj.mp (congrArg Subtype.val h),
      fun ⟨_, hI⟩ ↦ (Ideal.finrank_quotient_eq_one_iff_exists_algHom.mp hI).imp
        fun _ hφ ↦ Subtype.ext hφ⟩

/-- The codimension-one ideal associated with a character `φ : A →ₐ[K] K` is `RingHom.ker φ`. -/
@[simp]
theorem algHomEquivIdealFinrankQuotientEqOne_apply_coe {K A : Type*} [Field K]
    [Ring A] [Algebra K A] (φ : A →ₐ[K] K) :
    (algHomEquivIdealFinrankQuotientEqOne K A φ : Ideal A) = RingHom.ker φ :=
  (rfl)

/-- The kernel of the character associated with a codimension-one ideal `I` is `I`. -/
@[simp]
theorem ker_algHomEquivIdealFinrankQuotientEqOne_symm {K A : Type*} [Field K]
    [Ring A] [Algebra K A] (I : {I : Ideal A // Module.finrank K (A ⧸ I) = 1}) :
    RingHom.ker ((algHomEquivIdealFinrankQuotientEqOne K A).symm I) = I.val :=
  congrArg Subtype.val ((algHomEquivIdealFinrankQuotientEqOne K A).apply_symm_apply I)

/-- Evaluating the character associated with a two-sided codimension-one ideal `I` on `a : A` and
mapping into `A ⧸ I` recovers the residue class of `a`. -/
@[simp]
theorem algebraMap_quotient_algHomEquivIdealFinrankQuotientEqOne_symm_apply {K A : Type*}
    [Field K] [Ring A] [Algebra K A] (I : {I : Ideal A // Module.finrank K (A ⧸ I) = 1})
    [I.val.IsTwoSided] (a : A) :
    algebraMap K (A ⧸ I.val) ((algHomEquivIdealFinrankQuotientEqOne K A).symm I a) =
      Ideal.Quotient.mk I.val a := by
  symm
  rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
  have hmem := ((algHomEquivIdealFinrankQuotientEqOne K A).symm I).sub_algebraMap_apply_mem_ker a
  rwa [ker_algHomEquivIdealFinrankQuotientEqOne_symm] at hmem

end TauCeti

end
