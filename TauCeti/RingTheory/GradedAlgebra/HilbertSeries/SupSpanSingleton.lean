/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import TauCeti.RingTheory.GradedAlgebra.Quotient
public import TauCeti.RingTheory.Ideal.Quotient.Colon
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import TauCeti.LinearAlgebra.Dimension.RankNullity
import TauCeti.RingTheory.GradedAlgebra.HilbertSeries.RegularElement
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-!
# Graded pieces after adding one homogeneous element to an ideal

Let `I` be a homogeneous ideal of a commutative graded algebra `A` and `f` a homogeneous element of
degree `d`, not assumed regular modulo `I`. Multiplication by `f` gives in each degree the exact
sequence

`0 → (A ⧸ (I : f))_n → (A ⧸ I)_{d + n} → (A ⧸ (I + (f)))_{d + n} → 0`,

so over a field the dimensions of the outer terms add up to that of the middle one. The colon ideal
`(I : f)` measures the failure of `f` to be regular modulo `I`. In degrees smaller than `d`, adding
`f` to `I` changes nothing.

## Main results

* `TauCeti.GradedAlgebra.map_mulColon_quotientPiece`: exactness in the middle of the sequence.
* `TauCeti.GradedAlgebra.finrank_quotientPiece_sup_span_singleton_add`: the dimension count.
* `TauCeti.GradedAlgebra.finrank_quotientPiece_sup_span_singleton_of_lt`: the dimensions in degrees
  smaller than the degree of `f`.
-/

public section

namespace TauCeti.GradedAlgebra

open ColonQuotient

section Exact

variable {ι k A : Type*} [DecidableEq ι] [AddLeftCancelMonoid ι] [CommSemiring k] [CommRing A]
  [Algebra k A] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜] {I : Ideal A} {f : A} {d : ι}

/-- For a homogeneous ideal `I` and `f` homogeneous of degree `d`, multiplication by `f` carries
the degree-`n` piece of `A ⧸ (I : f)` onto the kernel of `A ⧸ I → A ⧸ (I + (f))` in degree
`d + n`. -/
theorem map_mulColon_quotientPiece (hI : I.IsHomogeneous 𝒜) (hf : f ∈ 𝒜 d) (n : ι) :
    (quotientPiece 𝒜 (I.colon {f}) n).map (mulColon k I f) =
      quotientPiece 𝒜 I (d + n) ⊓ LinearMap.ker (Ideal.Quotient.factorₐ k
        (show I ≤ I ⊔ Ideal.span {f} from le_sup_left)).toLinearMap := by
  ext x
  rw [Submodule.mem_inf, LinearMap.mem_ker, exact_mulColon_factorₐ k I f x]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, y, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (mem_quotientPiece_iff 𝒜 _).1 hy
    rw [mulColon_mk]
    exact mk_mem_quotientPiece 𝒜 I (SetLike.mul_mem_graded hf ha)
  · rintro ⟨hx, y, rfl⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha, hab⟩ := (mem_quotientPiece_iff 𝒜 I).1 hx
    -- Replace `b` by its component of degree `n`: the class of `f * b` has degree `d + n`.
    refine ⟨_, mk_mem_quotientPiece 𝒜 _ (SetLike.coe_mem (DirectSum.decompose 𝒜 b n)), ?_⟩
    rw [mulColon_mk] at hab
    rw [mulColon_mk, mulColon_mk, ← hab, eq_comm, Ideal.Quotient.eq]
    have h : GradedAlgebra.proj 𝒜 (d + n) (a - f * b) ∈ I := by
      simpa only [GradedAlgebra.proj_apply] using hI (d + n) (Ideal.Quotient.eq.1 hab)
    simpa only [map_sub, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜 ha,
      DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 hf] using h

end Exact

section CommSemiring

variable {k A : Type*} [CommSemiring k] [CommRing A] [Algebra k A]

/-- Adding to a homogeneous ideal a homogeneous element of degree `d` does not change the
dimensions of the graded pieces of the quotient in degrees less than `d`. -/
theorem finrank_quotientPiece_sup_span_singleton_of_lt (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    {I : Ideal A} {f : A} {d n : ℕ} (hI : I.IsHomogeneous 𝒜) (hf : f ∈ 𝒜 d) (hn : n < d) :
    Module.finrank k (quotientPiece 𝒜 (I ⊔ Ideal.span {f}) n) =
      Module.finrank k (quotientPiece 𝒜 I n) := by
  let := gradedAlgebraQuotientPiece 𝒜 I hI
  have hspan : (Ideal.span {f}).map (Ideal.Quotient.mk I) = Ideal.span {Ideal.Quotient.mk I f} := by
    rw [Ideal.map_span, Set.image_singleton]
  have h := finrank_quotientPiece_span_singleton_of_lt (quotientPiece 𝒜 I)
    (mk_mem_quotientPiece 𝒜 I hf) hn
  rw [← hspan] at h
  rw [← h, ← map_quotientPiece_quotientPiece 𝒜 I (Ideal.span {f}) n]
  exact LinearEquiv.finrank_map_eq
    (DoubleQuot.quotQuotEquivQuotSupₐ k I (Ideal.span {f})).toLinearEquiv _

end CommSemiring

section Field

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- **Adding one homogeneous element to a homogeneous ideal.** If `I` is homogeneous and `f` is
homogeneous of degree `d`, then in degree `d + n` the dimensions of `A ⧸ (I + (f))` and, in degree
`n`, of `A ⧸ (I : f)` add up to that of `A ⧸ I`. No regularity of `f` is assumed. -/
theorem finrank_quotientPiece_sup_span_singleton_add {ι : Type*} [DecidableEq ι]
    [AddLeftCancelMonoid ι] (𝒜 : ι → Submodule k A) [GradedAlgebra 𝒜] {I : Ideal A} {f : A} {d : ι}
    (hI : I.IsHomogeneous 𝒜) (hf : f ∈ 𝒜 d) (n : ι)
    [Module.Finite k (quotientPiece 𝒜 I (d + n))] :
    Module.finrank k (quotientPiece 𝒜 (I ⊔ Ideal.span {f}) (d + n)) +
        Module.finrank k (quotientPiece 𝒜 (I.colon {f}) n) =
      Module.finrank k (quotientPiece 𝒜 I (d + n)) := by
  have hle : I ≤ I ⊔ Ideal.span {f} := le_sup_left
  have hmap : (quotientPiece 𝒜 I (d + n)).map (Ideal.Quotient.factorₐ k hle).toLinearMap =
      quotientPiece 𝒜 (I ⊔ Ideal.span {f}) (d + n) := by
    rw [quotientPiece_def, ← Submodule.map_comp, ← AlgHom.comp_toLinearMap,
      Ideal.Quotient.factorₐ_comp_mk, ← quotientPiece_def]
  rw [← (Ideal.Quotient.factorₐ k hle).toLinearMap.finrank_map_add_finrank_inf_ker, hmap,
    ← map_mulColon_quotientPiece 𝒜 hI hf,
    ← (Submodule.equivMapOfInjective _ (mulColon_injective k I f) _).finrank_eq]

end Field

end TauCeti.GradedAlgebra
