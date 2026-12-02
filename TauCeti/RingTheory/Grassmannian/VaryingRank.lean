/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Grassmannian.StableLocus
public import TauCeti.RingTheory.Grassmannian.Localization
public import TauCeti.RingTheory.Spectrum.Prime.Rank.Fiber

/-!
# Quotient Grassmannian points on the clopen rank factors

For a submodule with finite projective quotient, the clopen rank fibres cut out coefficient
rings over which scalar extension gives native constant-rank Grassmannian points. Stability
under an endomorphism is preserved.

These points supply the affine pieces of the classifying morphism to the finite coproduct of
stable Grassmannians, including for nonreduced coefficient algebras. Conversely, compatible stable
kernels with finite projective quotients on a standard Zariski cover glue uniquely, without
requiring a common quotient rank. This applies in particular to disjoint clopen rank pieces.

## References

* The Stacks Project, Tags 00EE and 089R, for clopen decompositions and quotient Grassmannians.
-/

public section

universe u v w

open TensorProduct PrimeSpectrum Module.Grassmannian
open scoped Module.Grassmannian

attribute [local instance] Module.finitePresentation_of_projective

namespace Submodule

variable {R : Type u} {M : Type v} {A : Type w} [CommRing R] [AddCommGroup M] [Module R M]
  [CommRing A] [Algebra R A]

section RankPoints

variable (N : Submodule A (A ⊗[R] M)) [Module.Finite A ((A ⊗[R] M) ⧸ N)]
  [Module.Projective A ((A ⊗[R] M) ⧸ N)]

/-- The fixed-rank quotient on the canonical rank-`r` factor. Its kernel is the scalar
extension of `N`, defined using the native quotient map `baseChangeMkQ`. -/
noncomputable def quotientRankPoint (r : ℕ) :
    G(r, Module.rankRing A ((A ⊗[R] M) ⧸ N) r ⊗[R] M; Module.rankRing A ((A ⊗[R] M) ⧸ N) r) :=
  ofSurjective (baseChangeMkQ (Module.rankRing A ((A ⊗[R] M) ⧸ N) r) N)
    (baseChangeMkQ_surjective N) (Module.rankAtStalk_rankRing_tensorProduct A ((A ⊗[R] M) ⧸ N) r)

/-- The kernel on a rank factor is the kernel of the scalar-extended quotient map. -/
@[simp]
theorem quotientRankPoint_toSubmodule (r : ℕ) :
    (quotientRankPoint N r).toSubmodule =
      (baseChangeMkQ (Module.rankRing A ((A ⊗[R] M) ⧸ N) r) N).ker :=
  toSubmodule_ofSurjective _ _ _

/-- A stable kernel remains stable on each of its quotient-rank factors. -/
theorem quotientRankPoint_mem_invtSubmodule {t : Module.End R M}
    (hN : N ∈ Module.End.invtSubmodule (t.baseChange A)) (r : ℕ) :
    (quotientRankPoint N r).toSubmodule ∈
      Module.End.invtSubmodule (t.baseChange (Module.rankRing A ((A ⊗[R] M) ⧸ N) r)) := by
  rw [quotientRankPoint_toSubmodule]
  exact ker_baseChangeMkQ_mem_invtSubmodule hN

end RankPoints

end Submodule

namespace Module.Grassmannian

section Semiring

variable {R : Type u} {M : Type v} {A : Type w} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [CommSemiring A] [Algebra R A] {s : Set A}
  {B : s → Type w} [∀ r, CommSemiring (B r)] [∀ r, Algebra R (B r)] [∀ r, Algebra A (B r)]
  [∀ r, IsScalarTower R A (B r)] (N : ∀ r : s, Submodule (B r) (B r ⊗[R] M))

/-- A family of stable kernels defines a stable glued kernel. This assertion does not require
localization, overlap compatibility, or any condition on the quotients. -/
theorem glueSubmodule_mem_invtSubmodule {t : Module.End R M}
    (hN : ∀ r : s, N r ∈ Module.End.invtSubmodule (t.baseChange (B r))) :
    glueSubmodule N ∈ Module.End.invtSubmodule (t.baseChange A) := by
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro x hx
  rw [mem_glueSubmodule] at hx ⊢
  intro r
  rw [LinearMap.rTensor_baseChange]
  exact (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp (hN r) _ (hx r)

end Semiring

section Glue

variable {R : Type u} {M : Type v} {A : Type w} [CommRing R] [AddCommGroup M] [Module R M]
  [CommRing A] [Algebra R A] {s : Set A}
  {B : s → Type w} [∀ r, CommRing (B r)] [∀ r, Algebra R (B r)] [∀ r, Algebra A (B r)]
  [∀ r, IsScalarTower R A (B r)] (N : ∀ r : s, Submodule (B r) (B r ⊗[R] M))

variable [∀ r : s, IsLocalization.Away r.val (B r)]
  [∀ r : s, Module.Finite (B r) ((B r ⊗[R] M) ⧸ N r)]
  [∀ r : s, Module.Projective (B r) ((B r ⊗[R] M) ⧸ N r)]

/-- Compatible stable kernels with finite projective quotients glue uniquely over a standard
Zariski cover. Quotient ranks may vary, and the test algebra may be nonreduced. -/
theorem existsUnique_stable_quotient_of_isLocalized_span (hs : Ideal.span s = ⊤)
    (hN : ∀ r r' : s, Submodule.span (B r ⊗[A] B r')
        ((Algebra.TensorProduct.includeLeft :
          B r →ₐ[R] B r ⊗[A] B r').toLinearMap.rTensor M '' N r) =
      Submodule.span (B r ⊗[A] B r')
        (((Algebra.TensorProduct.includeRight :
          B r' →ₐ[A] B r ⊗[A] B r').restrictScalars R).toLinearMap.rTensor M '' N r'))
    {t : Module.End R M} (hst : ∀ r : s, N r ∈ Module.End.invtSubmodule (t.baseChange (B r))) :
    ∃! K : Submodule A (A ⊗[R] M),
      Module.Finite A ((A ⊗[R] M) ⧸ K) ∧ Module.Projective A ((A ⊗[R] M) ⧸ K) ∧
        K ∈ Module.End.invtSubmodule (t.baseChange A) ∧
          ∀ r : s, (baseChangeMkQ (B r) K).ker = N r := by
  obtain ⟨hfin, hproj⟩ := finite_projective_quotient_glueSubmodule N hs hN
  refine ⟨glueSubmodule N,
    ⟨hfin, hproj, glueSubmodule_mem_invtSubmodule N hst,
      ker_baseChangeMkQ_glueSubmodule N hs hN⟩, ?_⟩
  intro K hK
  exact (eq_glueSubmodule_iff N hs hN K).mpr hK.2.2.2

end Glue

end Module.Grassmannian
