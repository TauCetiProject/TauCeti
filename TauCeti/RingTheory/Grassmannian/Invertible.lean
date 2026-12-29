/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant
public import TauCeti.RingTheory.Grassmannian.Basic
import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant.Picard
import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant.ShortExact
import TauCeti.RingTheory.PicardGroup.RankOne

/-!
# Lines and line quotients in a Grassmannian

Let `M` be a module over a commutative ring `R` and let `N` be a point of the Grassmannian
`G(k, M; R)`, a submodule whose quotient `M ⧸ N` is finite projective of rank `k`. If `k = 1`, the
quotient is an invertible module. If `M` is finite projective of rank `k + 1`, then `N` is one. If
both hold, `M` has rank two, and `N ⊗ M ⧸ N` is the determinant of `M`. On the projective line this
says that `𝒪(-1) ⊗ 𝒪(1)` is trivial.

## Main results

* `Module.Grassmannian.invertible_quotient`: the quotient by a point is invertible for `k = 1`.
* `Module.Grassmannian.invertible_toSubmodule`: a point is invertible if `M` has rank `k + 1`.
* `Module.Grassmannian.nonempty_tensor_quotient_equiv_projectiveDeterminant`: for `M` of rank two,
  `N ⊗ M ⧸ N` is isomorphic to the determinant of `M`.
-/

public section

open TensorProduct TauCeti

namespace Module.Grassmannian

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {k : ℕ} (N : G(k, M; R))

/-- The quotient by a point of a Grassmannian of rank-one quotients is an invertible module. -/
theorem invertible_quotient (hk : k = 1) : Module.Invertible R (M ⧸ N.toSubmodule) :=
  .of_rankAtStalk_eq_one fun 𝔭 ↦ (N.rankAtStalk_eq 𝔭).trans hk

variable [Module.Finite R M] [Module.Projective R M]

/-- If `M` is finite projective of rank `k + 1`, a submodule whose quotient is finite projective of
rank `k` is an invertible module. -/
theorem invertible_toSubmodule (hM : ∀ 𝔭, rankAtStalk (R := R) M 𝔭 = k + 1) :
    Module.Invertible R N.toSubmodule :=
  .of_rankAtStalk_eq_one (N.rankAtStalk_toSubmodule hM)

/-- **A line and its quotient in rank two.** If `M` is finite projective of rank two and `M ⧸ N` is
finite projective of rank one, then `N ⊗ M ⧸ N` is isomorphic to the determinant of `M`. -/
theorem nonempty_tensor_quotient_equiv_projectiveDeterminant (hk : k = 1)
    (hM : ∀ 𝔭, rankAtStalk (R := R) M 𝔭 = 2) :
    Nonempty (N.toSubmodule ⊗[R] (M ⧸ N.toSubmodule) ≃ₗ[R] projectiveDeterminant R M) := by
  have := N.invertible_quotient hk
  have := N.invertible_toSubmodule (by simpa [hk] using hM)
  have h := CommRing.Pic.mk_eq_mk_iff.2 ⟨projectiveDeterminantShortExactEquiv
    N.toSubmodule.injective_subtype (LinearMap.exact_subtype_mkQ N.toSubmodule)
      N.toSubmodule.mkQ_surjective⟩
  rw [← CommRing.Pic.mk_eq_mk_iff, ← h, CommRing.Pic.mk_tensor, CommRing.Pic.mk_tensor]
  simp

end Module.Grassmannian
