/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Grassmannian

/-!
# Grassmannian points of a reduction `M ⧸ I • M`

Let `A` be a commutative ring with an ideal `I` and let `M` be an `A`-module. A point `x` of the
Grassmannian `G(k, M ⧸ I • M; A ⧸ I)` is an `(A ⧸ I)`-submodule of the reduction `M ⧸ I • M`.
Pulling it back along the quotient map gives a submodule `x.comapMkQ` of `M`, the kernel of
`M → (M ⧸ I • M) ⧸ x`, which contains `I • M` and maps onto `x`.

## Main definitions

* `Module.Grassmannian.comapMkQ x`: the kernel of `M → (M ⧸ I • M) ⧸ x`.

## Main results

* `Module.Grassmannian.smul_top_le_comapMkQ`: `I • M ≤ x.comapMkQ`.
* `Module.Grassmannian.map_mkQ_comapMkQ`: the image of `x.comapMkQ` in `M ⧸ I • M` is `x`.
* `Module.Grassmannian.comapMkQ_injective`: `x` is determined by `x.comapMkQ`.
-/

public section

namespace Module.Grassmannian

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  {k : ℕ}

/-- For a point `x` of the Grassmannian of quotients of `M ⧸ I • M` over `A ⧸ I`, the submodule of
the vectors of `M` whose class lies in `x`: the kernel of `M → (M ⧸ I • M) ⧸ x`. -/
def comapMkQ (x : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) k) : Submodule A M :=
  (x.toSubmodule.restrictScalars A).comap (I • ⊤ : Submodule A M).mkQ

/-- Unfolds `Module.Grassmannian.comapMkQ`. -/
theorem comapMkQ_def (x : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) k) :
    x.comapMkQ = (x.toSubmodule.restrictScalars A).comap (I • ⊤ : Submodule A M).mkQ :=
  (rfl)

/-- A vector lies in `x.comapMkQ` exactly when its class modulo `I • M` lies in `x`. -/
@[simp]
theorem mem_comapMkQ {x : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) k} {m : M} :
    m ∈ x.comapMkQ ↔ Submodule.Quotient.mk m ∈ x.toSubmodule :=
  Iff.rfl

/-- The kernel `x.comapMkQ` contains `I • M`. -/
theorem smul_top_le_comapMkQ (x : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) k) :
    I • ⊤ ≤ x.comapMkQ := fun m hm ↦ by
  rw [mem_comapMkQ, (Submodule.Quotient.mk_eq_zero _).2 hm]
  exact x.toSubmodule.zero_mem

/-- The image of `x.comapMkQ` in `M ⧸ I • M` is `x`, viewed as an `A`-submodule. -/
theorem map_mkQ_comapMkQ (x : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) k) :
    x.comapMkQ.map (I • ⊤ : Submodule A M).mkQ = x.toSubmodule.restrictScalars A :=
  Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _) _

/-- A point of the Grassmannian is determined by its kernel `x.comapMkQ`. -/
theorem comapMkQ_injective :
    Function.Injective
      (comapMkQ : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) k → Submodule A M) :=
  fun x y h ↦ Grassmannian.ext <| Submodule.restrictScalars_injective A _ _ <| by
    rw [← map_mkQ_comapMkQ x, h, map_mkQ_comapMkQ]

/-- Two points of the Grassmannian have the same kernel exactly when they are equal. -/
@[simp]
theorem comapMkQ_inj {x y : Grassmannian (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) k} :
    x.comapMkQ = y.comapMkQ ↔ x = y :=
  comapMkQ_injective.eq_iff

end Module.Grassmannian
