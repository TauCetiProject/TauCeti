/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.RepresentationTheory.Induction.Basic

/-!
# Rank of an induced representation

Let `φ : H →* G` be injective and let `σ` be a representation of `H` on a free module `W`
over a nontrivial commutative ring `k`. The coset map `Representation.IndV.ofCosetFinsupp`
identifies the induced module with a direct sum of copies of `W` over the right cosets of
`φ.range`. Hence induction multiplies `finrank` by the index of the image
(`Representation.finrank_indV_of_injective`).

For a subgroup `S`, `Representation.finrank_indV` gives the multiplier `S.index`.
In particular, induction from a proper subgroup cannot have rank one
(`Representation.eq_top_of_finrank_indV_eq_one`).
-/

public section

namespace Representation

open Module

variable {k G W : Type*} [CommRing k] [Nontrivial k] [Group G]
  [AddCommGroup W] [Module k W] [Module.Free k W]

/-- **Induction along an injective homomorphism** multiplies the `finrank` of a free module
by the index of the image. This requires an injectivity proof; the subgroup case
`Representation.finrank_indV` is the simp rule. -/
theorem finrank_indV_of_injective {H : Type*} [Group H] {φ : H →* G} (hφ : Function.Injective φ)
    (σ : Representation k H W) :
    finrank k (IndV φ σ) = φ.range.index * finrank k W := by
  let e := LinearEquiv.ofBijective (IndV.ofCosetFinsupp φ σ)
    ⟨IndV.ofCosetFinsupp_injective hφ σ, IndV.ofCosetFinsupp_surjective φ σ⟩
  rw [← e.finrank_eq]
  simp [Module.finrank, Cardinal.toNat_mul, φ.range.index_eq_card,
    Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel φ.range)]

variable {S : Subgroup G}

/-- **The rank of an induced representation.** Inducing a representation on a free module
multiplies its `finrank` by the subgroup index. Both sides are `0` if the index or the rank is
infinite; this does not imply that the induced module is zero. -/
@[simp]
theorem finrank_indV (σ : Representation k S W) :
    finrank k (IndV S.subtype σ) = S.index * finrank k W := by
  simpa only [S.range_subtype] using finrank_indV_of_injective S.subtype_injective σ

/-- Induction from a free module can have rank one only from the whole group. -/
theorem eq_top_of_finrank_indV_eq_one (σ : Representation k S W)
    (h : finrank k (IndV S.subtype σ) = 1) : S = ⊤ :=
  Subgroup.index_eq_one.mp (Nat.eq_one_of_mul_eq_one_right ((finrank_indV σ).symm.trans h))

end Representation
