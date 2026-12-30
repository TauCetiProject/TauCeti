/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Flat.Family
public import TauCeti.RingTheory.Prismatic.Prod
import TauCeti.RingTheory.Ideal.Prod
import TauCeti.RingTheory.RingHom.Flat

/-!
# Flatness of the projections of a product of prisms

For prisms `(A, I)` and `(B, J)` the two projections out of the product `(A × B, I × J)` are flat.
If `B` is not zero, the projection to `(A, I)` alone is not faithfully flat. A maximal ideal of
`A × B` generates a proper ideal of `A` or of `B`, so together the two projections form a jointly
faithfully flat family. The prisms need not be bounded.

The joint statement is about the family `TauCeti.PrismCat.prodProj X`, for a family of prisms `X`
indexed by `Bool`. With `X b` a variable prism, it applies as it stands to the prisms underlying a
family of bounded prisms.

## Main results

* `TauCeti.Prism.Hom.isFlat_fst`, `TauCeti.Prism.Hom.isFlat_snd`: the projections are flat.
* `TauCeti.Prism.Hom.isFaithfullyFlat_fst_iff`, `TauCeti.Prism.Hom.isFaithfullyFlat_snd_iff`: a
  projection is faithfully flat exactly when the other factor is zero.
* `TauCeti.PrismCat.jointlyFaithfullyFlat_prodProj`: the two projections are jointly faithfully
  flat.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022), §3,
  Definition 3.2 and Corollary 3.12.
-/

public section

universe u

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

namespace Prism

namespace Hom

variable {A B : Type u} [CommRing A] [CommRing B] [DeltaRing p A] [DeltaRing p B] (P : Prism p A)
  (Q : Prism p B)

/-- The first projection of a product of prisms is flat. -/
theorem isFlat_fst : (fst P Q).IsFlat :=
  isFlat_of_flat _ (fst_toRingHom P Q ▸ RingHom.Flat.fst A B)

/-- The second projection of a product of prisms is flat. -/
theorem isFlat_snd : (snd P Q).IsFlat :=
  isFlat_of_flat _ (snd_toRingHom P Q ▸ RingHom.Flat.snd A B)

/-- The first projection of `(A × B, I × J)` is faithfully flat exactly when `B` is zero. -/
@[simp]
theorem isFaithfullyFlat_fst_iff : (fst P Q).IsFaithfullyFlat ↔ Subsingleton B := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isFaithfullyFlat_of_bijective _
    ⟨fun x y hxy ↦ Prod.ext (by simpa using hxy) (Subsingleton.elim _ _),
      fun a ↦ ⟨(a, 0), fst_apply P Q _⟩⟩⟩
  by_contra hB
  have := not_subsingleton_iff_nontrivial.1 hB
  -- The ideal `A × 0` is proper, but it generates the unit ideal of `A`.
  exact h.map_ne_top (𝔞 := (⊤ : Ideal A).prod (⊥ : Ideal B))
    (fun htop ↦ bot_ne_top (Ideal.prod_eq_top_iff.1 htop).2)
    (by rw [fst_toRingHom, Ideal.map_fst_prod])

/-- The second projection of `(A × B, I × J)` is faithfully flat exactly when `A` is zero. -/
@[simp]
theorem isFaithfullyFlat_snd_iff : (snd P Q).IsFaithfullyFlat ↔ Subsingleton A := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isFaithfullyFlat_of_bijective _
    ⟨fun x y hxy ↦ Prod.ext (Subsingleton.elim _ _) (by simpa using hxy),
      fun b ↦ ⟨(0, b), snd_apply P Q _⟩⟩⟩
  by_contra hA
  have := not_subsingleton_iff_nontrivial.1 hA
  -- The ideal `0 × B` is proper, but it generates the unit ideal of `B`.
  exact h.map_ne_top (𝔞 := (⊥ : Ideal A).prod (⊤ : Ideal B))
    (fun htop ↦ bot_ne_top (Ideal.prod_eq_top_iff.1 htop).1)
    (by rw [snd_toRingHom, Ideal.map_snd_prod])

end Hom

end Prism

namespace PrismCat

variable (X : Bool → PrismCat.{u} p)

/-- The two projections out of the product of two prisms are jointly faithfully flat. -/
theorem jointlyFaithfullyFlat_prodProj : Prism.Hom.JointlyFaithfullyFlat (prodProj X) := by
  refine Prism.Hom.jointlyFaithfullyFlat_iff_forall_isMaximal.2 ⟨?_, fun 𝔪 h𝔪 ↦ ?_⟩
  · rintro (_ | _)
    · exact Prism.Hom.isFlat_snd _ _
    · exact Prism.Hom.isFlat_fst _ _
  · rcases Ideal.map_fst_ne_top_or_map_snd_ne_top h𝔪.ne_top with h | h
    · exact ⟨true, by simpa using h⟩
    · exact ⟨false, by simpa using h⟩

end PrismCat

end TauCeti
